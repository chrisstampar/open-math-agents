import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2

/-! On `B * q + c` with `B` even, a Collatz step only depends on `(B, c)`: it maps `(B, c)` to `(B / 2, c / 2)` or
`(3 * B, 3 * c + 1)` by the parity of `c`. Iterating on pairs certifies every class `n % 1024 = r` at once. -/

def OMA.C1135.g (p : ℕ × ℕ) : ℕ × ℕ := if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1)

theorem OMA.C1135.it (q : ℕ) : ∀ i (p : ℕ × ℕ), (∀ j < i, (OMA.C1135.g^[j] p).1 % 2 = 0) →
    CollatzConjecture.collatzStep^[i] (p.1 * q + p.2) =
      (OMA.C1135.g^[i] p).1 * q + (OMA.C1135.g^[i] p).2 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro ⟨B, c⟩ h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← ih _ fun j hj => h (j + 1) (by omega)]
    congr 1
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by have := h 0 (by omega); simp at this; omega⟩
    have e : 2 * b * q = 2 * (b * q) := by ring
    simp only [CollatzConjecture.collatzStep, OMA.C1135.g, e]
    split_ifs <;> simp only [Nat.mul_div_cancel_left _ two_pos, Nat.even_iff] at * <;> first | omega | ring

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H1 := by
  intro n hn _ _ hr
  have hn' : n = 1024 * (n / 1024) + n % 1024 := (Nat.div_add_mod n 1024).symm
  generalize n % 1024 = r at hr hn'
  generalize n / 1024 = q at hn'
  have key : ∃ i < 25, (∀ j < i, (OMA.C1135.g^[j] (1024, r)).1 % 2 = 0) ∧
      (OMA.C1135.g^[i] (1024, r)).1 ≤ 1024 ∧ (OMA.C1135.g^[i] (1024, r)).2 < r := by
    clear hn'; revert r; decide +kernel
  obtain ⟨i, -, he, hB, hc⟩ := key
  have := OMA.C1135.it q i (1024, r) he
  have := Nat.mul_le_mul_right q hB
  subst hn'
  exact ⟨i, by simp_all only; omega⟩
