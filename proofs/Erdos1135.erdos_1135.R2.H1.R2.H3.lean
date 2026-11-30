import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2

/-! On `B * q + c` with `B` even, a step of `T` only depends on `(B, c)`: it maps `(B, c)` to `(B / 2, c / 2)` or
`(3 * B / 2, (3 * c + 1) / 2)` by the parity of `c`, which is also the parity of the iterate. Iterating on
pairs gives the odd-step count of every class `n % 256 = r` at once. -/

open Finset

def OMA.C1135.h (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

theorem OMA.C1135.it (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (q : ℕ) : ∀ i (p : ℕ × ℕ), (∀ j < i, (OMA.C1135.h^[j] p).1 % 2 = 0) →
    T^[i] (p.1 * q + p.2) = (OMA.C1135.h^[i] p).1 * q + (OMA.C1135.h^[i] p).2 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro ⟨B, c⟩ h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← ih _ fun j hj => h (j + 1) (by omega)]
    congr 1
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by have := h 0 (by omega); simp at this; omega⟩
    have e1 : 2 * b / 2 = b := by omega
    have e2 : 3 * (2 * b) / 2 = 3 * b := by omega
    have e3 : 2 * b * q = 2 * (b * q) := by ring
    have e4 : 3 * b * q = 3 * (b * q) := by ring
    rw [hT]; simp only [OMA.C1135.h, e3]
    split_ifs <;> simp only [e1, e2, e4] <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H3 := by
  intro n hn _ hr
  generalize hT : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = T
  have hn' : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
  have hm : 2046 ≤ n - 2 := by omega
  generalize n % 256 = r at hr hn'
  generalize n / 256 = q at hn'
  have key : ∃ i < 20, (∀ j < i, (OMA.C1135.h^[j] (256, r)).1 % 2 = 0) ∧
      let s := ((range i).filter fun j => (OMA.C1135.h^[j] (256, r)).2 % 2 = 1).card
      (3 ^ s) ^ 6 < (2 ^ i) ^ 6 ∧ 2 * s * (3 ^ s) ^ 6 < 2046 * ((2 ^ i) ^ 6 - (3 ^ s) ^ 6) := by
    clear hn' hm; revert r; decide +kernel
  obtain ⟨i, -, he, hlt, hs⟩ := key
  have it := OMA.C1135.it T (fun v => by rw [← hT]) q
  have hf : ((range i).filter fun j => T^[j] n % 2 = 1) =
      ((range i).filter fun j => (OMA.C1135.h^[j] (256, r)).2 % 2 = 1) := by
    refine filter_congr fun j hj => ?_
    have hj := mem_range.1 hj
    have h2 : 2 ∣ (OMA.C1135.h^[j] (256, r)).1 * q :=
      Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero (he j hj)) q
    have := it j (256, r) fun k hk => he k (by omega)
    simp only at this
    rw [hn', this]; omega
  refine ⟨i, ?_⟩
  dsimp only at hlt hs ⊢
  rw [hf]
  generalize ((range i).filter fun j => (OMA.C1135.h^[j] (256, r)).2 % 2 = 1).card = s at hlt hs ⊢
  generalize (3 ^ s) ^ 6 = A at hlt hs ⊢
  generalize (2 ^ i) ^ 6 = B at hlt hs ⊢
  generalize n - 2 = m at hm ⊢
  have h3 := Nat.mul_le_mul_right (B - A) hm
  have h4 : m * B = m * A + m * (B - A) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hlt.le]
  have h5 : (m + 2 * s) * A = m * A + 2 * s * A := by ring
  omega
