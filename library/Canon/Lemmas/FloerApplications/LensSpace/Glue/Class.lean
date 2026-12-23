/-
Lens space surgeries of one class have the same torsion numbers.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Parameter

/-!
# The class of a Berge parameter determines the torsion numbers

The surgery on `K` gives shifts along a class that is on the Berge list.  A second knot whose
surgery is the same lens space with the dual class `± k` has least squares along an affine
labelling of step `± 1 / k` on the string whose denominator `q` satisfies `q k² ≡ -1`, and so has
the same torsion numbers.

## Main results

* `FarFloer.LensSpace.firstPairing_reverse_modEq`: the pairing on the reversed string.
* `FarFloer.LensSpace.HasShifts.eq_of_leastSquare`: an affine labelling along the class.
* `FarFloer.LensSpace.exists_isBergeParameter_forall_eq`: the parameter with the uniqueness.
-/

open Matrix Finset Greene

namespace FarFloer.LensSpace

/-- Reversing a string multiplies the pairing by the denominator of the reversed string. -/
theorem firstPairing_reverse_modEq (l : List ℤ) (η : Fin l.length → ℤ) :
    firstPairing l.reverse (η ∘ Fin.cast l.length_reverse ∘ Fin.rev) ≡
      den l.reverse * firstPairing l η [ZMOD num l] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨t, b, hl⟩
  · simp
  rw [List.concat_eq_append] at hl
  have hlen : t.length + 1 = l.length := by simp [hl]
  let e : Fin l.length := ⟨t.length, by omega⟩
  have he : (e : ℕ) + 1 = l.length := hlen
  obtain ⟨z, c, rfl⟩ := exists_eq_mulVec_add_smul_last e he η
  have h1 : firstPairing l.reverse
      ((chainMatrix l *ᵥ z) ∘ Fin.cast l.length_reverse ∘ Fin.rev) ≡ 0 [ZMOD num l] := by
    have := dvd_firstPairing_mulVec l.reverse
      (z ∘ (Fin.revPerm.trans (finCongr l.length_reverse)))
    rw [← chainMatrix_submatrix_rev, submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id, num_reverse] at this
    exact Int.modEq_zero_iff_dvd.2 this
  have h2 : firstPairing l.reverse (Pi.single e 1 ∘ Fin.cast l.length_reverse ∘ Fin.rev) =
      den l.reverse := by
    rw [firstPairing_reverse, sum_eq_single e]
    · rw [Pi.single_eq_same, mul_one]
      simp only [e, hl, List.take_left, List.reverse_append, List.reverse_singleton,
        List.singleton_append, den_cons, num_reverse]
    · exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]
    · exact fun h => absurd (mem_univ e) h
  have h3 := Int.modEq_zero_iff_dvd.2 (dvd_firstPairing_mulVec l z)
  have hadd : ∀ {m : ℕ} (w u v : Fin m → ℤ) (a : ℤ),
      w ⬝ᵥ (u + a • v) = w ⬝ᵥ u + a * (w ⬝ᵥ v) := fun w u v a => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [firstPairing] at h1 h2 h3 ⊢
  rw [show ∀ (u v : Fin l.length → ℤ) (g : Fin l.reverse.length → Fin l.length),
      (u + c • v) ∘ g = u ∘ g + c • (v ∘ g) from fun _ _ _ => rfl, hadd, hadd, h2,
    show tailNums l ⬝ᵥ Pi.single e 1 = 1 from firstPairing_single_last e he, mul_one]
  calc _ ≡ 0 + c * den l.reverse [ZMOD num l] := h1.add_right _
    _ = den l.reverse * (0 + c) := by ring
    _ ≡ _ [ZMOD num l] := (h3.symm.add_right c).mul_left _

variable {l : List ℤ} {p : ℕ}

/-- An affine labelling of least squares with step the class of the shifts has their
coefficients. -/
theorem HasShifts.eq_of_leastSquare {V : ℕ → ℕ} {ν ξ : Fin l.length → ℤ}
    (hs : HasShifts (chainMatrix l) p ν ξ V) (hl : ∀ b ∈ l, (2 : ℤ) ≤ b)
    (hnum : num l = (p : ℤ)) (hp : 2 ≤ p) {N a : ℤ} (hN : Even (N + num l + den l + 1))
    (ha : (p : ℤ) ∣ a - firstPairing l ν ∨ (p : ℤ) ∣ a + firstPairing l ν) {T : ℕ → ℕ}
    (hsymm : ∀ i : ℕ, i ≤ p → T (p - i) = T i)
    (h : ∀ i : ℕ, i ≤ p → leastSquare l (N + 2 * a * i) =
      l.length + 1 + 8 * T i - (2 * (i : ℚ) - p) ^ 2 / p) {i : ℕ} (hi : i ≤ p) :
    T i = V (min i (p - i)) := by
  have hmin : ∀ i, i ≤ p → T (min i (p - i)) = T i := fun i hi => by
    rcases le_total i (p - i) with e | e
    · rw [min_eq_left e]
    · rw [min_eq_right e, hsymm i hi]
  obtain ⟨ν', ξ', hs', hν'⟩ := exists_hasShifts_of_leastSquare (V := T) hl hnum hp hN
    (a := a) fun i hi => by rw [hmin i hi, h i hi]; ring
  have hsym := (isSymm_and_pos_chainMatrix hl).1
  have hdet : (chainMatrix l).det = (p : ℤ) := by rw [det_chainMatrix, hnum]
  rw [← hmin i hi]
  rcases ha with ha | ha
  · refine (hs.apply_min_eq hs' hsym hdet hp ?_ hi).symm
    exact exists_eq_add_mulVec_of_modEq (by rw [hν', hnum]; exact Int.modEq_iff_dvd.2 ha)
  · refine ((hs.neg hsym hdet hp).apply_min_eq hs' hsym hdet hp ?_ hi).symm
    refine exists_eq_add_mulVec_of_modEq ?_
    rw [hν', hnum, show firstPairing l (-ν) = -firstPairing l ν from dotProduct_neg _ _]
    exact Int.modEq_iff_dvd.2 (by rwa [sub_neg_eq_add])

/-- **The Berge parameter with its uniqueness.**  The least squares of a lens space surgery give
`(p, k)` on the Berge list and one of the two strings with `q k² ≡ -1` for its denominator `q`,
such that a labelling of that string with step `± 1 / k` has the same torsion numbers. -/
theorem exists_isBergeParameter_forall_eq (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (hnum : num l = (p : ℤ))
    (hp : 2 ≤ p) {N₀ a : ℤ} (hN : Even (N₀ + num l + den l + 1)) {T : ℕ → ℕ}
    (hsymm : ∀ i : ℕ, i ≤ p → T (p - i) = T i)
    (h : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 + 8 * T i - (2 * (i : ℚ) - p) ^ 2 / p)
    (hT : (∀ i, 2 * i ≤ p → 0 < T i) ∨ (AntitoneOn T {i | 2 * i ≤ p} ∧ T (p / 2) = 0)) :
    ∃ (k : ℤ) (l₀ : List ℤ), (l₀ = l ∨ l₀ = l.reverse) ∧ IsBergeParameter p k ∧
      (p : ℤ) ∣ den l₀ * k ^ 2 + 1 ∧
      ∀ (N a' : ℤ) (T' : ℕ → ℕ), Even (N + num l₀ + den l₀ + 1) →
        (∀ i : ℕ, i ≤ p → T' (p - i) = T' i) →
        ((p : ℤ) ∣ a' * k - 1 ∨ (p : ℤ) ∣ a' * k + 1) →
        (∀ i : ℕ, i ≤ p → leastSquare l₀ (N + 2 * a' * i) =
          l₀.length + 1 + 8 * T' i - (2 * (i : ℚ) - p) ^ 2 / p) →
        ∀ i : ℕ, i ≤ p → T' i = T i := by
  obtain ⟨k, hk, -, l', ν, ξ, hl', hdvd, hs, hν⟩ :=
    exists_isBergeParameter_of_leastSquare_eq hl hnum hp hN hsymm h hT
  refine ⟨k, l'.reverse, ?_, hk, hdvd, fun N a' T' hN' hsymm' ha' h' i hi => ?_⟩
  · rcases hl' with rfl | rfl <;> simp
  have htwo : ∀ b ∈ l'.reverse, (2 : ℤ) ≤ b := fun b hb => hl b (by
    rcases hl' with rfl | rfl <;> simpa using hb)
  have hnum' : num l'.reverse = (p : ℤ) := by
    rcases hl' with rfl | rfl <;> simp [num_reverse, hnum]
  set c := firstPairing l'.reverse (ν ∘ Fin.cast l'.length_reverse ∘ Fin.rev) with hc
  have hck : (p : ℤ) ∣ c * k + 1 := by
    have h1 := Int.modEq_iff_dvd.1 (firstPairing_reverse_modEq l' ν)
    rw [← num_reverse, hnum', hν, ← hc] at h1
    have := dvd_sub hdvd (h1.mul_right k)
    rwa [show den l'.reverse * k ^ 2 + 1 - (den l'.reverse * k - c) * k = c * k + 1 by ring] at this
  have hcancel : ∀ x : ℤ, (p : ℤ) ∣ x * k → (p : ℤ) ∣ x := fun x hx => by
    have := dvd_sub (hck.mul_left x) (hx.mul_left c)
    rwa [show x * (c * k + 1) - c * (x * k) = x by ring] at this
  have ha : (p : ℤ) ∣ a' - c ∨ (p : ℤ) ∣ a' + c := by
    rcases ha' with ha' | ha'
    · refine Or.inr (hcancel _ ?_)
      have := dvd_add ha' hck
      rwa [show a' * k - 1 + (c * k + 1) = (a' + c) * k by ring] at this
    · refine Or.inl (hcancel _ ?_)
      have := dvd_sub ha' hck
      rwa [show a' * k + 1 - (c * k + 1) = (a' - c) * k by ring] at this
  rw [hs.reverse.eq_of_leastSquare htwo hnum' hp hN' ha hsymm' h' hi]
  rw [show min (min i (p - i)) (p / 2) = min i (p - i) by omega]
  rcases le_total i (p - i) with e | e
  · rw [min_eq_left e]
  · rw [min_eq_right e, hsymm i hi]

end FarFloer.LensSpace
