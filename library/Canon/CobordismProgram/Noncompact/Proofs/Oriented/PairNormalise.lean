import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsSmooth

/-!
# Pairs of vectors made orthonormal

The orthonormal pair of an independent pair depends smoothly on it, fixes orthonormal pairs and
commutes with reading a pair in an orthonormal one.

## Main definitions

* `CobordismProgram.Oriented.orthPair`: the orthonormal pair of a pair.

## Main results

* `CobordismProgram.Oriented.isPair_orthPair`, `contDiffAt_orthPair`
* `CobordismProgram.Oriented.IsPair.orthPair_combination`
-/

open Canon
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Oriented

variable {N : ℕ}

/-- The orthonormal pair of an independent pair: the first vector normalised, and the normalised
part of the second orthogonal to it. -/
def orthPair (b : Fin 2 → Fin N → ℝ) : Fin 2 → Fin N → ℝ :=
  ![(√(∑ r, b 0 r * b 0 r))⁻¹ • b 0,
    (√((∑ r, b 0 r * b 0 r) * gramDet b))⁻¹ •
      ((∑ r, b 0 r * b 0 r) • b 1 - (∑ r, b 0 r * b 1 r) • b 0)]

/-- An independent pair has a first vector of positive length and a positive Gram determinant. -/
theorem pos_of_linearIndependent {b : Fin 2 → Fin N → ℝ} (hb : LinearIndependent ℝ b) :
    0 < ∑ r, b 0 r * b 0 r ∧ 0 < gramDet b := by
  have hsq : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < ∑ r, x r * x r := fun x hx ↦ by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨r, Finset.mem_univ r, mul_self_pos.2 hr⟩
  have h0 := hsq _ (hb.ne_zero 0)
  refine ⟨h0, ?_⟩
  set a := ∑ r, b 0 r * b 0 r
  set c := ∑ r, b 0 r * b 1 r
  have hx : a • b 1 - c • b 0 ≠ 0 := fun e ↦ by
    have h := (Fintype.linearIndependent_iff.1 hb) ![-c, a] (by
      rw [Fin.sum_univ_two]
      simpa [sub_eq_neg_add] using e) 1
    exact h0.ne' h
  have h1 := hsq _ hx
  have he : ∑ r, (a • b 1 - c • b 0) r * (a • b 1 - c • b 0) r = a * gramDet b := by
    have : ∀ r, (a • b 1 - c • b 0) r * (a • b 1 - c • b 0) r =
        a ^ 2 * (b 1 r * b 1 r) - 2 * a * c * (b 0 r * b 1 r) + c ^ 2 * (b 0 r * b 0 r) :=
      fun r ↦ by simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, gramDet,
      a, c]
    ring
  rw [he] at h1
  exact pos_of_mul_pos_right h1 h0.le

/-- The orthonormal pair is orthonormal. -/
theorem isPair_orthPair {b : Fin 2 → Fin N → ℝ} (h0 : 0 < ∑ r, b 0 r * b 0 r)
    (hd : 0 < gramDet b) : IsPair (orthPair b) := by
  set a := ∑ r, b 0 r * b 0 r with ha
  set c := ∑ r, b 0 r * b 1 r with hc
  have hs := Real.mul_self_sqrt h0.le
  have hs' := Real.mul_self_sqrt (mul_pos h0 hd).le
  have hsne := (Real.sqrt_pos.2 h0).ne'
  have hs'ne := (Real.sqrt_pos.2 (mul_pos h0 hd)).ne'
  have hg : gramDet b = a * (∑ r, b 1 r * b 1 r) - c ^ 2 := rfl
  have e00 : ∑ r, orthPair b 0 r * orthPair b 0 r = 1 := by
    have : ∀ r, orthPair b 0 r * orthPair b 0 r = (√a)⁻¹ * (√a)⁻¹ * (b 0 r * b 0 r) := fun r ↦ by
      simp [orthPair, ← ha]
      ring
    simp only [this, ← Finset.mul_sum, ← ha]
    field_simp
    linarith
  have e01 : ∑ r, orthPair b 0 r * orthPair b 1 r = 0 := by
    have : ∀ r, orthPair b 0 r * orthPair b 1 r = (√a)⁻¹ * (√(a * gramDet b))⁻¹ *
        (a * (b 0 r * b 1 r) - c * (b 0 r * b 0 r)) := fun r ↦ by
      simp [orthPair, ← ha, ← hc]
      ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← ha, ← hc]
    ring
  have e11 : ∑ r, orthPair b 1 r * orthPair b 1 r = 1 := by
    have : ∀ r, orthPair b 1 r * orthPair b 1 r = (√(a * gramDet b))⁻¹ * (√(a * gramDet b))⁻¹ *
        (a ^ 2 * (b 1 r * b 1 r) - 2 * a * c * (b 0 r * b 1 r) + c ^ 2 * (b 0 r * b 0 r)) :=
      fun r ↦ by
      simp [orthPair, ← ha, ← hc]
      ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← ha, ← hc]
    rw [← mul_inv, hs', hg]
    have : a * (a * (∑ r, b 1 r * b 1 r) - c ^ 2) ≠ 0 := by rw [← hg]; positivity
    rw [show a ^ 2 * (∑ r, b 1 r * b 1 r) - 2 * a * c * c + c ^ 2 * a =
      a * (a * (∑ r, b 1 r * b 1 r) - c ^ 2) by ring, inv_mul_cancel₀ this]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using e00
  · simpa using e01
  · simpa [mul_comm] using e01
  · simpa using e11

/-- An orthonormal pair stays. -/
theorem IsPair.orthPair_eq {u : Fin 2 → Fin N → ℝ} (hu : IsPair u) : orthPair u = u := by
  funext i
  fin_cases i <;> simp [orthPair, hu.gramDet_eq, hu 0 0, hu 0 1]

/-- The orthonormal pair depends smoothly on independent pairs. -/
theorem contDiffAt_orthPair {b : Fin 2 → Fin N → ℝ} (h0 : 0 < ∑ r, b 0 r * b 0 r)
    (hd : 0 < gramDet b) : ContDiffAt ℝ ∞ orthPair b := by
  have hb : ∀ i r, ContDiffAt ℝ ∞ (fun x : Fin 2 → Fin N → ℝ ↦ x i r) b := fun i r ↦
    ((contDiff_apply ℝ ℝ r).comp (contDiff_apply ℝ (Fin N → ℝ) i)).contDiffAt
  have hdot : ∀ i j, ContDiffAt ℝ ∞ (fun x : Fin 2 → Fin N → ℝ ↦ ∑ r, x i r * x j r) b :=
    fun i j ↦ ContDiffAt.sum fun r _ ↦ (hb i r).mul (hb j r)
  have hg : ContDiffAt ℝ ∞ (fun x : Fin 2 → Fin N → ℝ ↦ gramDet x) b :=
    ((hdot 0 0).mul (hdot 1 1)).sub ((hdot 0 1).pow 2)
  refine contDiffAt_pi.2 (Fin.forall_fin_two.2
    ⟨contDiffAt_pi.2 fun r ↦ ?_, contDiffAt_pi.2 fun r ↦ ?_⟩)
  · exact (((hdot 0 0).sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne').mul (hb 0 r)
  · exact ((((hdot 0 0).mul hg).sqrt (mul_pos h0 hd).ne').inv
      (Real.sqrt_pos.2 (mul_pos h0 hd)).ne').mul
        (((hdot 0 0).mul (hb 1 r)).sub ((hdot 0 1).mul (hb 0 r)))

/-- A pair read in an orthonormal pair has the same products. -/
theorem IsPair.sum_combination_eq {u : Fin 2 → Fin N → ℝ} (hu : IsPair u)
    {b : Fin 2 → Fin N → ℝ} {m : Fin 2 → Fin 2 → ℝ}
    (hb : ∀ j, b j = m j 0 • u 0 + m j 1 • u 1) (i j : Fin 2) :
    ∑ r, b i r * b j r = ∑ k, m i k * m j k := by
  rw [hb, hb, hu.sum_combination, Fin.sum_univ_two]

/-- The Gram determinant of a pair read in an orthonormal pair. -/
theorem IsPair.gramDet_combination {u : Fin 2 → Fin N → ℝ} (hu : IsPair u)
    {b : Fin 2 → Fin N → ℝ} {m : Fin 2 → Fin 2 → ℝ}
    (hb : ∀ j, b j = m j 0 • u 0 + m j 1 • u 1) : gramDet b = gramDet m := by
  simp only [gramDet, hu.sum_combination_eq hb]

/-- **Normalising commutes with reading in an orthonormal pair.** -/
theorem IsPair.orthPair_combination {u : Fin 2 → Fin N → ℝ} (hu : IsPair u)
    {b : Fin 2 → Fin N → ℝ} {m : Fin 2 → Fin 2 → ℝ}
    (hb : ∀ j, b j = m j 0 • u 0 + m j 1 • u 1) (j : Fin 2) :
    orthPair b j = orthPair m j 0 • u 0 + orthPair m j 1 • u 1 := by
  have hd := hu.sum_combination_eq hb
  have hg := hu.gramDet_combination hb
  fin_cases j <;> funext r <;> simp only [orthPair, hg, hd] <;> simp [hb] <;> ring

/-- The Gram determinant of two vectors in the plane. -/
theorem gramDet_eq_det_sq (m : Fin 2 → Fin 2 → ℝ) :
    gramDet m = (m 0 0 * m 1 1 - m 0 1 * m 1 0) ^ 2 := by
  simp [gramDet, Fin.sum_univ_two]
  ring

/-- An orthonormal pair in the plane is an orthogonal matrix. -/
theorem IsPair.mem_orthogonalGroup {m : Fin 2 → Fin 2 → ℝ} (hm : IsPair m) :
    Matrix.of m ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff _ _).2 (Matrix.ext fun i j ↦ ?_)
  exact (hm i j).trans Matrix.one_apply.symm

end CobordismProgram.Oriented

end
