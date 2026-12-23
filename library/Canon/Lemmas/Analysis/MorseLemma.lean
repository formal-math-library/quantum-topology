/-
The Morse lemma in the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.MorseLemma.Basic

/-!
# The Morse lemma in the plane

Near a nondegenerate critical point, a smooth function on the Euclidean plane is, in a suitable
smooth chart, its critical value plus a signed sum of two squares.

* `MorseLemma.fderiv_meanFDeriv_zero`: the differential at the origin of Hadamard's mean
  differential is half of the second differential.
* `MorseLemma.exists_equiv_diagonal`: a nondegenerate symmetric bilinear form on the plane is
  twice `diag(ε₁, ε₂)` with signs `ε₁ ≤ ε₂` in suitable linear coordinates of positive
  determinant.
* `MorseLemma.exists_quadratic_coefficients`: Hadamard's lemma to second order in the plane.
* `MorseLemma.exists_normal_form_map`: completing the square with smooth coefficients.
* `MorseLemma.exists_chart_plane`: the Morse lemma for a critical point at the origin of `ℝ × ℝ`
  whose second differential is already diagonal; the chart is tangent to the identity.
* `MorseLemma.exists_contDiff_eventuallyEq`: a function smooth near a point agrees near it with
  a globally smooth function.
* `MorseLemma.exists_chart'`, `MorseLemma.exists_chart`: the Morse lemma in the Euclidean
  plane, with and without the statement that the chart can be taken with a differential of
  positive determinant at the critical point.

The function is assumed smooth at all points near the critical point.  (Smoothness at the
critical point alone, in the sense of `ContDiffAt ℝ ∞`, only gives for each finite order a
neighbourhood on which the function has that order of differentiability, and the conclusion
would then fail.)
-/

open scoped Topology ContDiff
open Filter Set MeasureTheory

namespace MorseLemma

section Hadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- The differential at the origin of the mean differential of a smooth map is half of its
second differential at the origin. -/
theorem fderiv_meanFDeriv_zero {f : E → F} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (Hadamard.meanFDeriv f) 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by simp)
  have hd : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by simp)
  have key := hasFDerivWithinAt_intervalIntegral_of_convex (K := (univ : Set E))
    (ψ := fun q s => fderiv ℝ f (s • q))
    (D := fun p s => s • fderiv ℝ (fderiv ℝ f) (s • p)) convex_univ
    (fun p _ => (h1.continuous.comp (continuous_id.smul continuous_const)).continuousOn)
    (fun p _ s _ => by
      have h3 : HasFDerivAt (fun q : E => s • q) (s • ContinuousLinearMap.id ℝ E) p :=
        (hasFDerivAt_id p).const_smul s
      have h4 := ((hd (s • p)).hasFDerivAt.comp p h3).hasFDerivWithinAt (s := univ)
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h4
      exact h4)
    (by
      refine Continuous.continuousOn ?_
      have : Continuous fun z : E × ℝ => z.2 • fderiv ℝ (fderiv ℝ f) (z.2 • z.1) :=
        continuous_snd.smul (h2.continuous.comp (continuous_snd.smul continuous_fst))
      exact this) (mem_univ (0 : E))
  rw [hasFDerivWithinAt_univ] at key
  have h5 : Hadamard.meanFDeriv f = fun p => ∫ s in (0 : ℝ)..1, fderiv ℝ f (s • p) := rfl
  rw [h5, key.fderiv]
  simp only [smul_zero]
  rw [intervalIntegral.integral_smul_const]
  simp

end Hadamard

section LinearAlgebra

variable {H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}

/-- Two vectors of the plane, the first not isotropic for a bilinear form and the second
nonzero and orthogonal to the first, are the images of the coordinate vectors under a linear
isomorphism from `ℝ × ℝ`. -/
theorem exists_equiv_of_orthogonal {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (h11 : H v₁ v₁ ≠ 0)
    (h12 : H v₁ v₂ = 0) (h2 : v₂ ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ p, L p = p.1 • v₁ + p.2 • v₂ := by
  let Lm : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight v₁ + (LinearMap.snd ℝ ℝ ℝ).smulRight v₂
  have hLm : ∀ p, Lm p = p.1 • v₁ + p.2 • v₂ := fun p => rfl
  have hinj : Function.Injective Lm := by
    refine (injective_iff_map_eq_zero Lm).2 fun p hp => ?_
    rw [hLm] at hp
    have h3 := congrArg (H v₁) hp
    simp only [map_add, map_smul, smul_eq_mul, h12, mul_zero, add_zero, map_zero] at h3
    have h4 : p.1 = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h h11
    rw [h4, zero_smul, zero_add] at hp
    have h5 : p.2 = 0 := by
      rcases smul_eq_zero.1 hp with h | h
      · exact h
      · exact absurd h h2
    exact Prod.ext h4 h5
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  exact ⟨(Lm.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, fun p => rfl⟩

/-- A nondegenerate symmetric bilinear form on the plane has an orthogonal pair of
non-isotropic vectors. -/
theorem exists_orthogonal (hs : ∀ u v, H u v = H v u)
    (hn : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∃ v, H u v ≠ 0) :
    ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2), H v₁ v₁ ≠ 0 ∧ H v₁ v₂ = 0 ∧ H v₂ v₂ ≠ 0 := by
  -- a non-isotropic vector, by polarisation
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, H v₁ v₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    obtain ⟨v, hv⟩ := hn u hu
    have h := hcon (u + v)
    simp only [map_add, add_apply, hcon u, hcon v, hs v u] at h
    exact hv (by linarith)
  -- a nonzero vector orthogonal to it
  obtain ⟨v₂, hv₂, hv₂0⟩ : ∃ v₂, H v₁ v₂ = 0 ∧ v₂ ≠ 0 := by
    have hlt : Module.finrank ℝ ℝ < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := (H v₁ : _ →ₗ[ℝ] ℝ)) hlt
    obtain ⟨v₂, hv₂, hv₂0⟩ := (Submodule.ne_bot_iff _).1 hker
    exact ⟨v₂, hv₂, hv₂0⟩
  refine ⟨v₁, v₂, hv₁, hv₂, ?_⟩
  obtain ⟨L, hL⟩ := exists_equiv_of_orthogonal hv₁ hv₂ hv₂0
  obtain ⟨v, hv⟩ := hn v₂ hv₂0
  intro h22
  apply hv
  obtain ⟨p, rfl⟩ := L.surjective v
  rw [hL]
  simp [h22, hs v₂ v₁, hv₂]

/-- A non-isotropic vector can be rescaled so that the form takes the value `2` or `-2` on
it. -/
theorem exists_smul_eq_two_mul {v : EuclideanSpace ℝ (Fin 2)} (hv : H v v ≠ 0) :
    ∃ c ε : ℝ, (ε = 1 ∨ ε = -1) ∧ H (c • v) (c • v) = 2 * ε := by
  have hc : ∀ c : ℝ, H (c • v) (c • v) = c * c * H v v := fun c => by
    simp [mul_assoc]
  rcases lt_or_gt_of_ne hv with h | h
  · refine ⟨√(2 / (-(H v v))), -1, Or.inr rfl, ?_⟩
    rw [hc, Real.mul_self_sqrt (div_nonneg zero_le_two (neg_nonneg.2 h.le))]
    field_simp
  · refine ⟨√(2 / H v v), 1, Or.inl rfl, ?_⟩
    rw [hc, Real.mul_self_sqrt (div_nonneg zero_le_two h.le)]
    field_simp

/-- A linear map from `ℝ × ℝ` is determined by the images of the two coordinate vectors. -/
theorem equiv_apply (L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul]

/-- The images of the two coordinate vectors under a linear isomorphism from `ℝ × ℝ` onto the
Euclidean plane have a nonzero determinant in the standard coordinates. -/
theorem det_ne_zero (L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0 ≠ 0 := by
  intro h
  have h1 : L (L (0, 1) 1, -(L (1, 0) 1)) = 0 := by
    rw [equiv_apply L]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linarith
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
  have h2 := (Prod.ext_iff.1 ((map_eq_zero_iff L L.injective).1 h1))
  simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h2
  have h3 : L (L (0, 1) 0, -(L (1, 0) 0)) = 0 := by
    rw [equiv_apply L]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        h2.1, h2.2]
      ring
  have h4 := (Prod.ext_iff.1 ((map_eq_zero_iff L L.injective).1 h3))
  simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h4
  have h5 : L (1, 0) = 0 := by
    ext i
    fin_cases i
    · simpa using h4.2
    · simpa using h2.2
  have h6 := (Prod.ext_iff.1 ((map_eq_zero_iff L L.injective).1 h5)).1
  simp at h6

/-- If the images of the coordinate vectors under a linear isomorphism `L` from `ℝ × ℝ` onto
the Euclidean plane have positive determinant in the standard coordinates, then so have the
images of the standard basis vectors under the inverse of `L`. -/
theorem det_symm_pos (L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : 0 < L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0) :
    0 < (L.symm (EuclideanSpace.single 0 1)).1 * (L.symm (EuclideanSpace.single 1 1)).2 -
      (L.symm (EuclideanSpace.single 1 1)).1 * (L.symm (EuclideanSpace.single 0 1)).2 := by
  have hP := equiv_apply L (L.symm (EuclideanSpace.single 0 1))
  have hQ := equiv_apply L (L.symm (EuclideanSpace.single 1 1))
  rw [L.apply_symm_apply] at hP hQ
  have E1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hP
  have E2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hP
  have E3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hQ
  have E4 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hQ
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    if_true, one_ne_zero, zero_ne_one, if_false] at E1 E2 E3 E4
  have key : ((L.symm (EuclideanSpace.single 0 1)).1 * (L.symm (EuclideanSpace.single 1 1)).2 -
      (L.symm (EuclideanSpace.single 1 1)).1 * (L.symm (EuclideanSpace.single 0 1)).2) *
      (L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0) = 1 := by
    linear_combination (-((L.symm (EuclideanSpace.single 1 1)).1 * L (1, 0) 1 +
      (L.symm (EuclideanSpace.single 1 1)).2 * L (0, 1) 1)) * E1 - E4 +
      ((L.symm (EuclideanSpace.single 1 1)).1 * L (1, 0) 0 +
      (L.symm (EuclideanSpace.single 1 1)).2 * L (0, 1) 0) * E2
  exact (pos_iff_pos_of_mul_pos (by rw [key]; exact one_pos)).2 h

/-- Diagonalisation of a nondegenerate symmetric bilinear form on the plane by an orthogonal
pair of vectors: the form is twice `diag(ε₁, ε₂)` on the pair, with signs `ε₁ ≤ ε₂`. -/
theorem exists_orthogonal_normalised (hs : ∀ u v, H u v = H v u)
    (hn : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∃ v, H u v ≠ 0) :
    ∃ (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) (ε₁ ε₂ : ℝ), (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧ H w₁ w₁ = 2 * ε₁ ∧ H w₁ w₂ = 0 ∧ H w₂ w₂ = 2 * ε₂ := by
  obtain ⟨v₁, v₂, h1, h12, h2⟩ := exists_orthogonal hs hn
  obtain ⟨c₁, ε₁, hε₁, hc₁⟩ := exists_smul_eq_two_mul h1
  obtain ⟨c₂, ε₂, hε₂, hc₂⟩ := exists_smul_eq_two_mul h2
  have h12' : H (c₁ • v₁) (c₂ • v₂) = 0 := by simp [h12]
  rcases le_total ε₁ ε₂ with hle | hle
  · exact ⟨_, _, ε₁, ε₂, hε₁, hε₂, hle, hc₁, h12', hc₂⟩
  · exact ⟨_, _, ε₂, ε₁, hε₂, hε₁, hle, hc₂, by rw [hs, h12'], hc₁⟩

/-- Diagonalisation of a nondegenerate symmetric bilinear form on the plane: in suitable
linear coordinates, which can be taken of positive determinant, it is twice `diag(ε₁, ε₂)`
with signs `ε₁ ≤ ε₂`. -/
theorem exists_equiv_diagonal (hs : ∀ u v, H u v = H v u)
    (hn : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∃ v, H u v ≠ 0) :
    ∃ (L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ε₁ ε₂ : ℝ), (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧ H (L (1, 0)) (L (1, 0)) = 2 * ε₁ ∧
      H (L (1, 0)) (L (0, 1)) = 0 ∧ H (L (0, 1)) (L (1, 0)) = 0 ∧
      H (L (0, 1)) (L (0, 1)) = 2 * ε₂ ∧
      0 < L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0 := by
  obtain ⟨w₁, w₂, ε₁, ε₂, hε₁, hε₂, hle, h1, h12, h2⟩ := exists_orthogonal_normalised hs hn
  have hne₁ : (2 : ℝ) * ε₁ ≠ 0 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hne₂ : (2 : ℝ) * ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hw₂ : w₂ ≠ 0 := fun h => hne₂ (by rw [← h2, h]; simp)
  obtain ⟨L, hL⟩ := exists_equiv_of_orthogonal (h1 ▸ hne₁) h12 hw₂
  have e1 : L (1, 0) = w₁ := by simp [hL]
  have e2 : L (0, 1) = w₂ := by simp [hL]
  rcases lt_or_gt_of_ne (det_ne_zero L) with hdet | hdet
  · -- reverse the first vector
    have h1' : H (-w₁) (-w₁) = 2 * ε₁ := by simp [h1]
    have h12' : H (-w₁) w₂ = 0 := by simp [h12]
    obtain ⟨L', hL'⟩ := exists_equiv_of_orthogonal (h1' ▸ hne₁) h12' hw₂
    have e1' : L' (1, 0) = -w₁ := by simp [hL']
    have e2' : L' (0, 1) = w₂ := by simp [hL']
    refine ⟨L', ε₁, ε₂, hε₁, hε₂, hle, by rw [e1', h1'], by rw [e1', e2', h12'],
      by rw [e1', e2', hs, h12'], by rw [e2', h2], ?_⟩
    rw [e1, e2] at hdet
    rw [e1', e2']
    simp only [PiLp.neg_apply]
    linarith
  · exact ⟨L, ε₁, ε₂, hε₁, hε₂, hle, by rw [e1, h1], by rw [e1, e2, h12],
      by rw [e1, e2, hs, h12], by rw [e2, h2], hdet⟩

end LinearAlgebra

section Plane

/-- A continuous bilinear form on `ℝ × ℝ` in coordinates. -/
theorem bilin_apply_self (T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (p : ℝ × ℝ) :
    T p p = T (1, 0) (1, 0) * p.1 ^ 2 + (T (1, 0) (0, 1) + T (0, 1) (1, 0)) * (p.1 * p.2) +
      T (0, 1) (0, 1) * p.2 ^ 2 := by
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Hadamard's lemma to second order in the plane: a smooth function vanishing to first order
at the origin is a quadratic form in the coordinates with smooth coefficients, whose values at
the origin are given by the second differential. -/
theorem exists_quadratic_coefficients {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : fderiv ℝ f 0 = 0) :
    ∃ a b c : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧
      a 0 = 1 / 2 * fderiv ℝ (fderiv ℝ f) 0 (1, 0) (1, 0) ∧
      b 0 = 1 / 2 * (fderiv ℝ (fderiv ℝ f) 0 (1, 0) (0, 1) +
        fderiv ℝ (fderiv ℝ f) 0 (0, 1) (1, 0)) ∧
      c 0 = 1 / 2 * fderiv ℝ (fderiv ℝ f) 0 (0, 1) (0, 1) ∧
      ∀ p, f p = a p * p.1 ^ 2 + b p * (p.1 * p.2) + c p * p.2 ^ 2 := by
  have hA : ContDiff ℝ ∞ (Hadamard.meanFDeriv f) := Hadamard.contDiff_meanFDeriv hf
  have hB : ContDiff ℝ ∞ (Hadamard.meanFDeriv (Hadamard.meanFDeriv f)) :=
    Hadamard.contDiff_meanFDeriv hA
  have hB0 : Hadamard.meanFDeriv (Hadamard.meanFDeriv f) 0 =
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
    rw [Hadamard.meanFDeriv_zero, fderiv_meanFDeriv_zero hf]
  have hfp : ∀ p, f p = Hadamard.meanFDeriv (Hadamard.meanFDeriv f) p p p := by
    intro p
    rw [Hadamard.meanFDeriv_apply hA, Hadamard.meanFDeriv_zero, h1, sub_zero,
      Hadamard.meanFDeriv_apply hf, h0, sub_zero]
  refine ⟨fun p => Hadamard.meanFDeriv (Hadamard.meanFDeriv f) p (1, 0) (1, 0),
    fun p => Hadamard.meanFDeriv (Hadamard.meanFDeriv f) p (1, 0) (0, 1) +
      Hadamard.meanFDeriv (Hadamard.meanFDeriv f) p (0, 1) (1, 0),
    fun p => Hadamard.meanFDeriv (Hadamard.meanFDeriv f) p (0, 1) (0, 1),
    (hB.clm_apply contDiff_const).clm_apply contDiff_const,
    ((hB.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hB.clm_apply contDiff_const).clm_apply contDiff_const),
    (hB.clm_apply contDiff_const).clm_apply contDiff_const, ?_, ?_, ?_, fun p => ?_⟩
  · simp [hB0]
  · simp [hB0, mul_add]
  · simp [hB0]
  · rw [hfp p]
    exact bilin_apply_self _ p

/-- Completing the square: with `x ^ 2 = ε₁ * A` and `y ^ 2 = ε₁ * ε₂ * (4 * A * C - B ^ 2)`
for signs `ε₁`, `ε₂`, the quadratic form `A s ^ 2 + B s t + C t ^ 2` is the signed sum of two
squares. -/
theorem complete_square {ε₁ ε₂ A B C x y : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hA : A ≠ 0) (hx0 : x ≠ 0) (hx : x ^ 2 = ε₁ * A)
    (hy : y ^ 2 = ε₁ * ε₂ * (4 * A * C - B ^ 2)) (s t : ℝ) :
    A * s ^ 2 + B * (s * t) + C * t ^ 2 =
      ε₁ * (x * s + x * (B / (2 * A)) * t) ^ 2 + ε₂ * (y / (2 * x) * t) ^ 2 := by
  have e : ε₁ * (x * s + x * (B / (2 * A)) * t) ^ 2 + ε₂ * (y / (2 * x) * t) ^ 2 =
      ε₁ * x ^ 2 * (s + B / (2 * A) * t) ^ 2 + ε₂ * y ^ 2 / (4 * x ^ 2) * t ^ 2 := by
    field_simp
    ring
  rw [e, hx, hy]
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> field_simp <;> ring

/-- The change of coordinates of the Morse lemma: a quadratic form in the coordinates of the
plane with smooth coefficients, equal to `diag(ε₁, ε₂)` at the origin, is `ε₁ u ^ 2 + ε₂ w ^ 2`
in coordinates `(u, w)` that are smooth near the origin and tangent to the identity there. -/
theorem exists_normal_form_map {a b c : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (ha0 : a 0 = ε₁) (hb0 : b 0 = 0) (hc0 : c 0 = ε₂) :
    ∃ (Φ : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      Φ 0 = 0 ∧ HasFDerivAt Φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 ∧
      ∀ p ∈ U, a p * p.1 ^ 2 + b p * (p.1 * p.2) + c p * p.2 ^ 2 =
        ε₁ * (Φ p).1 ^ 2 + ε₂ * (Φ p).2 ^ 2 := by
  have hsq₁ : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hsq₂ : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  -- the two functions that must stay positive
  set α : ℝ × ℝ → ℝ := fun p => ε₁ * a p with hα
  set δ : ℝ × ℝ → ℝ := fun p => ε₁ * ε₂ * (4 * a p * c p - b p ^ 2) with hδ
  have hαs : ContDiff ℝ ∞ α := contDiff_const.mul ha
  have hδs : ContDiff ℝ ∞ δ :=
    contDiff_const.mul (((contDiff_const.mul ha).mul hc).sub (hb.pow 2))
  have hα0 : α 0 = 1 := by simp only [hα, ha0, hsq₁]
  have hδ0 : δ 0 = 4 := by
    simp only [hδ, ha0, hb0, hc0]
    linear_combination (4 * ε₂ * ε₂) * hsq₁ + 4 * hsq₂
  set U : Set (ℝ × ℝ) := {p | 0 < α p ∧ 0 < δ p} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hαs.continuous).inter (isOpen_lt continuous_const hδs.continuous)
  have h0U : (0 : ℝ × ℝ) ∈ U := ⟨by rw [hα0]; norm_num, by rw [hδ0]; norm_num⟩
  have haU : ∀ p ∈ U, a p ≠ 0 := by
    intro p hp h
    have := hp.1
    simp only [hα, h, mul_zero, lt_self_iff_false] at this
  -- the coefficients of the change of coordinates
  have hm₁ : ContDiffOn ℝ ∞ (fun p => √(α p)) U :=
    hαs.contDiffOn.sqrt fun p hp => hp.1.ne'
  have hm₂ : ContDiffOn ℝ ∞ (fun p => √(α p) * (b p / (2 * a p))) U :=
    hm₁.mul (hb.contDiffOn.div (contDiffOn_const.mul ha.contDiffOn) fun p hp =>
      mul_ne_zero two_ne_zero (haU p hp))
  have hm₃ : ContDiffOn ℝ ∞ (fun p => √(δ p) / (2 * √(α p))) U :=
    (hδs.contDiffOn.sqrt fun p hp => hp.2.ne').div (contDiffOn_const.mul hm₁) fun p hp =>
      mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 hp.1)
  have hd : ∀ {m : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ m U → HasFDerivAt m (fderiv ℝ m 0) 0 :=
    fun hm => ((hm.contDiffAt (hUo.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun p => (√(α p) * p.1 + √(α p) * (b p / (2 * a p)) * p.2,
    √(δ p) / (2 * √(α p)) * p.2), U, hUo, h0U, ?_, ?_, ?_, ?_⟩
  · exact ((hm₁.mul contDiffOn_fst).add (hm₂.mul contDiffOn_snd)).prodMk
      (hm₃.mul contDiffOn_snd)
  · simp
  · have h := (((hd hm₁).mul hasFDerivAt_fst).add ((hd hm₂).mul hasFDerivAt_snd)).prodMk
      ((hd hm₃).mul hasFDerivAt_snd)
    refine h.congr_fderiv ?_
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq zero_le_two
    ext <;> simp [hα0, hδ0, hb0, h4]
  · intro p hp
    exact complete_square hε₁ hε₂ (haU p hp) (Real.sqrt_ne_zero'.2 hp.1)
      (Real.sq_sqrt hp.1.le) (Real.sq_sqrt hp.2.le) p.1 p.2

end Plane

/-- The Morse lemma for a smooth function on `ℝ × ℝ` whose critical point at the origin is
already in diagonal form: if `f 0 = 0`, the differential of `f` vanishes at the origin and the
second differential there is twice `diag(ε₁, ε₂)` for signs `ε₁`, `ε₂`, then inside any
neighbourhood `V` of the origin there is a smooth chart, with smooth inverse and tangent to the
identity at the origin, in which `f` is `ε₁ u ^ 2 + ε₂ w ^ 2`. -/
theorem exists_chart_plane {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : fderiv ℝ f 0 = 0) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (h11 : fderiv ℝ (fderiv ℝ f) 0 (1, 0) (1, 0) = 2 * ε₁)
    (h12 : fderiv ℝ (fderiv ℝ f) 0 (1, 0) (0, 1) = 0)
    (h21 : fderiv ℝ (fderiv ℝ f) 0 (0, 1) (1, 0) = 0)
    (h22 : fderiv ℝ (fderiv ℝ f) 0 (0, 1) (0, 1) = 2 * ε₂)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (h0V : (0 : ℝ × ℝ) ∈ V) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), (0 : ℝ × ℝ) ∈ φ.source ∧ φ.source ⊆ V ∧
      φ 0 = 0 ∧ HasFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ q ∈ φ.target, f (φ.symm q) = ε₁ * q.1 ^ 2 + ε₂ * q.2 ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, ha0, hb0, hc0, hf'⟩ := exists_quadratic_coefficients hf h0 h1
  rw [h11] at ha0
  rw [h12, h21] at hb0
  rw [h22] at hc0
  obtain ⟨Φ, U, hU, h0U, hΦ, hΦ0, hΦ', hid⟩ := exists_normal_form_map ha hb hc hε₁ hε₂
    (by rw [ha0]; ring) (by rw [hb0]; ring) (by rw [hc0]; ring)
  obtain ⟨φ, h0φ, hφUV, hφ, hφs, hφt⟩ := exists_openPartialHomeomorph (hU.inter hV)
    ⟨h0U, h0V⟩ (hΦ.mono inter_subset_left) (e := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) hΦ'
  refine ⟨φ, h0φ, fun p hp => (hφUV hp).2, by rw [hφ, hΦ0],
    hΦ'.congr_of_eventuallyEq (Eventually.of_forall hφ), hφs, hφt, fun q hq => ?_⟩
  rw [hf', hid _ (hφUV (φ.map_target hq)).1, ← hφ, φ.right_inv hq]

/-- A function that is smooth near a point agrees near that point with a globally smooth
function. -/
theorem exists_contDiff_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {g : E → ℝ} {y₀ : E} (hg : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 y₀] g := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hg
  let ρ : ContDiffBump y₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => ρ y * g y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball y₀ r
    · exact ρ.contDiffAt.mul (hball y hy)
    · have hy' : y ∉ tsupport ρ := by
        rw [ρ.tsupport_eq]
        intro h
        exact hy (Metric.closedBall_subset_ball (half_lt_self hr) h)
      have h0 : (fun y => ρ y * g y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · filter_upwards [ρ.eventuallyEq_one] with y hy
    simp [hy]

/-- **The Morse lemma in the plane**, with a chart of positive determinant.  Let `g` be a real
function on the Euclidean plane that is smooth near `y₀`, with a nondegenerate critical point
at `y₀`.  Then there are a smooth chart `φ` around `y₀`, with smooth inverse and `φ y₀ = 0`,
and signs `ε₁ ≤ ε₂` such that `g = g y₀ + ε₁ u ^ 2 + ε₂ w ^ 2` in the coordinates `(u, w)` of
the chart; moreover the differential of `φ` at `y₀` has positive determinant with respect to
the standard bases of the Euclidean plane and of `ℝ × ℝ`. -/
theorem exists_chart' {g : EuclideanSpace ℝ (Fin 2) → ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y) (h1 : fderiv ℝ g y₀ = 0)
    (h2 : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) y₀ u v ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ)) (ε₁ ε₂ : ℝ),
      y₀ ∈ φ.source ∧ φ y₀ = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧
      (∀ q ∈ φ.target, g (φ.symm q) = g y₀ + ε₁ * q.1 ^ 2 + ε₂ * q.2 ^ 2) ∧
      0 < (fderiv ℝ φ y₀ (EuclideanSpace.single 0 1)).1 *
          (fderiv ℝ φ y₀ (EuclideanSpace.single 1 1)).2 -
        (fderiv ℝ φ y₀ (EuclideanSpace.single 1 1)).1 *
          (fderiv ℝ φ y₀ (EuclideanSpace.single 0 1)).2 := by
  have hs : ∀ u v, fderiv ℝ (fderiv ℝ g) y₀ u v = fderiv ℝ (fderiv ℝ g) y₀ v u := by
    refine (hg.self_of_nhds.isSymmSndFDerivAt ?_).eq
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  obtain ⟨L, ε₁, ε₂, hε₁, hε₂, hle, H11, H12, H21, H22, hdet⟩ := exists_equiv_diagonal hs h2
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hg
  obtain ⟨t, ht, hto, hy₀t⟩ := eventually_nhds_iff.1 hGg
  -- the function in linear coordinates centred at the critical point
  have hτ : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => y₀ + L p)
      (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := fun p =>
    (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.const_add y₀
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => G (y₀ + L p) - g y₀ :=
    (hG.comp (contDiff_const.add L.contDiff)).sub contDiff_const
  have hfd : fderiv ℝ (fun p : ℝ × ℝ => G (y₀ + L p) - g y₀) = fun p =>
      (fderiv ℝ G (y₀ + L p)).comp (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    funext p
    exact ((((hG.differentiable (by simp)) _).hasFDerivAt.comp p (hτ p)).sub_const _).fderiv
  have hG1 : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hfdd : ∀ u v, fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => G (y₀ + L p) - g y₀) 0 u v =
      fderiv ℝ (fderiv ℝ g) y₀ (L u) (L v) := by
    intro u v
    have hA : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ G (y₀ + L p))
        ((fderiv ℝ (fderiv ℝ G) (y₀ + L 0)).comp
          (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 :=
      ((hG1.differentiable (by simp)) _).hasFDerivAt.comp 0 (hτ 0)
    have hB := hA.clm_comp (hasFDerivAt_const (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0)
    rw [hfd, hB.fderiv, ← hGg.fderiv.fderiv_eq]
    simp
  obtain ⟨φ, h0φ, hφV, hφ0, hφ', hφs, hφt, hid⟩ := exists_chart_plane hf
    (by simp [hGg.self_of_nhds]) (by rw [hfd]; simp [hGg.fderiv_eq, h1]) hε₁ hε₂
    (by rw [hfdd, H11]) (by rw [hfdd, H12]) (by rw [hfdd, H21]) (by rw [hfdd, H22])
    (hto.preimage (f := fun p : ℝ × ℝ => y₀ + L p) (by fun_prop)) (by simpa using hy₀t)
  -- transport the chart back to the Euclidean plane
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun y => L.symm (y - y₀)
      invFun := fun p => y₀ + L p
      left_inv := fun y => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : ContDiff ℝ ∞ e := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hes : ContDiff ℝ ∞ e.symm := contDiff_const.add L.contDiff
  have he0 : e y₀ = 0 := by simp [e]
  have he' : HasFDerivAt e (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) y₀ :=
    (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).hasFDerivAt.comp y₀
      ((hasFDerivAt_id y₀).sub_const y₀)
  have hφe : fderiv ℝ (e.transOpenPartialHomeomorph φ) y₀ =
      (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := by
    rw [← he0] at hφ'
    exact (hφ'.comp y₀ he').fderiv
  refine ⟨e.transOpenPartialHomeomorph φ, ε₁, ε₂, ?_, ?_, ?_, ?_, hε₁, hε₂, hle, ?_, ?_⟩
  · simpa [e] using h0φ
  · simpa [e] using hφ0
  · exact hφs.comp he.contDiffOn fun y hy => hy
  · exact hes.comp_contDiffOn hφt
  · intro q hq
    have h3 := hid q hq
    have h4 : G (y₀ + L (φ.symm q)) = g (y₀ + L (φ.symm q)) := ht _ (hφV (φ.map_target hq))
    rw [h4] at h3
    have h5 : (e.transOpenPartialHomeomorph φ).symm q = y₀ + L (φ.symm q) := rfl
    rw [h5]
    linarith
  · rw [hφe]
    exact det_symm_pos L hdet

/-- **The Morse lemma in the plane.**  Let `g` be a real function on the Euclidean plane that
is smooth near `y₀`, with a nondegenerate critical point at `y₀`.  Then there are a smooth
chart `φ` around `y₀`, with smooth inverse and `φ y₀ = 0`, and signs `ε₁ ≤ ε₂` such that
`g = g y₀ + ε₁ u ^ 2 + ε₂ w ^ 2` in the coordinates `(u, w)` of the chart. -/
theorem exists_chart {g : EuclideanSpace ℝ (Fin 2) → ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y) (h1 : fderiv ℝ g y₀ = 0)
    (h2 : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) y₀ u v ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ)) (ε₁ ε₂ : ℝ),
      y₀ ∈ φ.source ∧ φ y₀ = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧
      ∀ q ∈ φ.target, g (φ.symm q) = g y₀ + ε₁ * q.1 ^ 2 + ε₂ * q.2 ^ 2 := by
  obtain ⟨φ, ε₁, ε₂, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := exists_chart' hg h1 h2
  exact ⟨φ, ε₁, ε₂, h3, h4, h5, h6, h7, h8, h9, h10⟩

end MorseLemma
