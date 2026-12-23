import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The unit vector orthogonal to the preimage of a line

Let `D` be a linear map to `ℝ⁴` and `e` a vector for which the last two coordinates of `D e` do not
vanish together.  The vectors `c` for which the last two coordinates of `D c` are proportional to
those of `D e` form a hyperplane, and `AdditionalLemmas.NormalDiscs.unitNormal` is a unit vector
orthogonal to it.

## Main results

* `AdditionalLemmas.NormalDiscs.eq_or_eq_neg_unitNormal`: it is unique up to sign.
* `AdditionalLemmas.NormalDiscs.contDiffAt_unitNormal`: it depends smoothly on `D`.
-/

open Set Topology Filter
open scoped ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

/-- Euclidean four-space. -/
abbrev E₄ : Type := EuclideanSpace ℝ (Fin (3 + 1))

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The functional whose kernel is the set of directions `c` for which the last two coordinates of
`D c` are proportional to those of `D e`. -/
def slope (D : P →L[ℝ] E₄) (e : P) : P →L[ℝ] ℝ :=
  D e 2 • (EuclideanSpace.proj 3 : E₄ →L[ℝ] ℝ).comp D -
    D e 3 • (EuclideanSpace.proj 2 : E₄ →L[ℝ] ℝ).comp D

/-- The functional is a determinant of two by two numbers. -/
theorem slope_apply (D : P →L[ℝ] E₄) (e c : P) :
    slope D e c = D e 2 * D c 3 - D e 3 * D c 2 := by
  simp [slope]

/-- It vanishes at `c` exactly when `D` maps some `c - t • e` to the plane of the first two
coordinates. -/
theorem slope_eq_zero_iff {D : P →L[ℝ] E₄} {e : P} (he : ¬(D e 2 = 0 ∧ D e 3 = 0)) (c : P) :
    slope D e c = 0 ↔ ∃ t : ℝ, D (c - t • e) 2 = 0 ∧ D (c - t • e) 3 = 0 := by
  rw [slope_apply]
  simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · intro h
    rcases eq_or_ne (D e 2) 0 with h2 | h2
    · have h3 : D e 3 ≠ 0 := fun h3 => he ⟨h2, h3⟩
      refine ⟨D c 3 / D e 3, ?_, by field_simp; ring⟩
      rw [h2, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      rw [h2, mul_zero, sub_zero]
      exact h.resolve_left h3
    · exact ⟨D c 2 / D e 2, by field_simp; ring, by field_simp; linarith⟩
  · rintro ⟨t, h2, h3⟩
    linear_combination D e 2 * h3 - D e 3 * h2

variable [CompleteSpace P]

/-- The unit vector orthogonal to the kernel of `slope D e`, up to sign. -/
def unitNormal (D : P →L[ℝ] E₄) (e : P) : P :=
  ‖(InnerProductSpace.toDual ℝ P).symm (slope D e)‖⁻¹ •
    (InnerProductSpace.toDual ℝ P).symm (slope D e)

/-- It has norm one. -/
theorem norm_unitNormal {D : P →L[ℝ] E₄} {e : P} (h : slope D e ≠ 0) : ‖unitNormal D e‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (by simpa using h)

/-- Its inner products are proportional to the functional. -/
theorem inner_unitNormal (D : P →L[ℝ] E₄) (e c : P) :
    ⟪unitNormal D e, c⟫_ℝ =
      ‖(InnerProductSpace.toDual ℝ P).symm (slope D e)‖⁻¹ * slope D e c := by
  rw [unitNormal, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

/-- It is orthogonal to the kernel of the functional only. -/
theorem inner_unitNormal_eq_zero_iff {D : P →L[ℝ] E₄} {e : P} (h : slope D e ≠ 0) (c : P) :
    ⟪unitNormal D e, c⟫_ℝ = 0 ↔ slope D e c = 0 := by
  rw [inner_unitNormal, mul_eq_zero, or_iff_right]
  simpa using h

/-- A unit vector with the same orthogonal complement is this vector or its negative. -/
theorem eq_or_eq_neg_unitNormal {D : P →L[ℝ] E₄} {e m : P} (h : slope D e ≠ 0) (hm : ‖m‖ = 1)
    (hm' : ∀ c, ⟪m, c⟫_ℝ = 0 ↔ slope D e c = 0) : m = unitNormal D e ∨ m = -unitNormal D e := by
  set u := unitNormal D e
  have hu : ‖u‖ = 1 := norm_unitNormal h
  have h1 : ⟪u, u - ⟪m, u⟫_ℝ • m⟫_ℝ = 0 := by
    rw [inner_unitNormal_eq_zero_iff h, ← hm', inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hm]
    ring
  have h2 : u = ⟪m, u⟫_ℝ • m := by
    have h3 : ⟪u - ⟪m, u⟫_ℝ • m, u - ⟪m, u⟫_ℝ • m⟫_ℝ = 0 := by
      rw [inner_sub_left, h1, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hm]
      ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
  have h4 : |⟪m, u⟫_ℝ| = 1 := by
    have := congrArg norm h2
    rwa [hu, norm_smul, hm, mul_one, Real.norm_eq_abs, eq_comm] at this
  rcases (abs_eq zero_le_one).1 h4 with h5 | h5
  · left
    rw [h2, h5, one_smul]
  · right
    rw [h2, h5, neg_one_smul, neg_neg]

/-- The last two coordinates of the images of `e` and of the unit vector are independent. -/
theorem eq_zero_of_unitNormal {D : P →L[ℝ] E₄} {e : P} (h : slope D e ≠ 0) {s t : ℝ}
    (h2 : D (s • e + t • unitNormal D e) 2 = 0) (h3 : D (s • e + t • unitNormal D e) 3 = 0) :
    s = 0 ∧ t = 0 := by
  have h1 : slope D e (s • e + t • unitNormal D e) = 0 := by
    rw [slope_apply, h2, h3, mul_zero, mul_zero, sub_zero]
  have he : slope D e e = 0 := by rw [slope_apply]; ring
  have hu : slope D e (unitNormal D e) ≠ 0 := by
    rw [Ne, ← inner_unitNormal_eq_zero_iff h, inner_self_eq_zero, ← norm_eq_zero, norm_unitNormal h]
    exact one_ne_zero
  rw [map_add, map_smul, map_smul, he, smul_zero, zero_add, smul_eq_mul, mul_eq_zero] at h1
  have ht : t = 0 := h1.resolve_right hu
  refine ⟨?_, ht⟩
  by_contra hs
  rw [ht, zero_smul, add_zero, map_smul, PiLp.smul_apply, smul_eq_mul, mul_eq_zero] at h2 h3
  refine h (ContinuousLinearMap.ext fun c => ?_)
  rw [slope_apply, h2.resolve_left hs, h3.resolve_left hs]
  simp

omit [CompleteSpace P] in
/-- The functional is not zero if the last two coordinates of `D` are onto. -/
theorem slope_ne_zero {D : P →L[ℝ] E₄} {e : P}
    (hD : ∀ w : E₄, ∃ c, D c 2 = w 2 ∧ D c 3 = w 3) (he : ¬(D e 2 = 0 ∧ D e 3 = 0)) :
    slope D e ≠ 0 := by
  intro h
  obtain ⟨a, ha2, ha3⟩ := hD (EuclideanSpace.single 2 1)
  obtain ⟨b, hb2, hb3⟩ := hD (EuclideanSpace.single 3 1)
  refine he ⟨?_, ?_⟩
  · simpa [slope_apply, hb2, hb3] using DFunLike.congr_fun h b
  · simpa [slope_apply, ha2, ha3] using DFunLike.congr_fun h a

/-- The unit vector depends smoothly on the linear map. -/
theorem contDiffAt_unitNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → P →L[ℝ] E₄} {q : E} {e : P} (hD : ContDiffAt ℝ ∞ D q) (h : slope (D q) e ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => unitNormal (D q) e) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q => slope (D q) e) q := by
    have he : ∀ i : Fin (3 + 1), ContDiffAt ℝ ∞ (fun q => D q e i) q := fun i =>
      (EuclideanSpace.proj i : E₄ →L[ℝ] ℝ).contDiff.contDiffAt.comp q
        (hD.clm_apply contDiffAt_const)
    exact ((he 2).smul (contDiffAt_const.clm_comp hD)).sub
      ((he 3).smul (contDiffAt_const.clm_comp hD))
  have h2 : ContDiffAt ℝ ∞ (fun q => (InnerProductSpace.toDual ℝ P).symm (slope (D q) e)) q :=
    ((InnerProductSpace.toDual ℝ P).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp q h1
  have h3 : (InnerProductSpace.toDual ℝ P).symm (slope (D q) e) ≠ 0 := by simpa using h
  exact ((h2.norm ℝ h3).inv (norm_ne_zero_iff.2 h3)).smul h2

end AdditionalLemmas.NormalDiscs
