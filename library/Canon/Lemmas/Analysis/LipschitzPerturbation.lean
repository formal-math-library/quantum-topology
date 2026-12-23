/-
Perturbations of the identity of a Banach space by a map with Lipschitz constant less than one.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lipschitz-small perturbations of the identity

If `g : E → E` has Lipschitz constant `c < 1` on a Banach space `E`, then `x ↦ x + g x` is a
homeomorphism of `E`. If moreover `g` is of class `C^n` with `n ≠ 0`, the inverse is of class
`C^n` as well, and in finite dimension the derivative has positive determinant at every point.

## Main results

* `LipschitzPerturbation.homeomorph`: the homeomorphism `x ↦ x + g x`.
* `LipschitzPerturbation.contDiff_homeomorph_symm`: its inverse is as smooth as `g`.
* `LipschitzPerturbation.det_fderiv_homeomorph_pos`: the Jacobian determinant is positive.
-/

open scoped NNReal ContDiff Topology
open Set Function

noncomputable section

namespace LipschitzPerturbation

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The identity plus a map with Lipschitz constant `c` approximates the identity linear map
on the whole space with constant `c`. -/
theorem approximatesLinearOn {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) :
    ApproximatesLinearOn (fun x => x + g x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ c := by
  intro x _ y _
  have h := hL.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  have e : x + g x - (y + g y)
      - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) = g x - g y := by
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
    abel
  rw [e]
  exact h

/-- The derivative of a map with Lipschitz constant `c < 1` has norm less than one. -/
theorem norm_fderiv_lt_one {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1) (x : E) :
    ‖fderiv ℝ g x‖ < 1 :=
  lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ hL) (by exact_mod_cast hc)

variable [CompleteSpace E]

/-- The identity plus a map with Lipschitz constant `c < 1`, as a homeomorphism of a Banach
space. -/
def homeomorph (g : E → E) {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1) : E ≃ₜ E :=
  (approximatesLinearOn hL).toHomeomorph (fun x => x + g x) (by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have h1 : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊ = 1 := by
        have h2 : ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)
            = ContinuousLinearMap.id ℝ E := rfl
        rw [h2]
        exact ContinuousLinearMap.nnnorm_id
      rw [h1, inv_one]
      exact hc)

@[simp]
theorem homeomorph_apply (g : E → E) {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1) (x : E) :
    homeomorph g hL hc x = x + g x :=
  rfl

/-- The continuous linear map `1 + A` is invertible when `‖A‖ < 1`. -/
def oneAddEquiv (A : E →L[ℝ] E) (hA : ‖A‖ < 1) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (-A) (by rwa [norm_neg]))

/-- The underlying map of `oneAddEquiv A hA` is `1 + A`. -/
theorem coe_oneAddEquiv (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    (oneAddEquiv A hA : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + A := by
  ext x
  simp [oneAddEquiv, ContinuousLinearEquiv.ofUnit, Units.oneSub]

/-- The derivative of `x ↦ x + g x` at `x` is the invertible map `1 + Dg(x)`. -/
theorem hasFDerivAt_homeomorph {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1)
    (hg : Differentiable ℝ g) (x : E) :
    HasFDerivAt (homeomorph g hL hc)
      ((oneAddEquiv (fderiv ℝ g x) (norm_fderiv_lt_one hL hc x) : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
  rw [coe_oneAddEquiv]
  exact (hasFDerivAt_id x).add (hg x).hasFDerivAt

/-- The derivative of `x ↦ x + g x` at `x` is `1 + Dg(x)`. -/
theorem fderiv_homeomorph {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1)
    (hg : Differentiable ℝ g) (x : E) :
    fderiv ℝ (homeomorph g hL hc) x = ContinuousLinearMap.id ℝ E + fderiv ℝ g x := by
  rw [(hasFDerivAt_homeomorph hL hc hg x).fderiv, coe_oneAddEquiv]

/-- The map `x ↦ x + g x` is as smooth as `g`. -/
theorem contDiff_homeomorph {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1)
    {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) : ContDiff ℝ n (homeomorph g hL hc) :=
  contDiff_id.add hg

/-- The inverse of `x ↦ x + g x` is as smooth as `g`, by the inverse function theorem. -/
theorem contDiff_homeomorph_symm {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (homeomorph g hL hc).symm :=
  (homeomorph g hL hc).contDiff_symm (hasFDerivAt_homeomorph hL hc (hg.differentiable hn))
    (contDiff_homeomorph hL hc hg)

end Banach

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of `1 + A` is positive when `‖A‖ < 1`: it does not vanish along the segment
`1 + t A`, `0 ≤ t ≤ 1`, which starts at the identity. -/
theorem det_one_add_pos (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + A).det := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (ContinuousLinearMap.id ℝ E + t • A).det ≠ 0 := by
    intro t ht
    have htA : ‖t • A‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖A‖ ≤ 1 * ‖A‖ := by gcongr; exact ht.2
        _ < 1 := by rwa [one_mul]
    rw [← coe_oneAddEquiv (t • A) htA]
    exact (oneAddEquiv (t • A) htA).toLinearEquiv.isUnit_det'.ne_zero
  have hcont : Continuous fun t : ℝ => (ContinuousLinearMap.id ℝ E + t • A).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  by_contra hneg
  have h1 : (ContinuousLinearMap.id ℝ E + (1 : ℝ) • A).det ≤ 0 := by
    rw [one_smul]; exact not_lt.mp hneg
  have h0 : (0 : ℝ) ≤ (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det := by
    rw [zero_smul, add_zero]
    have h2 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [h2]
    exact zero_le_one
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn ⟨h1, h0⟩
  exact hne t ht h

/-- In finite dimension the Jacobian determinant of `x ↦ x + g x` is positive everywhere. -/
theorem det_fderiv_homeomorph_pos {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) (hc : c < 1)
    (hg : Differentiable ℝ g) (x : E) :
    0 < (fderiv ℝ (@homeomorph E _ _ (FiniteDimensional.complete ℝ E) g c hL hc) x).det := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [fderiv_homeomorph hL hc hg]
  exact det_one_add_pos _ (norm_fderiv_lt_one hL hc x)

end FiniteDimensional

end LipschitzPerturbation
