/-
Injective compact perturbations of isomorphisms of Banach spaces are isomorphisms.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Compact perturbations of isomorphisms

If `J` is an isomorphism of Banach spaces, `K` is compact and `J + K` is injective, then `J + K`
is an isomorphism.

## Main results

* `ContinuousLinearMap.bijective_add_of_isCompactOperator`: the statement.
-/

open Module End

noncomputable section

namespace ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Injective compact perturbations of isomorphisms are bijective.** -/
theorem bijective_add_of_isCompactOperator (J : X ≃L[ℝ] Y) {K : X →L[ℝ] Y}
    (hK : IsCompactOperator K) (hinj : Function.Injective ((J : X →L[ℝ] Y) + K)) :
    Function.Bijective ((J : X →L[ℝ] Y) + K) := by
  refine ⟨hinj, fun y => ?_⟩
  set S : X →L[ℝ] X := (J.symm : Y →L[ℝ] X).comp K with hS
  have hSc : IsCompactOperator S := hK.clm_comp (J.symm : Y →L[ℝ] X)
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hSc
      (neg_ne_zero.2 (one_ne_zero (α := ℝ))) with heig | hres
  · obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
    have hx' : S x = -x := by simpa using hx.apply_eq_smul
    refine absurd (hinj (show ((J : X →L[ℝ] Y) + K) x = ((J : X →L[ℝ] Y) + K) 0 from ?_)) hx.2
    have h := congrArg J hx'
    simp [hS] at h
    simp [h]
  · rw [spectrum.mem_resolventSet_iff, isUnit_iff_bijective] at hres
    obtain ⟨x, hx⟩ := hres.2 (-J.symm y)
    refine ⟨x, ?_⟩
    simp only [map_neg, map_one, FunLike.coe_sub, Pi.sub_apply, _root_.neg_apply,
      one_apply_eq_self, hS, comp_apply, ContinuousLinearEquiv.coe_coe] at hx
    have h := congrArg J hx
    simp only [map_sub, map_neg, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [_root_.add_apply, ContinuousLinearEquiv.coe_coe, ← neg_inj, ← h]
    abel

end ContinuousLinearMap
