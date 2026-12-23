/-
Invertible bimodules over scalars, and invertible sectors to the line, leave no central projection.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# Central projections and invertible sectors

A von Neumann algebra whose standard form factors through a bimodule over the scalars has no central
projections but `0` and `1`. So an invertible sector from a defect to the identity defect of the
trivial net makes the algebra of the defect a factor.

## Main results

* `VonNeumannAlgebra.IsScalar.eq_zero_or_one`: the statement for bimodules.
* `ConformalNet.Sector.IsInvertible.eq_zero_or_one`: the statement for sectors.
-/

universe u

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open scoped InnerProductSpace

/-- A standard form that factors through scalars leaves no central projection but `0` and `1`. -/
theorem IsScalar.eq_zero_or_one [Nontrivial K] {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (hN : IsScalar N) {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}
    (R : RelativeTensorProduct S X Y) (T : StandardForm M) (e : T.space ≃ₗᵢ[ℂ] R.toBimodule.space)
    (hl : ∀ x w, e (T.rep x w) = R.toBimodule.left x (e w))
    (hr : ∀ y w, e ((T.right y).unop w) = (R.toBimodule.right y).unop (e w))
    {p : M.toStarSubalgebra} (hp : IsStarProjection p) (hc : ∀ x, p * x = x * p) :
    p = 0 ∨ p = 1 := by
  have hright : (T.right (1 - p)).unop = T.rep (1 - p) :=
    T.right_of_mem_center (1 - p) (mem_commutant_iff.2 fun g hg => congrArg Subtype.val
      (show (⟨g, hg⟩ : M.toStarSubalgebra) * (1 - p) = (1 - p) * ⟨g, hg⟩ by
        rw [mul_sub, sub_mul, hc, mul_one, one_mul]))
  have hzero : ∀ t, R.toBimodule.left p ((R.toBimodule.right (1 - p)).unop t) = 0 := fun t => by
    obtain ⟨w, rfl⟩ := e.surjective t
    rw [← hr, ← hl, hright, ← T.rep_mul_apply, hp.isIdempotentElem.mul_one_sub_self, map_zero,
      zero_apply, map_zero]
  obtain ⟨v, hv⟩ : ∃ v : S.space, ‖v‖ = 1 := IsScalar.exists_norm_eq_one S
  have key : ∀ (u : X.space) (η : Y.space), X.left p u = 0 ∨ (Y.right (1 - p)).unop η = 0 := by
    intro u η
    have h1 := hzero (R.tmul (hN.vector S X v u) η)
    rw [R.tmul_right, R.left_tmul p (hN.vector S X v u) (hN.vector S X v (X.left p u)) _
      (ContinuousLinearMap.ext fun w => (map_smul (X.left p) _ _).symm)] at h1
    have h2 := (hN.inner_tmul R hv _ _ _ _).symm.trans (inner_self_eq_zero.2 h1)
    simpa [hv] using h2
  by_cases hX : ∀ u, X.left p u = 0
  · left
    have h0 : R.toBimodule.left p = 0 := R.ext_tmul fun ξ η => by
      rw [R.left_tmul p ξ 0 η (ContinuousLinearMap.ext fun w => (hX (ξ.1 w)).symm), zero_apply]
      exact map_zero (R.tmulₗ.flip η)
    refine T.rep_injective (ContinuousLinearMap.ext fun w => e.injective ?_)
    rw [hl, h0, zero_apply, map_zero, zero_apply, map_zero]
  · right
    push Not at hX
    obtain ⟨u, hu⟩ := hX
    have h0 : (R.toBimodule.right (1 - p)).unop = 0 := R.ext_tmul fun ξ η => by
      rw [R.tmul_right, (key u η).resolve_left hu, zero_apply]
      exact map_zero (R.tmulₗ ξ)
    refine (sub_eq_zero.1 (T.rep_injective (ContinuousLinearMap.ext fun w => e.injective ?_))).symm
    rw [← hright, hr, h0, zero_apply, map_zero, zero_apply, map_zero]

end VonNeumannAlgebra

namespace ConformalNet

open VonNeumannAlgebra TensorUnit

attribute [local instance] nontrivial_scalarAlgebra

/-- An invertible sector to the identity defect of the trivial net leaves no central projection but
`0` and `1`. -/
theorem Sector.IsInvertible.eq_zero_or_one {F : BicolouredNet Net.trivial Net.trivial}
    {H : Sector F (BicolouredNet.identity Net.trivial)} (h : H.IsInvertible)
    {p : (F.alg BiInterval.standard).Elements} (hp : IsStarProjection p)
    (hc : ∀ x, p * x = x * p) : p = 0 ∨ p = 1 := by
  obtain ⟨K, V, W, ⟨⟨S, R, U, hUl, hUr⟩, T, U', hU'l, hU'r⟩, -⟩ := h
  have : Nontrivial ((BicolouredNet.identity Net.trivial).alg BiInterval.standard).space :=
    nontrivial_scalarAlgebra
  refine IsScalar.eq_zero_or_one (M := (F.alg BiInterval.standard).alg)
    (N := ((BicolouredNet.identity Net.trivial).alg BiInterval.standard).alg) isScalar_scalarAlgebra
    R T (U'.trans U.symm) (fun x w => U.injective ?_) (fun y w => U.injective ?_) hp hc
  · exact (U.apply_symm_apply _).trans ((hU'l x w).trans
      ((congrArg _ (U.apply_symm_apply _).symm).trans (hUl x _).symm))
  · exact (U.apply_symm_apply _).trans ((hU'r y w).trans
      ((congrArg _ (U.apply_symm_apply _).symm).trans (hUr y _).symm))

end ConformalNet

end
