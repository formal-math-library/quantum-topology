/-
Holomorphic curves with boundary on a Lagrangian threefold.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.FurtherNotions.MathlibLinks.Submersion
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ClosedTerm

/-!
# Curves with boundary on a Lagrangian threefold

## Main results

* `BareCurves.eq_zero_of_threefoldDeriv_eq`: for almost complex structures that are tamed by the
  symplectic form, Lagrangian threefolds are totally real.
* `BareCurves.isBorderedCurve_of_isHolomorphic`: immersed holomorphic bare maps are curves with
  boundary on a totally real threefold.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- A Lagrangian threefold is totally real for almost complex structures that are tamed by the
symplectic form. -/
theorem eq_zero_of_threefoldDeriv_eq (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hσ : σ.IsTamed J)
    {m : M} {v w : EuclideanSpace ℝ (Fin 3)}
    (h : threefoldDeriv (E := E) i m v = structureAt J (i m) (threefoldDeriv i m w)) : v = 0 := by
  have h1 : threefoldDeriv (E := E) i m w = 0 := by
    by_contra h0
    refine (hσ (i m) _ h0).ne' ?_
    exact (congrArg (fun a : E => σ.toFun (i m) ![threefoldDeriv (E := E) i m w, a]) h).symm.trans
      (hi.2.2 m w v)
  refine hi.1.injective_mfderiv m (h.trans ?_)
  rw [h1, map_zero]
  exact (map_zero _).symm

/-- **Immersed holomorphic curves** with boundary on a Lagrangian threefold. -/
theorem isBorderedCurve_of_isHolomorphic (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {u : BareMap (range i)}
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) :
    IsBorderedCurve J i u.toFun where
  isAlmostComplexStructure := hJ
  finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
  isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
  isTotallyReal _ _ _ h := eq_zero_of_threefoldDeriv_eq hi hσ h
  contMDiff := hu.1
  isHolomorphic := FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic hJ hu
  injective := hu'
  mapsTo := u.mapsTo_boundary

end BareCurves
