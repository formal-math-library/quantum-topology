/-
The first cohomology of the torus as a polarised manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorusModel
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# The first cohomology of the torus is not zero

The pull-back by a projection of a one-form on the circle with non-zero integral is closed and not
exact.

* `BVBFV.TorusModel.nontrivial_cohomologyA_one`.
-/

open Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.TorusModel

open Manifold

attribute [local instance] TorusOverHalfSpace.isManifold TorusOverHalfSpace.compactSpace
  TorusOverHalfSpace.t2Space emptyCurveChartedSpace isManifold_emptyCurve

/-- The first cohomology of the torus is not zero. -/
theorem nontrivial_cohomologyA_one : Nontrivial (torus.cohomologyA 1) := by
  obtain ⟨τ, -, hτ, -, -, -, -, hne⟩ := LocalCohomology.exists_integral_ne_zero
    Surface.circleOrientation (k := 1) (by simp) isOpen_univ (mem_univ (1 : Circle)) (by
      rw [(isOpen_extChartAt_target _).interior_eq]
      exact mem_extChartAt_target _)
  set Φ := TorusOverHalfSpace.ofProd
  set p : TorusOverHalfSpace → Circle := Prod.fst ∘ Φ.symm
  set s : Circle → TorusOverHalfSpace := fun z => Φ (z, 1)
  have hp : ContMDiff (𝓡∂ 2) (𝓡 1) ∞ p := contMDiff_fst.comp Φ.symm.contMDiff
  have hs : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ s := Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hd : extDeriv (𝓡∂ 2) (pullback (𝓡∂ 2) (𝓡 1) p τ) = 0 := by
    rw [extDeriv_pullback hτ hp, eq_zero_of_finrank_lt (by simp) (extDeriv (𝓡 1) τ)]
    rfl
  have hne' : ∀ f : (x : TorusOverHalfSpace) → TangentSpace (𝓡∂ 2) x [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ 2) f →
        extDeriv (𝓡∂ 2) f ≠ pullback (𝓡∂ 2) (𝓡 1) p τ := fun f hf h => hne <| by
    have hτs : τ = extDeriv (𝓡 1) (pullback (𝓡 1) (𝓡∂ 2) s f) := by
      rw [extDeriv_pullback hf hs, h, ← pullback_comp (hp.mdifferentiable (by simp))
        (hs.mdifferentiable (by simp))]
      exact (pullback_id τ).symm.trans (congrArg (fun g => pullback (𝓡 1) (𝓡 1) g τ)
        (funext fun z => congrArg Prod.fst (Φ.symm_apply_apply (z, 1)).symm))
    rw [hτs]
    exact integral_extDeriv_eq_zero _ (by simp) (hf.pullback hs)
  refine nontrivial_of_ne (torus.classA 1 ⟨⟨pullback (𝓡∂ 2) (𝓡 1) p τ, hτ.pullback hp,
    fun y => y.elim⟩, LinearMap.mem_ker.2 hd⟩) 0 fun h => ?_
  obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  exact hne' f.1 f.2.1 hf

end BVBFV.TorusModel
