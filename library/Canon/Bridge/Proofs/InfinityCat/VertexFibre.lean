import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# The fibre of a map over a vertex as a base change

## Main results

* `SSet.isPullback_vertexFibre`: the fibre of a map of simplicial sets over a vertex is its base
  change to the point.
-/

universe u

open CategoryTheory Simplicial Limits Opposite

namespace SSet

/-- The fibre of a map over a vertex is its base change to the point. -/
theorem isPullback_vertexFibre {E B : SSet.{u}} (q : E ⟶ B) (σ : (Δ[0] : SSet.{u}) ⟶ B) :
    IsPullback (vertexFibre q σ).ι (toPt_o _) q σ := by
  have w : CommSq (vertexFibre q σ).ι (toPt_o _) q σ :=
    ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      obtain ⟨y, hy⟩ := z.2
      exact hy.symm.trans (congrArg (σ.app m) (eq_of_stdSimplex_zero _ _))⟩
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst ?_) (fun s ↦ Subcomplex.lift_ι _ _)
    (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s g hg _ ↦ (cancel_mono (vertexFibre q σ).ι).1 (hg.trans (Subcomplex.lift_ι _ _).symm))
  rintro m - ⟨y, rfl⟩
  exact ⟨s.snd.app m y,
    (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition m) y).symm⟩

end SSet
