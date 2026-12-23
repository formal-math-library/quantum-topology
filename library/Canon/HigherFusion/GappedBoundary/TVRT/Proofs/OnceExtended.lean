import Canon.HigherFusion.GappedBoundary.TVRT.OnceExtended
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.FullLoops
import Canon.Lemmas.CircleCore.Uniqueness.CircleValues
import Canon.Lemmas.RefinedNotions.OnceExtended.TruncationModel

/-!
# The value of a truncated theory at the bounding circle

A Turaev–Viro theory and its truncation have the same closed curves, the same surfaces between them
and the same bordisms between those. So they have the same braided category at the bounding circle.

## Main result

* `HigherFusion.FusEmbedding.IsCircleValue.truncation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open AdditionalLemmas.CircleCore RefinedNotions.OnceExtended
open FurtherTheory.FusionLoops.CobordismLow.Local (isSymmetricMonoidalComplete_of_levelwise)
open FurtherTheory.FusionLoops.HigherFusion.FusEmbedding (part_complete)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj} {B : Type*} [Category* B] [Preadditive B]
  [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]

/-- **The truncation of a Turaev–Viro theory has the value of the theory at the bounding circle**,
with its product and its braiding. -/
theorem IsCircleValue.truncation (h : E.IsCircleValue (E.theoryIn T) B) :
    IsTruncationValue T B := by
  obtain ⟨T', R, j, f, c, hT', hm, -⟩ := h
  have : Mono E.partι := by
    simpa [NatTrans.mono_iff_mono_app, mono_iff_injective] using fun m K => (E.isPart.2.1.1 m K).1
  obtain rfl := imageTheory_injective E.partι
    (hT'.trans (postcomp_postcomp T E.incl E.partι).symm)
  have hE := E.model_complete
  have hR := hm.isSymmetricMonoidalComplete
  obtain ⟨r, hr⟩ := exists_resolution_extension hm.fibrant (fun m K => (hE.2 m).2.1 K.unop)
    (E.incl ≫ j)
  have hu := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app E.model
  have hE' := isSymmetricMonoidalComplete_of_levelwise (symmMonoidalFun.resolutionUnit E.model) hE
    (fun _ _ => inferInstance) hu
  have hr' := fullyFaithful_of_comp (g := r.app (1 : ℕ)) (hE.2 _) (hE'.2 _) (hR.2 _) (hu _)
    fun x y => by
      rw [← NatTrans.comp_app, hr, NatTrans.comp_app, homSpaceMap_comp]
      exact (E.fullyFaithful x y).comp_of_isNFoldSegal
        ((isDwyerKanEquivalence_of_forall_isWeakEquivalence (j.app (1 : ℕ))
          (fun K => ((part_complete E).2 _).2.1 K.unop) (hm.kanComplex _)
          (hm.weakEquivalence _)).2 _ _) ((hR.2 _).1.homSpace _ _)
  obtain ⟨k, hk, hk'⟩ := exists_isWeakEquivalence_truncation_of (T := T) (f := f) hm.fibrant
    hm.point (isWeakEquivalence_loopGammaMap hE' hR hr') (Eq.trans (congrArg SSet.π₀.mk
      (hr ▸ (postcomp_postcomp T E.incl j).symm)) hm.component)
  exact ⟨R, f, k, c, hR.1, hm.fibrant, hm.point, hk, hk'⟩

end HigherFusion.FusEmbedding

end
