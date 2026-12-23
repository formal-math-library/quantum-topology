/-
Turaev–Viro and Reshetikhin–Turaev theories through the Drinfeld centre: the proof.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.CocentreValue
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NotCentre
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Centre
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.FiniteImage
import Canon.HigherFusion.GappedBoundary.TVRT.Statements
import Canon.Lemmas.CircleCore.Uniqueness.ClosedBordisms
import Canon.Lemmas.CircleCore.Uniqueness.Truncation
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreIndecomposable
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.UnitFamilies

/-!
# The Turaev–Viro / Reshetikhin–Turaev correspondence

* `HigherFusion.turaevViro_reshetikhinTuraev_correspondence_proved`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat
open FurtherNotions FurtherProofs.CatC FurtherProofs.TVRT

noncomputable section

namespace HigherFusion

/-- **The correspondence of Turaev–Viro and Reshetikhin–Turaev theories.**

Route: Freed and Teleman state these facts in Section 1.3 without proof and refer to Douglas,
Schommer-Pries and Snyder for the values at the circles. The value at the bounding circle is the
category of double loops at the value at the point, here the Drinfeld centre
(`exists_loopComparisons_centre`, `isCircleValue_drinfeldCenter`); that the centre of an
indecomposable fusion category is non-degenerate, due to Müger for simple unit objects, is
`IsCentreOf.isNondegenerate_iff`. The source names no such condition; it is needed, as the unit
object of the centre of a direct sum is not simple. The value at the other circle is the composite
of coevaluation, braiding and evaluation at the point (`truncArrowClass_nonBoundingCircle`), and
this is the cocentre (`isNonBoundingCircleValue_cocentre`). The centre acts on it
(`exists_isCocentreModule_of_isCentreOf`), and already a pivotal structure makes the two equivalent
(`exists_linear_equivalence_acting_of_pivotal`). The endomorphisms of the unit embed in a model of
`Cat_ℂ` (`exists_fullyFaithful_truncationTarget`), linearly once its labels are changed by an
automorphism of the field of complex numbers (`exists_isLinearAlong_relabel`), as the finite
semisimple categories (`Supplements.nonempty_fullyFaithfulLoopMap`), and the truncation has the
centre as its value there, with the disc as the unit object, by `isPointedCircleValue_truncationIn`.
The product and the braiding are those of the planar surfaces, so they depend on the truncation
alone (`FusEmbedding.IsCircleValue.of_haveSameTruncation`).

For the last clause the source gives no theory. Here one is constructed as a truncation
(`exists_isPointedCircleValue_not_centre`). The target of the theory before truncation consists of
the arrows from the unit to the powers of a Fibonacci category in the 4-category of braided fusion
categories, where that category is invertible, by Brochier, Jordan, Safronov and Snyder
(`exists_fibonacci_obj`); their endomorphisms of the unit are linear categories
(`hasVectorLoops_relativeLoops`). Braided fusion categories have duals, by Brochier, Jordan and
Snyder (`hasDuals_of_isBrFus`), and so has this target
(`isFullyDualizableCategory_relativeLoops`). So the cobordism hypothesis
(`cobordism_hypothesis_framed_proved`) gives a theory whose value at the point is the regular
algebra of the Fibonacci category, and its double loops are that category again
(`exists_loopComparisons_regular`). The value at the bounding circle is unique as a category with an
object (`exists_equivalence_of_isPointedCircleValue`), so it has two simple objects, one of them the
object of the disc, and no Drinfeld centre with a simple unit object has exactly two
(`isEmpty_iso_unit_of_two_simples`). -/
theorem turaevViro_reshetikhinTuraev_correspondence_proved :
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        ∀ T : TVRT.TuraevViroTheory E,
          E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)) →
          ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
            (_ : MonoidalCategory B) (_ : BraidedCategory B),
            (E.IsCircleValue (E.theoryIn T) B ∧ IsCentreOf B Φ ∧
              (TensorCat.IsNondegenerate ℂ B ↔ IsIndecomposableMultifusion ℂ Φ.carrier)) ∧
            (Nonempty (FullyFaithfulLoopMap T) ∧ (∀ J : FullyFaithfulLoopMap T,
              J.catC.IsPointedCircleValue (truncationIn T J) B (𝟙_ B)) ∧
              ∀ T' : TVRT.TuraevViroTheory E, HaveSameTruncation T T' →
                E.IsCircleValue (E.theoryIn T') B) ∧
            ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A),
              E.IsNonBoundingCircleValue (E.theoryIn T) A ∧ (∃ m, IsCocentreModule B A Φ m) ∧
                ∀ [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier]
                  [IsSpherical Φ.carrier],
                  ∃ (S : A ⥤ B) (_ : S.Additive), S.Linear ℂ ∧ S.IsEquivalence) ∧
    ∃ (Z : FurtherNotions.ReshetikhinTuraevTheory) (B : Type 1) (_ : Category.{0} B)
      (_ : Preadditive B) (_ : Linear ℂ B) (_ : MonoidalCategory B) (_ : BraidedCategory B),
      (TensorCat.IsNondegenerate ℂ B ∧ Z.catC.IsPointedCircleValue Z.functor B (𝟙_ B)) ∧
        ∀ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ →
          ¬ Z.catC.IsPointedCircleValue Z.functor (DrinfeldCenter Φ.carrier) (𝟙_ _) := by
  have : AdditionalLemmas.CircleCore.HasClosedSurfaces := by
    constructor
    · exact AdditionalLemmas.CircleCore.isClosedBord_circle
    · exact fun Z => AdditionalLemmas.CircleCore.isClosedBord_surface Z
  refine ⟨fun C _ _ E Φ hΦ T hT => ?_, ?_⟩
  · have hc : IsCentreOf (DrinfeldCenter Φ.carrier) Φ := IsBraidedEquivalent.refl ℂ _
    have hB := isCircleValue_drinfeldCenter E hΦ _ hT
    exact ⟨_, _, _, _, _, _, ⟨hB, hc, hc.isNondegenerate_iff hΦ⟩,
      ⟨Supplements.nonempty_fullyFaithfulLoopMap T, isPointedCircleValue_truncationIn E hΦ T hT,
        fun _ h => hB.of_haveSameTruncation h⟩,
      exists_nonBoundingCircleValue E hΦ T hT hc⟩
  · obtain ⟨Z, ⟨B, _, _, _, _, _, hB⟩, hZ⟩ := exists_isPointedCircleValue_not_centre
    exact ⟨Z, B, _, _, _, _, _, hB, fun Φ hΦ hv => hZ _ hv Φ hΦ (IsBraidedEquivalent.refl ℂ _)⟩

end HigherFusion

end
