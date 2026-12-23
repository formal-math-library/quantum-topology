import Canon.HigherFusion.Ribbon.Functors
import Canon.HigherFusion.Ribbon.Proofs.Completion.RibbonComparison
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Completing flagged ribbon categories

An extension to rotated pictures whose Segal space has an inner completion has a completion that
is a ribbon category, and ribbon functors out of the completion are those out of the extension.

## Main results

* `StatementNotions.RibbonCompletion.exists_ribbonCompletion`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherFusion

noncomputable section

namespace StatementNotions.RibbonCompletion

/-- **An extension to rotated pictures with an inner completion of its Segal space has a ribbon
category as its completion**, with the same ribbon functors out of it. -/
theorem exists_ribbonCompletion (C : RotatedPictureExtension)
    {T : NUpleSimplicialSpace.{0} 3} {c : C.Y ⟶ T}
    (hc : Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c)
    (hd : IsDwyerKanEquivalence c) (hT : IsKMonoidal 2 0 T) (hA : HasAdjoints T) :
    ∃ (D : RibbonCategory) (η : C.G ⟶ D.G), RotatedPictureExtension.IsRibbonCompletion η ∧
      ∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η E.G) := by
  obtain ⟨Z, η, hZ, hl, hu⟩ := exists_boxLocalisation C.G
  obtain ⟨d, hd', he⟩ := exists_comparison_of_localisation C hc hT hA hZ hl hu
  let D₀ : RotatedPictureExtension :=
    ⟨T, ⟨hT.1.1, hT.2 1 rfl, T, 𝟙 T, isDwyerKanEquivalence_id_hom T, hT, hA⟩, Z, hZ, d, hd'⟩
  have key : ∀ D₁ : RotatedPictureExtension, D₁.IsFixedPoint → ∀ η : C.G ⟶ D₁.G,
      (∃ c : C.Y ⟶ D₁.Y, IsDwyerKanEquivalence c ∧
        SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
            (BoxCell.toIndex.op ⋙ D₁.Y)).app (op ⦋0⦌) D₁.comparison) =
          SSet.π₀.mk ((coherentNat.postcomp (BoxCell.toPicture.op ⋙ C.G)
            (Functor.whiskerLeft BoxCell.toIndex.op c)).app (op ⦋0⦌) C.comparison)) →
      (∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η E.G)) →
      ∃ (D : RibbonCategory) (η : C.G ⟶ D.G), RotatedPictureExtension.IsRibbonCompletion η ∧
        ∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η E.G) := by
    rintro _ ⟨D, rfl⟩ η hη hE
    exact ⟨D, η, hη, hE⟩
  exact key D₀ (D₀.isFixedPoint_of_isKMonoidal hT hA) η ⟨c, hd, he⟩ fun E =>
    E.isFixedPoint.isWeakEquivalence_precomp η
      (E.isFixedPoint.isWeakEquivalence_precomp_toPicture _
        (isWeakEquivalence_precomp_of_isKMonoidal hu E.isKMonoidal E.hasAdjoints))

/-- A completion is free on the image of an object on which the extension is free. -/
theorem isWeakEquivalence_evalFunctors_map {C : RotatedPictureExtension} {D : RibbonCategory}
    {η : C.G ⟶ D.G} (hη : ∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η E.G))
    {a : C.objects _⦋0⦌}
    (ha : ∀ E : RibbonCategory,
      IsWeakEquivalence (C.evalFunctors E.toRotatedPictureExtension a))
    (E : RibbonCategory) :
    IsWeakEquivalence (D.toRotatedPictureExtension.evalFunctors E.toRotatedPictureExtension
      ((η.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) a)) := by
  have key : coherentNat.precomp η E.G ≫ C.evalFunctors E.toRotatedPictureExtension a =
      D.toRotatedPictureExtension.evalFunctors E.toRotatedPictureExtension
        ((η.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) a) :=
    coherentNat.precomp_evalAt η _ a
  exact key ▸ (hη E).comp (ha E)

end StatementNotions.RibbonCompletion

end
