import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sequence
import Canon.Lemmas.FoundationalLemmas.Spectrification.LocalizationBelowExistence
import Canon.Lemmas.InfinityCat.CoherentNerveYoneda
import Canon.Lemmas.FurtherNotions.Proofs.CardinalIndCompletion

/-!
# The functor induced on Ind-categories

A functor between small ∞-categories induces a functor between their Ind-categories, unique up to
natural equivalence.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.10.

## Main results

* `SSet.exists_isIndExtension`: the induced functor exists.
* `SSet.IsIndExtension.areNaturallyEquivalent`: it is unique.
-/

universe u

open CategoryTheory InfinityCat InfinityFoundations SatakeTheory SatakeTheory.IndCompletion

namespace SSet

variable {A B : SSet.{u + 1}} {κ : Cardinal.{u}} {hκ : κ.IsRegular}

/-- Yoneda embeddings in one sense are so in the other. -/
theorem YonedaEmbedding.isYonedaEmbedding (Y : YonedaEmbedding.{u} A) : IsYonedaEmbedding Y.yo :=
  have := Y.quasicategory
  ⟨leftFibrations_twistedDiagonal A, Y.classifies⟩

/-- A Yoneda embedding takes its values in the Ind-category. -/
theorem YonedaEmbedding.exists_comp_ι_eq (Y : YonedaEmbedding.{u} A) (hκ : κ.IsRegular) :
    ∃ j : A ⟶ indCategory A κ hκ, j ≫ Subcomplex.ι _ = Y.yo := by
  have := Y.quasicategory
  obtain ⟨P, e, hP, -⟩ := exists_indCategory_eq_fullSubcomplex (C := A) hκ
  have h : Subcomplex.range Y.yo ≤ indCategory A κ hκ := e ▸
    range_le_fullSubcomplex Y.yo fun c => hP _ (Y.isYonedaEmbedding.isRepresentable c)
  exact ⟨Subcomplex.lift Y.yo h, Subcomplex.lift_ι _ _⟩

/-- A simplicial set is its own lift to its universe. -/
def uliftSelfIso (X : SSet.{u}) : X ≅ SSet.uliftFunctor.{0, u}.obj X :=
  NatIso.ofComponents (fun _ => Equiv.ulift.symm.toIso) fun _ => rfl

/-- Isomorphic objects of the homotopy category of functors are naturally equivalent functors. -/
theorem nonempty_hoObj_diagramVertex_iso_iff {K X : SSet.{u}} [X.Quasicategory] {f g : K ⟶ X} :
    Nonempty (hoObj (diagramVertex f) ≅ hoObj (diagramVertex g)) ↔ AreNaturallyEquivalent f g := by
  rw [areNaturallyEquivalent_iff_vertexIso,
    FoundationalLemmas.Spectrification.homVertexEquiv_eq_diagramVertex,
    FoundationalLemmas.Spectrification.homVertexEquiv_eq_diagramVertex]
  rfl

/-- Functors to an Ind-category that are naturally equivalent as functors to presheaves are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_ι_indCategory {K : SSet.{u + 1}}
    {f g : K ⟶ (indCategory B κ hκ : SSet)}
    (h : AreNaturallyEquivalent (f ≫ Subcomplex.ι _) (g ≫ Subcomplex.ι _)) :
    AreNaturallyEquivalent f g := by
  revert f g
  obtain ⟨P, e, -⟩ := exists_indCategory_eq_fullSubcomplex (C := B) hκ
  rw [e]
  intro f g h
  exact areNaturallyEquivalent_of_comp_ι h

/-- A functor that preserves small `κ`-filtered colimits does so after an isomorphism. -/
theorem isCardinalContinuous_isIso_comp {X Y Z : SSet.{u + 1}} (F : X ⟶ Y) [IsIso F] {G : Y ⟶ Z}
    (hG : IsCardinalContinuous κ G) : IsCardinalContinuous κ (F ≫ G) :=
  fun K hK _ _ hf hc => (mapsToColimit_of_isIso F hc).comp fun c => hG K hK _ c hf

variable [∀ n, Small.{u} (A.obj n)] {YA : YonedaEmbedding.{u} A} {YB : YonedaEmbedding.{u} B}
  {f : A ⟶ B}

/-- **A functor between small ∞-categories induces one between their Ind-categories.** -/
theorem exists_isIndExtension [∀ n, Small.{u} (B.obj n)] (YA : YonedaEmbedding.{u} A)
    (YB : YonedaEmbedding.{u} B) (hκ : κ.IsRegular) (f : A ⟶ B) :
    ∃ F, IsIndExtension YA YB κ hκ f F := by
  have := YA.quasicategory
  have := YB.quasicategory
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (presheaves.{u} B) := inferInstance
  obtain ⟨jA, hA⟩ := YA.exists_comp_ι_eq hκ
  obtain ⟨jB, hB⟩ := YB.exists_comp_ι_eq hκ
  obtain ⟨-, _, hcol, -⟩ := isCardinalIndCompletion_indCategory hκ YB.isYonedaEmbedding hB
  obtain ⟨F, hF, he⟩ := FurtherNotions.exists_isCardinalContinuous_extension.{u, 0} hκ (j := jA)
    (hA ▸ YA.isYonedaEmbedding) hcol ((uliftSelfIso A).inv ≫ f ≫ jB)
  refine ⟨(uliftSelfIso _).hom ≫ F, isCardinalContinuous_isIso_comp _ hF, jA, hA,
    nonempty_hoObj_diagramVertex_iso_iff.2 ?_⟩
  have h := (he.comp_left (uliftSelfIso A).hom).comp_right (Subcomplex.ι _)
  rw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Category.assoc, hB] at h
  rw [Category.assoc]
  exact h

/-- **The functor induced on Ind-categories is unique** up to natural equivalence. -/
theorem IsIndExtension.areNaturallyEquivalent [∀ n, Small.{u} (B.obj n)] {F G : _ ⟶ _}
    (hF : IsIndExtension YA YB κ hκ f F) (hG : IsIndExtension YA YB κ hκ f G) :
    AreNaturallyEquivalent F G := by
  have := YA.quasicategory
  have := YB.quasicategory
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (presheaves.{u} B) := inferInstance
  obtain ⟨jB, hB⟩ := YB.exists_comp_ι_eq hκ
  obtain ⟨-, _, hcol, -⟩ := isCardinalIndCompletion_indCategory hκ YB.isYonedaEmbedding hB
  obtain ⟨hF, j, hj, eF⟩ := hF
  obtain ⟨hG, j', hj', eG⟩ := hG
  obtain rfl : j = j' := (cancel_mono (Subcomplex.ι _)).1 (hj.trans hj'.symm)
  have h : AreNaturallyEquivalent (j ≫ F) (j ≫ G) := areNaturallyEquivalent_of_comp_ι_indCategory
    ((nonempty_hoObj_diagramVertex_iso_iff.1 eF).trans
      (nonempty_hoObj_diagramVertex_iso_iff.1 eG).symm)
  have h' := FurtherNotions.areNaturallyEquivalent_of_restriction.{u, 0} hκ (j := j)
    (hj ▸ YA.isYonedaEmbedding) hcol (isCardinalContinuous_isIso_comp (uliftSelfIso _).inv hF)
    (isCardinalContinuous_isIso_comp (uliftSelfIso _).inv hG) (h.comp_left (uliftSelfIso A).inv)
  have h'' := h'.comp_left (uliftSelfIso _).hom
  rwa [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at h''

end SSet
