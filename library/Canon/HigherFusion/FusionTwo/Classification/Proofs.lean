/-
The classification of multifusion 2-categories by Delphic squares: proof.
-/
import Canon.HigherFusion.FusionTwo.Classification.Statements
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Identification
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.SuperspaceReplacement
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Proofs.Squares

/-!
# The classification of multifusion 2-categories by Delphic squares: proof

A multifusion 2-category whose centre is identified with a faithful dominant functor is a family of
multifusion 2-categories with centre `sVect` over the fibre functors. Those are the same as Morita
contexts between nondegenerate braided fusion categories, so the families are maps of superspaces.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat FurtherProofs.MultifusionClassification
open ShortProofs.HigherFusion.WittVertices

namespace HigherFusion

/-- **Classification of multifusion 2-categories by Delphic squares**, proved.

Route: the source shows the first part by Morita duality; here a transparent endomorphism of the
unit is a retract of the cofree central one on it (`exists_faithful_isDominant_lift_eval`), and the
map of spectra is onto as fibre functors extend along faithful dominant functors
(`essSurj_restrict`). For the second part the source factors 1-morphisms of the Morita 4-category,
which gives Witt squares, and takes from later work that the Witt spaces commute with limits over
finite groupoids. Departure: no Morita 4-category is used, and no Witt squares. The 3-groupoid is
the nerve of a category of strict models (`areEquivalent_identificationSpace`). Base change along
the fibre functors takes the place of de-equivariantization, and loses nothing by Deligne's theorem
(`exists_superFiberFunctor_not_isZero`): the objects are families of multifusion 2-categories with
centre `sVect` (`areEquivalent_family`). These have connected diagonal corners
(`Framed.IsSplit.detectedByUnit`), so no Morita equivalence to a connected one is needed; they are
contexts of Morita equivalences between `sVect`-nondegenerate braided fusion categories
(`exists_corner`), and the simplices of the Witt space are strings of contexts. That families of
contexts are maps to the Witt space (`areEquivalent_family_of`) follows as contexts with one common
object glue up to homotopy (`gluesUpToHomotopy`): they are algebroids in the endomorphisms of this
object (`RepresentationModel.contracts`). -/
theorem multifusionTwoCategory_classification_proved (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] :
    (∀ C : LinearGrayCat.{u, u} k (Fin 1), C.IsMultifusion →
      (∃ h : ∀ z : C.CentralEnd,
          mugerCenter (C.EndUnit 0) ((LinearGrayCat.CentralEnd.eval (D := C) 0).obj z),
        ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h).Faithful ∧
          IsDominant ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h)) ∧
      ∃ (E : Type (u + 1)) (_ : Category.{u} E) (_ : Preadditive E) (_ : Linear k E)
        (_ : MonoidalCategory E) (_ : SymmetricCategory E) (F : Type (u + 1))
        (_ : Category.{u} F) (_ : Preadditive F) (_ : Linear k F) (_ : MonoidalCategory F)
        (_ : SymmetricCategory F) (π : E ⥤ F) (_ : π.Braided) (_ : π.Additive)
        (_ : π.Linear k) (J : C.CentralFunctor E),
        IsMultifusion k E ∧ IsMultifusion k F ∧ π.Faithful ∧ IsDominant π ∧
          Nonempty (Identification.{u, u} (k := k) π ⟨C, J⟩)) ∧
    (∀ (E F : Type (u + 1)) [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
        [SymmetricCategory E] [IsMultifusion k E] [Category.{u} F] [Preadditive F] [Linear k F]
        [MonoidalCategory F] [SymmetricCategory F] [IsMultifusion k F] (π : E ⥤ F) [π.Braided]
        [π.Additive] [π.Linear k],
      (∃ C : CentralCat.{u, u} k (Fin 1) E, Nonempty (Identification π C)) →
        (SuperFiberFunctor.restrict (k := k) π).EssSurj ∧
          (SuperFiberFunctor.restrict (k := k) π).Faithful) ∧
    ∃ (B W : Superspace.{u + 1}) (_ : SSet.KanComplex B.X) (_ : SSet.KanComplex W.X)
      (v : nondegenerateSpace k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W),
      HigherCat.IsEquivariantWeakEquivalence v ∧ HigherCat.IsEquivariantWeakEquivalence w ∧
      IsWittClass v w Br ∧
      (∀ Br' : B ⟶ W, IsWittClass v w Br' → Superspace.Homotopic Br Br') ∧
      ∀ (E F : Type (u + 1)) [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
        [SymmetricCategory E] [IsMultifusion k E] [Category.{u} F] [Preadditive F] [Linear k F]
        [MonoidalCategory F] [SymmetricCategory F] [IsMultifusion k F] (π : E ⥤ F) [π.Braided]
        [π.Additive] [π.Linear k],
        π.Faithful → IsDominant π →
        ∃ f : (identificationSpace.{u, u} (k := k) π : SSet.{u + 1}) ⟶
            HigherCat.hoPullback (Superspace.mapSpacePost (spec k F) Br)
              (Superspace.mapSpacePre (specMap π) W),
          HigherCat.IsWeakEquivalence f := by
  refine ⟨fun C hC => ⟨exists_faithful_isDominant_lift_eval C hC, exists_identification C hC⟩,
    ?_, ?_⟩
  · intro E F _ _ _ _ _ _ _ _ _ _ _ _ π _ _ _ ⟨C, ⟨X⟩⟩
    exact restrict_of_identification π X
  · obtain ⟨B, W, hB, hW, v, w, Br, hv, hw, h⟩ := FurtherProofs.exists_kanReplacement_span
      (ofStrings k) (contextClass (positiveDelooping k) positiveDelooping_map_parity)
        (isWeakEquivalence_ofStrings_nondegenerateSpace k)
    have hBr : IsWittClass v w Br :=
      (isWittClass_iff positiveDelooping_map_parity (positiveUnit k)).2 ⟨hv, hw, h⟩
    refine ⟨B, W, hB, hW, v, w, Br, hv, hw, hBr, fun _ h' => homotopic_of_isWittClass hBr h', ?_⟩
    intro E F _ _ _ _ _ _ _ _ _ _ _ _ π _ _ _ hπ hπ'
    exact exists_isWeakEquivalence_identificationSpace π hv hw hBr hπ hπ'

end HigherFusion
