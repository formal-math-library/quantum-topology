/-
Readings at a point and at an invertible circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedReading
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Readings at a point and at an invertible circle

An object of a marked space with the image of an object of a hub is read there so that in the
second hub the 1-morphisms keep their points.  A reading of the loops at an object extends along
an invertible 1-morphism to the 1-morphisms to its end, which it sends to the identity.

## Main results

* `FusionFieldTheory.Handles.exists_reading_of_eq`: **readings at equal images.**
* `FusionFieldTheory.Handles.HomReading.exists_circleFunctor`: **readings along invertible
  1-morphisms.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') {x : X.Obj}
  (G : MarkMap (isMarked_cells hX) (isMarked_cells hX'))
  [hG : (G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x)).IsEquivalence]
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked τ} (F : MarkMap h (isMarked_cells hX')) {a : MarkedBicat h}

include hG in
/-- **An object with the image of one of the hub is read there**, with the same points in the
second hub. -/
theorem exists_reading_of_eq (ha : G.pseudofunctor.obj (pt hX x) = F.pseudofunctor.obj a) :
    ∃ E : HomReading (fun _ : Unit ↦ a) (fun _ ↦ pt hX x),
      Nonempty (E.hom () () ⋙ G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x) ⋙
          pointFunctor _ _ ≅
        F.pseudofunctor.toPrelaxFunctor.mapFunctor a a ⋙ pointFunctor _ _) := by
  obtain ⟨e, ⟨c⟩⟩ := exists_equivalence_point ha
  let I : HomReading (fun _ : Unit ↦ pt hX x) (fun _ ↦ pt hX x) :=
    HomReading.ofPseudofunctor (Pseudofunctor.id _) fun _ ↦ pt hX x
  obtain ⟨E, hE⟩ := HomReading.exists_of_equivalences I G.pseudofunctor
    (fun _ _ ↦ inferInstanceAs (𝟭 (pt hX x ⟶ pt hX x)).IsEquivalence) (fun _ _ ↦ hG)
    F.pseudofunctor (fun _ ↦ a) fun _ ↦ e
  obtain ⟨t⟩ := hE () ()
  exact ⟨E, ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ (Functor.leftUnitor _).symm ≪≫ t) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c⟩⟩

omit hX hX' G hG F

/-- **A reading of loops read along an invertible 1-morphism**: it sends the 1-morphism to the
identity and the loops followed by it to their readings. -/
theorem HomReading.exists_circleFunctor {B R : Type*} [Bicategory B] [Bicategory R] {a b : B}
    {f : a ⟶ b} (hf : IsInvertible f) {M : R}
    (E : HomReading (fun _ : Unit ↦ a) (fun _ ↦ M)) :
    ∃ R' : (a ⟶ b) ⥤ (M ⟶ M),
      Nonempty (postcomp a f ⋙ R' ≅ E.hom () ()) ∧ Nonempty (𝟙 M ≅ R'.obj f) := by
  obtain ⟨g, ⟨i⟩, -⟩ := hf
  exact ⟨postcomp a g ⋙ E.hom () (),
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (associatorNatIsoLeft a f g ≪≫ (postcomposing a a a).mapIso i.symm ≪≫
        rightUnitorNatIso a a) _ ≪≫ Functor.leftUnitor _⟩,
    ⟨E.idIso () ≪≫ (E.hom () ()).mapIso i⟩⟩

end FusionFieldTheory.Handles
