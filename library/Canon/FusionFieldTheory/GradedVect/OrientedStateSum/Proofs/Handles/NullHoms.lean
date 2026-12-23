/-
Morphisms which factor through a zero object.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubMarks
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabPairs
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer

/-!
# Null morphisms

The cells of a marked space over a hub carry no zero morphisms of their own.  A morphism is null
when it factors through a zero object: this is preserved and reflected by equivalences, so by the
readings of the space in bimodule functors, where it says that the morphism is zero.  Hence
whiskering by a 1-morphism before a null cell gives a null cell.

## Main definitions and results

* `FusionFieldTheory.Handles.IsNullHom`: **null morphisms.**
* `FusionFieldTheory.Handles.IsNullHom.map_iff`: they follow equivalences.
* `FusionFieldTheory.Handles.isNullHom_iff_eq_zero`: where there are zero morphisms, the zero.
* `FusionFieldTheory.Handles.isNullHom_whiskerLeft`: **whiskering in a space over a hub.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt twoPt isMarked_cells)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

section Category

variable {C : Type*} [Category C]

/-- An equivalence takes zero objects to zero objects. -/
theorem isZero_map {D : Type*} [Category D] (F : C ⥤ D)
    [F.IsEquivalence] {Z : C} (hZ : IsZero Z) : IsZero (F.obj Z) :=
  IsZero.of_full_of_faithful_of_isZero F.inv _ (hZ.of_iso (F.asEquivalence.unitIso.app Z).symm)

/-- A morphism is null when it factors through a zero object. -/
def IsNullHom {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ Z : C, IsZero Z ∧ ∃ (u : X ⟶ Z) (v : Z ⟶ Y), u ≫ v = f

namespace IsNullHom

variable {X Y W : C} {f : X ⟶ Y}

/-- A null morphism followed by any morphism is null. -/
theorem comp (h : IsNullHom f) (g : Y ⟶ W) : IsNullHom (f ≫ g) := by
  obtain ⟨Z, hZ, u, v, rfl⟩ := h
  exact ⟨Z, hZ, u, v ≫ g, (Category.assoc _ _ _).symm⟩

/-- A null morphism after any morphism is null. -/
theorem comp_left (h : IsNullHom f) (g : W ⟶ X) : IsNullHom (g ≫ f) := by
  obtain ⟨Z, hZ, u, v, rfl⟩ := h
  exact ⟨Z, hZ, g ≫ u, v, Category.assoc _ _ _⟩

/-- Composites with isomorphisms are null only for null morphisms. -/
theorem iff_of_iso {X' Y' : C} (i : X' ≅ X) (j : Y ≅ Y') :
    IsNullHom (i.hom ≫ f ≫ j.hom) ↔ IsNullHom f := by
  refine ⟨fun h => ?_, fun h => (h.comp _).comp_left _⟩
  simpa using (h.comp j.inv).comp_left i.inv

/-- Morphisms isomorphic as arrows are null together. -/
theorem iff_of_arrowIso {X' Y' : C} {g : X' ⟶ Y'} (i : Arrow.mk f ≅ Arrow.mk g) :
    IsNullHom f ↔ IsNullHom g := by
  have hg : g = (Arrow.leftFunc.mapIso i).inv ≫ f ≫ (Arrow.rightFunc.mapIso i).hom := by
    change g = i.inv.left ≫ f ≫ i.hom.right
    have h := i.hom.w
    simp only [Arrow.mk_hom] at h
    rw [← h, ← Category.assoc, ← Arrow.comp_left, i.inv_hom_id]
    exact (Category.id_comp g).symm
  rw [hg]
  exact (iff_of_iso (Arrow.leftFunc.mapIso i).symm (Arrow.rightFunc.mapIso i)).symm

/-- **An equivalence preserves and reflects null morphisms.** -/
theorem map_iff {D : Type*} [Category D] (F : C ⥤ D) [F.IsEquivalence] :
    IsNullHom (F.map f) ↔ IsNullHom f := by
  constructor
  · rintro ⟨Z, hZ, u, v, h⟩
    let Z' := F.objPreimage Z
    let i : F.obj Z' ≅ Z := F.objObjPreimageIso Z
    refine ⟨Z', IsZero.of_full_of_faithful_of_isZero F _ (hZ.of_iso i), F.preimage (u ≫ i.inv),
      F.preimage (i.hom ≫ v), F.map_injective ?_⟩
    simp [h]
  · rintro ⟨Z, hZ, u, v, rfl⟩
    exact ⟨F.obj Z, isZero_map F hZ, F.map u, F.map v, (F.map_comp u v).symm⟩

/-- The identity is null only at a zero object. -/
theorem isZero_of_id (h : IsNullHom (𝟙 X)) : IsZero X := by
  obtain ⟨Z, hZ, u, v, huv⟩ := h
  refine hZ.of_iso ⟨u, v, huv, hZ.eq_of_src _ _⟩

/-- An isomorphism is null only at a zero object. -/
theorem isZero_of_isIso (h : IsNullHom f) [IsIso f] : IsZero X :=
  isZero_of_id (by simpa using h.comp (inv f))

/-- A null morphism is zero. -/
theorem eq_zero [HasZeroMorphisms C] (h : IsNullHom f) : f = 0 := by
  obtain ⟨Z, hZ, u, v, rfl⟩ := h
  rw [hZ.eq_of_tgt u 0, zero_comp]

end IsNullHom

/-- Where there are a zero object and zero morphisms the null morphisms are the zero. -/
theorem isNullHom_iff_eq_zero [HasZeroMorphisms C] [HasZeroObject C] {X Y : C} {f : X ⟶ Y} :
    IsNullHom f ↔ f = 0 := by
  refine ⟨IsNullHom.eq_zero, ?_⟩
  rintro rfl
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  exact ⟨Z, hZ, 0, 0, by simp⟩

end Category

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ H)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  (ψ : Y ⟶ H.cells 1) (hψ : IsCartesianOnEdges ψ)

include hH hΦ hψ in
/-- **Whiskering before a null cell gives a null cell** in a marked space over a hub by a map
cartesian on edges. -/
theorem isNullHom_whiskerLeft {a b o : MarkedBicat (isMarked_pinned hr hc)} (p : a ⟶ b)
    {g g' : b ⟶ o} {θ : g ⟶ g'} (h : IsNullHom θ) : IsNullHom (p ◁ θ) := by
  obtain ⟨Z, hZ, u, v, rfl⟩ := h
  refine ⟨p ≫ Z, ?_, p ◁ u, p ◁ v, (whiskerLeft_comp p u v).symm⟩
  let m : Fin 3 → MarkedBicat (isMarked_pinned hr hc) := ![a, b, o]
  choose M hM using fun i =>
    exists_twoPt_equivalence P hH Φ hΦ ((markMapToHub hH hr hc ψ).pseudofunctor.obj (m i))
  obtain ⟨E, hE⟩ := exists_bimoduleReading P hH Φ hΦ ψ m M fun i => (hM i).some
  have hEq : ∀ i j, (E.hom i j).IsEquivalence := fun i j => by
    obtain ⟨t⟩ := hE i j
    have h₁ := isEquivalence_hubMap P hH Φ hΦ (twoPt P (M i)) (twoPt P (M j))
    have h₂ : ((markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor
        (m i) (m j)).IsEquivalence :=
      isEquivalence_homFunctor_of_isCartesianOnEdges hr hc
        (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b) hψ _ _
    have h₃ := HomReading.isEquivalence_conjFunctor (hM i).some (hM j).some
    have := Functor.isEquivalence_of_iso t.symm
    exact Functor.isEquivalence_of_comp_right (E.hom i j) ((twoReading P M).hom i j ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
  have := hEq 0 2
  refine IsZero.of_full_of_faithful_of_isZero (E.hom 0 2) _ ?_
  refine IsZero.of_iso ?_ (E.compIso (i := 0) (j := 1) (l := 2) p Z).symm
  have := hEq 1 2
  exact (precomp (M 2) ((E.hom 0 1).obj p)).map_isZero (isZero_map (E.hom 1 2) hZ)

end FusionFieldTheory.Handles
