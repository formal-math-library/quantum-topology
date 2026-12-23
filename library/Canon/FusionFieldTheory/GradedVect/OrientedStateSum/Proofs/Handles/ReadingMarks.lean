/-
A reading at marks identified in two ways.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BimoduleReading

/-!
# A reading at other identifications of the marks

Marks identified with those of a reading by two families of equivalences are read in two ways,
which differ by conjugation along one autoequivalence of each object: so facts on the morphisms
between the readings of 1-morphisms do not depend on the identifications.

* `FusionFieldTheory.Handles.HomReading.exists_conj_reading`: **the two readings are conjugate.**
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.HomReading

variable {S T : Type*} [Bicategory S] [Bicategory T] {ι : Type*} {a x : ι → S} {c : ι → T}

/-- **Two identifications of the marks give conjugate readings.** -/
theorem exists_conj_reading (E : HomReading a c) (d ω : ∀ i, Equivalence (a i) (x i)) :
    ∃ v : ∀ i, Equivalence (c i) (c i), ∀ i j,
      Nonempty (conjFunctor (ω i) (ω j) ⋙ E.hom i j ≅
        (conjFunctor (d i) (d j) ⋙ E.hom i j) ⋙ conjFunctor (v i) (v j)) := by
  let δ : ∀ i, Equivalence (a i) (a i) := fun i => Equivalence.mkOfAdjointifyCounit
    (f := (ω i).hom ≫ (d i).inv) (g := (d i).hom ≫ (ω i).inv)
    ((ω i).unit ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (d i).counit.symm _ ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (ω i).counit _ ≪≫ λ_ _) ≪≫ (d i).unit.symm)
  have nat : ∀ {p q r s y z : S} (l : p ⟶ q) (l' : q ⟶ r) {f f' : r ⟶ s} (η : f ⟶ f')
      (g : s ⟶ y) (g' : y ⟶ z),
      l ◁ (l' ◁ η ▷ g) ▷ g' ≫ l ◁ ((α_ l' (f' ≫ g) g').hom ≫ l' ◁ (α_ f' g g').hom) ≫
          (α_ l l' (f' ≫ g ≫ g')).inv =
        (l ◁ ((α_ l' (f ≫ g) g').hom ≫ l' ◁ (α_ f g g').hom) ≫ (α_ l l' (f ≫ g ≫ g')).inv) ≫
          (l ≫ l') ◁ η ▷ (g ≫ g') := by
    intros; bicategory
  let v : ∀ i, Equivalence (c i) (c i) := fun i => Equivalence.mkOfAdjointifyCounit
    (f := (E.hom i i).obj (δ i).hom) (g := (E.hom i i).obj (δ i).inv)
    (E.idIso i ≪≫ (E.hom i i).mapIso (δ i).unit ≪≫ (E.compIso _ _).symm)
    (E.compIso _ _ ≪≫ (E.hom i i).mapIso (δ i).counit ≪≫ (E.idIso i).symm)
  refine ⟨v, fun i j => ?_⟩
  -- composing the first identification with the difference gives the second
  let t₁ : conjFunctor (d i) (d j) ⋙ conjFunctor (δ i) (δ j) ≅
      postcomp (x i) ((d j).inv ≫ (δ j).inv) ⋙ precomp (a j) ((δ i).hom ≫ (d i).hom) :=
    NatIso.ofComponents
      (fun f => whiskerLeftIso (δ i).hom (α_ _ _ _ ≪≫ whiskerLeftIso (d i).hom (α_ _ _ _)) ≪≫
        (α_ _ _ _).symm) fun η => nat _ _ η _ _
  let t₂ : conjFunctor (d i) (d j) ⋙ conjFunctor (δ i) (δ j) ≅ conjFunctor (ω i) (ω j) :=
    t₁ ≪≫ NatIso.hcomp
      ((postcomposing (x i) (x j) (a j)).mapIso
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (d j).counit _ ≪≫ λ_ _))
      ((precomposing (a i) (x i) (a j)).mapIso
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (d i).counit ≪≫ ρ_ _))
  -- the reading carries conjugation to conjugation
  let t₃ : conjFunctor (δ i) (δ j) ⋙ E.hom i j ≅ E.hom i j ⋙ conjFunctor (v i) (v j) :=
    NatIso.ofComponents (fun f => (E.compIso _ _).symm ≪≫
        whiskerLeftIso ((E.hom i i).obj (δ i).hom) (E.compIso f (δ j).inv).symm)
      fun {f f'} η => by
        have h₁ := E.compIso_natural_left η (δ j).inv
        have h₂ := E.compIso_natural_right (δ i).hom (η ▷ (δ j).inv)
        rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h₁ h₂
        change (E.hom i j).map ((δ i).hom ◁ η ▷ (δ j).inv) ≫
            (E.compIso _ _).inv ≫ _ ◁ (E.compIso f' (δ j).inv).inv =
          ((E.compIso _ _).inv ≫ _ ◁ (E.compIso f (δ j).inv).inv) ≫
            (E.hom i i).obj (δ i).hom ◁ (E.hom i j).map η ▷ (E.hom j j).obj (δ j).inv
        rw [← Category.assoc, ← h₂, Category.assoc, Category.assoc, ← whiskerLeft_comp,
          ← whiskerLeft_comp, h₁]
  exact ⟨Functor.isoWhiskerRight t₂.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ t₃ ≪≫ (Functor.associator _ _ _).symm⟩

end FusionFieldTheory.Handles.HomReading
