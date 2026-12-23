import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Monoidal categories from a unit without coherence

A tensor product with an associator satisfying the pentagon and an object `I` on which tensoring
from either side is isomorphic to the identity is a monoidal category: there are coherent unitors,
determined by an isomorphism `I ⊗ I ≅ I`, with which the triangle holds. This is the observation
of Saavedra, in the form given by J. Kock, *Elementary remarks on units in monoidal categories*.
The given isomorphisms with the identity need not satisfy any compatibility.

## Main results

* `CategoryTheory.monoidalCategoryOfUnit`.
-/

universe v u

namespace CategoryTheory

open CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (T : C ⥤ C ⥤ C)
  (α : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T)

namespace UnitCoherence

/-- The component of an associativity isomorphism of a bifunctor. -/
abbrev assocIso (X Y Z : C) :
    (T.obj ((T.obj X).obj Y)).obj Z ≅ (T.obj X).obj ((T.obj Y).obj Z) :=
  ((α.app X).app Y).app Z

theorem assocIso_naturality₁ {X X' : C} (f : X ⟶ X') (Y Z : C) :
    (T.map ((T.map f).app Y)).app Z ≫ (assocIso T α X' Y Z).hom =
      (assocIso T α X Y Z).hom ≫ (T.map f).app ((T.obj Y).obj Z) :=
  NatTrans.congr_app (NatTrans.congr_app (α.hom.naturality f) Y) Z

theorem assocIso_naturality₂ (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    (T.map ((T.obj X).map f)).app Z ≫ (assocIso T α X Y' Z).hom =
      (assocIso T α X Y Z).hom ≫ (T.obj X).map ((T.map f).app Z) :=
  NatTrans.congr_app ((α.hom.app X).naturality f) Z

@[reassoc]
theorem assocIso_naturality₃ (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    (T.obj ((T.obj X).obj Y)).map f ≫ (assocIso T α X Y Z').hom =
      (assocIso T α X Y Z).hom ≫ (T.obj X).map ((T.obj Y).map f) :=
  ((α.hom.app X).app Y).naturality f

variable {I : C} (u : (T.obj I).obj I ≅ I)

section Left

variable [(T.obj I).Full] [(T.obj I).Faithful]

/-- The left unitor determined by `u`. -/
noncomputable def leftUnit (X : C) : (T.obj I).obj X ≅ X :=
  (T.obj I).preimageIso ((assocIso T α I I X).symm ≪≫ (T.mapIso u).app X)

theorem map_leftUnit (X : C) : (T.obj I).map (leftUnit T α u X).hom =
    (assocIso T α I I X).inv ≫ (T.map u.hom).app X := by
  simp [leftUnit]

@[reassoc]
theorem leftUnit_naturality {X Y : C} (f : X ⟶ Y) :
    (T.obj I).map f ≫ (leftUnit T α u Y).hom = (leftUnit T α u X).hom ≫ f := by
  apply (T.obj I).map_injective
  rw [map_comp, map_comp, map_leftUnit, map_leftUnit, Category.assoc,
    ← (T.map u.hom).naturality f, ← cancel_epi (assocIso T α I I X).hom,
    ← assocIso_naturality₃_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

end Left

section Right

variable [(T.flip.obj I).Full] [(T.flip.obj I).Faithful]

/-- The right unitor determined by `u`. -/
noncomputable def rightUnit (X : C) : (T.obj X).obj I ≅ X :=
  (T.flip.obj I).preimageIso (assocIso T α X I I ≪≫ (T.obj X).mapIso u)

theorem map_rightUnit (X : C) : (T.map (rightUnit T α u X).hom).app I =
    (assocIso T α X I I).hom ≫ (T.obj X).map u.hom := by
  exact (T.flip.obj I).map_preimage _

theorem rightUnit_naturality {X Y : C} (f : X ⟶ Y) :
    (T.map f).app I ≫ (rightUnit T α u Y).hom = (rightUnit T α u X).hom ≫ f := by
  apply (T.flip.obj I).map_injective
  show (T.map ((T.map f).app I ≫ _)).app I = (T.map (_ ≫ f)).app I
  rw [T.map_comp, T.map_comp, NatTrans.comp_app, NatTrans.comp_app, map_rightUnit, map_rightUnit,
    ← Category.assoc, assocIso_naturality₁, Category.assoc, Category.assoc, (T.map f).naturality]

end Right

variable [(T.obj I).Full] [(T.obj I).Faithful] [(T.flip.obj I).Full] [(T.flip.obj I).Faithful]

/-- The unitors determined by one isomorphism `I ⊗ I ≅ I` satisfy the triangle identity. -/
theorem triangle (hpent : ∀ W X Y Z : C,
      (T.map (assocIso T α W X Y).hom).app Z ≫ (assocIso T α W ((T.obj X).obj Y) Z).hom ≫
          (T.obj W).map (assocIso T α X Y Z).hom =
        (assocIso T α ((T.obj W).obj X) Y Z).hom ≫ (assocIso T α W X ((T.obj Y).obj Z)).hom)
    (X Y : C) :
    (assocIso T α X I Y).hom ≫ (T.obj X).map (leftUnit T α u Y).hom =
      (T.map (rightUnit T α u X).hom).app Y := by
  -- it suffices to check it on `I ⊗ Y`, where it is the pentagon
  have key : (assocIso T α X I ((T.obj I).obj Y)).hom ≫
      (T.obj X).map ((T.obj I).map (leftUnit T α u Y).hom) =
        (T.map (rightUnit T α u X).hom).app ((T.obj I).obj Y) := by
    have h := congrArg (T.map · |>.app Y) (map_rightUnit T α u X)
    simp only [T.map_comp, NatTrans.comp_app] at h
    rw [← cancel_epi (assocIso T α ((T.obj X).obj I) I Y).hom, ← assocIso_naturality₁, h,
      ← Category.assoc, ← hpent, map_leftUnit, map_comp]
    simp only [Category.assoc, ← map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, assocIso_naturality₂]
  rw [← cancel_epi ((T.obj ((T.obj X).obj I)).map (leftUnit T α u Y).hom),
    assocIso_naturality₃_assoc, ← map_comp, (T.map (rightUnit T α u X).hom).naturality, ← key,
    Category.assoc, ← map_comp]

end UnitCoherence

open UnitCoherence

variable (I : C) (l : T.obj I ≅ 𝟭 C) (r : T.flip.obj I ≅ 𝟭 C)

/-- The monoidal category of a bifunctor with an associator satisfying the pentagon and an object
tensoring with which on either side is isomorphic to the identity. The tensor product and the
associator are the given ones and the unit is the given object. -/
@[implicit_reducible]
noncomputable def monoidalCategoryOfUnit (hpent : ∀ W X Y Z : C,
      (T.map (assocIso T α W X Y).hom).app Z ≫ (assocIso T α W ((T.obj X).obj Y) Z).hom ≫
          (T.obj W).map (assocIso T α X Y Z).hom =
        (assocIso T α ((T.obj W).obj X) Y Z).hom ≫ (assocIso T α W X ((T.obj Y).obj Z)).hom) :
    MonoidalCategory C :=
  haveI : (T.obj I).Full := Functor.Full.of_iso l.symm
  haveI : (T.obj I).Faithful := Functor.Faithful.of_iso l.symm
  haveI : (T.flip.obj I).Full := Functor.Full.of_iso r.symm
  haveI : (T.flip.obj I).Faithful := Functor.Faithful.of_iso r.symm
  { tensorObj := fun X Y => (T.obj X).obj Y
    whiskerLeft := fun X {_ _} f => (T.obj X).map f
    whiskerRight := fun {_ _} f Y => (T.map f).app Y
    tensorUnit := I
    associator := fun X Y Z => assocIso T α X Y Z
    leftUnitor := fun X => leftUnit T α (l.app I) X
    rightUnitor := fun X => rightUnit T α (l.app I) X
    tensorHom_def := fun _ _ => rfl
    id_tensorHom_id := fun X Y => by simp
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by simp
    whiskerLeft_id := fun X Y => (T.obj X).map_id Y
    id_whiskerRight := fun X Y => by simp
    associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      simp only [T.map_comp, NatTrans.comp_app, Category.assoc]
      rw [assocIso_naturality₃, ← Category.assoc ((T.map ((T.obj Y₁).map f₂)).app X₃),
        assocIso_naturality₂, Category.assoc,
        ← Category.assoc ((T.map ((T.map f₁).app X₂)).app X₃), assocIso_naturality₁,
        Category.assoc, Functor.map_comp]
    leftUnitor_naturality := fun f => leftUnit_naturality T α _ f
    rightUnitor_naturality := fun f => rightUnit_naturality T α _ f
    pentagon := hpent
    triangle := fun X Y => UnitCoherence.triangle T α _ hpent X Y }

end CategoryTheory
