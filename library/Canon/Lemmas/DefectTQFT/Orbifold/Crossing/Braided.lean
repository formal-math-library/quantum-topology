/-
The braided category `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleIso

/-!
# The braiding of `C_A`

The bubble braiding makes the monoidal category `C_A` braided.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.braidedCategory`: the structure.
* `CrossingObject.map_braiding`: on pairs its braiding is the bubble diagram.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ}

attribute [local instance] monoidalCategory

/-- The inverse of the associator on a triple. -/
theorem pairProj_associator_inv (X Y Z : D.CrossingObject) :
    X.X ◁ pairProj Y Z ≫ pairProj X (Y ⊗ Z) ≫ (α_ X Y Z).inv.1 =
      (α_ X.X Y.X Z.X).inv ≫ pairProj X Y ▷ Z.X ≫ pairProj (X ⊗ Y) Z := by
  rw [Iso.eq_inv_comp, ← Category.assoc (X.X ◁ pairProj Y Z), ← Category.assoc,
    ← pairProj_associator]
  simp only [Category.assoc, ← comp_fst, Iso.hom_inv_id]
  rw [id_fst]
  erw [Category.comp_id]

/-- The braiding is natural in the first object. -/
theorem pairBraiding_naturality_left {X Y : D.CrossingObject} (f : X ⟶ Y) (Z : D.CrossingObject) :
    f ▷ Z ≫ (pairBraiding Y Z).hom = (pairBraiding X Z).hom ≫ Z ◁ f := by
  refine pairObject_hom_ext X Z ?_
  rw [comp_fst, comp_fst, pairProj_pairBraiding_assoc, pairProj_whiskerLeft]
  erw [pairProj_whiskerRight_assoc]
  rw [pairProj_pairBraiding]
  have h := bubbleBraiding_natural f (𝟙 Z)
  rw [id_fst, tensorHom_id, id_tensorHom] at h
  rw [reassoc_of% h]

/-- The braiding is natural in the second object. -/
theorem pairBraiding_naturality_right (X : D.CrossingObject) {Y Z : D.CrossingObject} (f : Y ⟶ Z) :
    X ◁ f ≫ (pairBraiding X Z).hom = (pairBraiding X Y).hom ≫ f ▷ X := by
  refine pairObject_hom_ext X Y ?_
  rw [comp_fst, comp_fst, pairProj_pairBraiding_assoc, pairProj_whiskerRight]
  erw [pairProj_whiskerLeft_assoc]
  rw [pairProj_pairBraiding]
  have h := bubbleBraiding_natural (𝟙 X) f
  rw [id_fst, tensorHom_id, id_tensorHom] at h
  rw [reassoc_of% h]

/-- The braiding of `C_A`. -/
@[instance_reducible]
def braidedCategory : BraidedCategory D.CrossingObject where
  braiding X Y := pairBraiding X Y
  braiding_naturality_right X _ _ f := pairBraiding_naturality_right X f
  braiding_naturality_left f Z := pairBraiding_naturality_left f Z
  hexagon_forward X Y Z := by
    refine pairObject_hom_ext (X ⊗ Y) Z ((cancel_epi (pairProj X Y ▷ Z.X)).1 ?_)
    simp only [comp_fst]
    erw [pairProj_associator_assoc, pairProj_pairBraiding_assoc]
    erw [reassoc_of% pairProj_bubbleBraiding_right X Y Z]
    erw [pairProj_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    erw [pairProj_pairBraiding, comp_whiskerRight_assoc]
    erw [pairProj_associator_assoc]
    erw [pairProj_whiskerLeft]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc]
    erw [pairProj_pairBraiding, MonoidalCategory.whiskerLeft_comp_assoc]
    erw [pairProj_associator]
    simp
  hexagon_reverse X Y Z := by
    refine pairObject_hom_ext X (Y ⊗ Z) ((cancel_epi (X.X ◁ pairProj Y Z)).1 ?_)
    simp only [comp_fst]
    erw [reassoc_of% pairProj_associator_inv X Y Z, pairProj_pairBraiding_assoc]
    erw [reassoc_of% pairProj_bubbleBraiding_left X Y Z]
    erw [pairProj_whiskerLeft_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    erw [pairProj_pairBraiding, MonoidalCategory.whiskerLeft_comp_assoc]
    erw [reassoc_of% pairProj_associator_inv X Z Y]
    erw [pairProj_whiskerRight]
    erw [← comp_whiskerRight_assoc]
    erw [pairProj_pairBraiding, comp_whiskerRight_assoc]
    erw [pairProj_associator_inv]
    simp

/-- Through the forgetful functor the braiding is the bubble diagram. -/
theorem map_braiding (X Y : D.CrossingObject) :
    letI := braidedCategory (D := D)
    letI := laxForget (D := D)
    (Functor.LaxMonoidal.μ (forget D) X Y ≫ (forget D).map (β_ X Y).hom : X.X ⊗ Y.X ⟶ _) =
      bubbleBraiding X Y ≫ Functor.LaxMonoidal.μ (forget D) Y X :=
  pairProj_pairBraiding X Y

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT
