import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The image of an action under a functor with a monoidal unit

Let `F` be a lax monoidal functor from a monoidal category to itself with a monoidal natural
transformation `η` from the identity, as for the unit of a monoidal adjunction.  A monoid `G` that
acts on `A` acts on `F A`, through `G ⟶ F G`, and `A ⟶ F A` commutes with the actions.

## Main definitions

* `CategoryTheory.Mod.mapUnit G η`: the functor `A ↦ F A` on objects with an action of `G`.
* `CategoryTheory.Mod.toMapUnit G η`: the natural transformation to it.
-/

universe v u

open CategoryTheory MonoidalCategory Functor LaxMonoidal

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C ⥤ C} [F.LaxMonoidal]
  (G : C) [MonObj G] (η : 𝟭 C ⟶ F)

/-- The action of `G` on `F A` made from one on `A`. -/
def mapUnitSmul (A : C) [ModObj G A] : G ⊗ F.obj A ⟶ F.obj A :=
  η.app G ▷ F.obj A ≫ μ F G A ≫ F.map (ModObj.smul (M := G) (X := A))

/-- The image of an equivariant map is equivariant. -/
theorem mapUnitSmul_map {A B : C} [ModObj G A] [ModObj G B] (f : A ⟶ B) [IsModHom G f] :
    mapUnitSmul G η A ≫ F.map f = G ◁ F.map f ≫ mapUnitSmul G η B := by
  have h : F.map (ModObj.smul (M := G) (X := A)) ≫ F.map f =
      F.map (G ◁ f) ≫ F.map (ModObj.smul (M := G) (X := B)) := by
    rw [← Functor.map_comp, IsModHom.smul_hom (A := G) (f := f), Functor.map_comp]
    rfl
  simp only [mapUnitSmul, Category.assoc]
  rw [h, ← μ_natural_right_assoc, whisker_exchange_assoc]

variable [NatTrans.IsMonoidal η]

/-- The transformation from the identity is equivariant. -/
theorem smul_unit_app (A : C) [ModObj G A] :
    ModObj.smul (M := G) (X := A) ≫ η.app A = G ◁ η.app A ≫ mapUnitSmul G η A := by
  have h : ModObj.smul (M := G) (X := A) ≫ η.app A =
      η.app (G ⊗ A) ≫ F.map (ModObj.smul (M := G) (X := A)) := η.naturality _
  have h' : η.app (G ⊗ A) = (η.app G ⊗ₘ η.app A) ≫ μ F G A := by
    simpa using NatTrans.IsMonoidal.tensor (τ := η) G A
  rw [h, h', mapUnitSmul, whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]

/-- A monoid that acts on `A` acts on `F A`. -/
@[reducible] def mapUnitObj (A : C) [ModObj G A] : ModObj G (F.obj A) where
  smul := mapUnitSmul G η A
  one_smul := by
    change MonObj.one ▷ F.obj A ≫ mapUnitSmul G η A = (λ_ _).hom
    have h : F.map (MonObj.one ▷ A) ≫ F.map (ModObj.smul (M := G) (X := A)) =
        F.map (λ_ A).hom := by
      rw [← Functor.map_comp, ModObj.one_smul_self]
    have e : (MonObj.one : 𝟙_ C ⟶ G) ≫ η.app G = η.app (𝟙_ C) ≫ F.map MonObj.one :=
      η.naturality (MonObj.one : 𝟙_ C ⟶ G)
    have e' : η.app (𝟙_ C) = ε F := by
      simpa using NatTrans.IsMonoidal.unit (τ := η)
    rw [mapUnitSmul, ← MonoidalCategory.comp_whiskerRight_assoc, e,
      MonoidalCategory.comp_whiskerRight_assoc, μ_natural_left_assoc, h, e', left_unitality]
  mul_smul := by
    change MonObj.mul ▷ F.obj A ≫ mapUnitSmul G η A =
      (α_ _ _ _).hom ≫ G ◁ mapUnitSmul G η A ≫ mapUnitSmul G η A
    have h : F.map (MonObj.mul ▷ A) ≫ F.map (ModObj.smul (M := G) (X := A)) =
        F.map (α_ G G A).hom ≫ F.map (G ◁ ModObj.smul (M := G) (X := A)) ≫
          F.map (ModObj.smul (M := G) (X := A)) := by
      rw [← Functor.map_comp, ModObj.mul_smul_self, Functor.map_comp, Functor.map_comp]
    have e : (MonObj.mul : G ⊗ G ⟶ G) ≫ η.app G = η.app (G ⊗ G) ≫ F.map MonObj.mul :=
      η.naturality (MonObj.mul : G ⊗ G ⟶ G)
    have e' : η.app (G ⊗ G) = (η.app G ⊗ₘ η.app G) ≫ μ F G G := by
      simpa using NatTrans.IsMonoidal.tensor (τ := η) G G
    rw [mapUnitSmul, ← MonoidalCategory.comp_whiskerRight_assoc, e,
      MonoidalCategory.comp_whiskerRight_assoc, μ_natural_left_assoc, h, e',
      MonoidalCategory.comp_whiskerRight_assoc, associativity_assoc,
      ← μ_natural_right_assoc]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_left_assoc,
      associator_naturality_middle_assoc, whisker_exchange_assoc, Functor.id_obj]

/-- The functor `A ↦ F A` on objects with an action of `G`. -/
def mapUnit : Mod C G ⥤ Mod C G where
  obj A := letI := mapUnitObj G η A.X; ⟨F.obj A.X⟩
  map {A B} f :=
    letI := mapUnitObj G η A.X
    letI := mapUnitObj G η B.X
    .mk' (M := ⟨F.obj A.X⟩) (N := ⟨F.obj B.X⟩) (F.map f.hom) (mapUnitSmul_map G η f.hom)
  map_id A := by ext; exact F.map_id _
  map_comp f g := by ext; exact F.map_comp _ _

/-- The natural transformation from the identity. -/
def toMapUnit : 𝟭 (Mod C G) ⟶ mapUnit G η where
  app A :=
    letI := mapUnitObj G η A.X
    .mk' (M := A) (N := ⟨F.obj A.X⟩) (η.app A.X) (smul_unit_app G η A.X)
  naturality A B f := by ext; exact η.naturality f.hom

end CategoryTheory.Mod
