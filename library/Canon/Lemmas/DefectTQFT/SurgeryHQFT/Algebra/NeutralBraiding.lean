import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# Half-braidings of the neutral objects

The objects of degree one of a braided `G`-crossed category braid with every object. Only this
part of the crossed braiding enters the graded state sum on top of the theory of the neutral
component.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w w' v u

namespace DefectTQFT

/-- A class of objects, closed under tensor products, each with a natural half-braiding, natural
also in the object and multiplicative in it. -/
structure NeutralBraiding (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The class of objects. -/
  mem : C → Prop
  /-- The class is closed under tensor products. -/
  tensor_mem : ∀ {X Y : C}, mem X → mem Y → mem (X ⊗ Y)
  /-- The half-braiding of a member. -/
  β : ∀ (X : C), mem X → ∀ Y : C, X ⊗ Y ≅ Y ⊗ X
  /-- The half-braiding is natural in the member. -/
  natural_left : ∀ {X X' : C} (hX : mem X) (hX' : mem X') (f : X ⟶ X') (Y : C),
    f ▷ Y ≫ (β X' hX' Y).hom = (β X hX Y).hom ≫ Y ◁ f
  /-- The half-braiding is natural in the other object. -/
  natural_right : ∀ (X : C) (hX : mem X) {Y Y' : C} (f : Y ⟶ Y'),
    X ◁ f ≫ (β X hX Y').hom = (β X hX Y).hom ≫ f ▷ X
  /-- The hexagon in the other object. -/
  hexagon_forward : ∀ (X : C) (hX : mem X) (Y Z : C),
    (α_ X Y Z).hom ≫ (β X hX (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (β X hX Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β X hX Z).hom
  /-- The hexagon in the member. -/
  hexagon_reverse : ∀ (X Y : C) (hX : mem X) (hY : mem Y) (Z : C),
    (α_ X Y Z).inv ≫ (β (X ⊗ Y) (tensor_mem hX hY) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (β Y hY Z).hom ≫ (α_ X Z Y).inv ≫ (β X hX Z).hom ▷ Y

namespace NeutralBraiding

/-- The half-braidings of the objects of degree one of a braided crossed category. -/
def ofCrossed {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (S : TensorCat.BraidedGCrossed k G C) :
    NeutralBraiding C where
  mem := S.grading.component 1
  tensor_mem hX hY := by
    have h := S.grading.tensor_mem hX hY
    rwa [one_mul] at h
  β := S.trivialBraiding
  natural_left hX hX' f Y := S.trivialBraiding_naturality_left hX hX' f Y
  natural_right X hX _ _ f := S.trivialBraiding_naturality_right X hX f
  hexagon_forward X hX Y Z := S.trivialBraiding_hexagon_forward X hX Y Z
  hexagon_reverse X Y hX hY Z := S.trivialBraiding_hexagon_reverse X Y hX hY _ Z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- The half-braiding with a tensor product, one factor after the other. -/
theorem β_tensor_right (X : C) (hX : N.mem X) (Y Z : C) :
    (N.β X hX (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (N.β X hX Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (N.β X hX Z).hom ≫ (α_ Y Z X).inv := by
  rw [← reassoc_of% N.hexagon_forward X hX Y Z]
  simp

/-- The half-braiding of a tensor product, one factor after the other. -/
theorem β_tensor_left (X Y : C) (hX : N.mem X) (hY : N.mem Y) (h : N.mem (X ⊗ Y)) (Z : C) :
    (N.β (X ⊗ Y) h Z).hom = (α_ X Y Z).hom ≫ X ◁ (N.β Y hY Z).hom ≫ (α_ X Z Y).inv ≫
      (N.β X hX Z).hom ▷ Y ≫ (α_ Z X Y).hom := by
  rw [← reassoc_of% N.hexagon_reverse X Y hX hY Z]
  simp

end NeutralBraiding

end DefectTQFT

end
