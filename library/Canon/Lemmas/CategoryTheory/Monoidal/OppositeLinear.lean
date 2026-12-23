/-
The additive and linear structure of the monoidal opposite of a linear monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The monoidal opposite of a linear monoidal category

The monoidal opposite `Cᴹᵒᵖ` of a monoidal category `C` has the objects and the arrows of `C`
and the tensor product in the reverse order. When the arrows of `C` form abelian groups, or
modules over a ring `R`, so do the arrows of `Cᴹᵒᵖ`
(`CategoryTheory.Preadditive.monoidalOpposite`, `CategoryTheory.Linear.monoidalOpposite`), and
the tensor product of `Cᴹᵒᵖ` is additive, or `R`-linear, in each variable when that of `C` is
(`CategoryTheory.MonoidalPreadditive.monoidalOpposite`,
`CategoryTheory.MonoidalLinear.monoidalOpposite`). Sums, scalar multiples and products of
endomorphisms in `Cᴹᵒᵖ` are those of `C` (`CategoryTheory.unmop_sum`,
`CategoryTheory.unmop_smul`, `CategoryTheory.MonoidalOpposite.endMulEquiv`).

The structures are definitions, not instances: a file that needs them makes them local
instances.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The arrows between two objects of the monoidal opposite are the arrows between the two
objects of the category. -/
def MonoidalOpposite.homEquiv (X Y : Cᴹᵒᵖ) : (X ⟶ Y) ≃ (unmop X ⟶ unmop Y) :=
  ⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩

/-- The endomorphisms of an object of the monoidal opposite, with composition, are the
endomorphisms of the object. -/
def MonoidalOpposite.endMulEquiv (X : Cᴹᵒᵖ) : End X ≃* End (unmop X) where
  toFun f := Quiver.Hom.unmop (show X ⟶ X from f)
  invFun f := Quiver.Hom.mop (show unmop X ⟶ unmop X from f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The additive structure of the monoidal opposite of a preadditive category: arrows are added
as arrows of the category. -/
@[instance_reducible]
def Preadditive.monoidalOpposite [Preadditive C] : Preadditive Cᴹᵒᵖ where
  homGroup X Y := (MonoidalOpposite.homEquiv X Y).addCommGroup
  add_comp _ _ _ f f' g :=
    Quiver.Hom.unmop_inj (Preadditive.add_comp _ _ _ f.unmop f'.unmop g.unmop)
  comp_add _ _ _ f g g' :=
    Quiver.Hom.unmop_inj (Preadditive.comp_add _ _ _ f.unmop g.unmop g'.unmop)

/-- The linear structure of the monoidal opposite of a linear category: arrows are multiplied
by scalars as arrows of the category. -/
@[instance_reducible]
def Linear.monoidalOpposite (R : Type w) [Semiring R] [Preadditive C] [Linear R C] :
    @Linear R _ Cᴹᵒᵖ _ Preadditive.monoidalOpposite :=
  letI : Preadditive Cᴹᵒᵖ := Preadditive.monoidalOpposite
  { homModule := fun X Y => (MonoidalOpposite.homEquiv X Y).module R
    smul_comp := fun _ _ _ r f g => Quiver.Hom.unmop_inj (Linear.smul_comp _ _ _ r f.unmop g.unmop)
    comp_smul := fun _ _ _ f r g =>
      Quiver.Hom.unmop_inj (Linear.comp_smul _ _ _ f.unmop r g.unmop) }

section Unmop

variable [Preadditive C]

attribute [local instance] Preadditive.monoidalOpposite

/-- The sum of two arrows of the monoidal opposite is their sum in the category. -/
theorem unmop_add {X Y : Cᴹᵒᵖ} (f g : X ⟶ Y) : (f + g).unmop = f.unmop + g.unmop :=
  rfl

/-- The zero arrow of the monoidal opposite is the zero arrow of the category. -/
theorem unmop_zero (X Y : Cᴹᵒᵖ) : (0 : X ⟶ Y).unmop = 0 :=
  rfl

/-- A finite sum of arrows of the monoidal opposite is their sum in the category. -/
theorem unmop_sum {ι : Type*} (s : Finset ι) {X Y : Cᴹᵒᵖ} (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).unmop = ∑ i ∈ s, (f i).unmop :=
  map_sum (⟨⟨Quiver.Hom.unmop, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ Y) →+ (unmop X ⟶ unmop Y)) f s

attribute [local instance] Linear.monoidalOpposite

/-- A scalar multiple of an arrow of the monoidal opposite is its scalar multiple in the
category. -/
theorem unmop_smul {R : Type w} [Semiring R] [Linear R C] {X Y : Cᴹᵒᵖ} (r : R) (f : X ⟶ Y) :
    (r • f).unmop = r • f.unmop :=
  rfl

end Unmop

section Monoidal

variable [Preadditive C] [MonoidalCategory C]

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

/-- The tensor product of the monoidal opposite is additive in each variable when that of the
category is. -/
theorem MonoidalPreadditive.monoidalOpposite [MonoidalPreadditive C] :
    MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero {X Y Z} := Quiver.Hom.unmop_inj <| by
    rw [unmop_whiskerLeft, unmop_zero, unmop_zero, MonoidalPreadditive.zero_whiskerRight]
  zero_whiskerRight {X Y Z} := Quiver.Hom.unmop_inj <| by
    rw [unmop_whiskerRight, unmop_zero, unmop_zero, MonoidalPreadditive.whiskerLeft_zero]
  whiskerLeft_add {X Y Z} f g := Quiver.Hom.unmop_inj <| by
    rw [unmop_whiskerLeft, unmop_add, unmop_add, MonoidalPreadditive.add_whiskerRight,
      unmop_whiskerLeft, unmop_whiskerLeft]
  add_whiskerRight {X Y Z} f g := Quiver.Hom.unmop_inj <| by
    rw [unmop_whiskerRight, unmop_add, unmop_add, MonoidalPreadditive.whiskerLeft_add,
      unmop_whiskerRight, unmop_whiskerRight]

/-- The tensor product of the monoidal opposite is linear in each variable when that of the
category is. -/
theorem MonoidalLinear.monoidalOpposite (R : Type w) [Semiring R] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] :
    @MonoidalLinear R _ Cᴹᵒᵖ _ Preadditive.monoidalOpposite (Linear.monoidalOpposite R) _
      MonoidalPreadditive.monoidalOpposite :=
  letI : MonoidalPreadditive Cᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  { whiskerLeft_smul := fun X {Y Z} r f => Quiver.Hom.unmop_inj <| by
      rw [unmop_whiskerLeft, unmop_smul, unmop_smul, MonoidalLinear.smul_whiskerRight,
        unmop_whiskerLeft]
    smul_whiskerRight := fun r {Y Z} f X => Quiver.Hom.unmop_inj <| by
      rw [unmop_whiskerRight, unmop_smul, unmop_smul, MonoidalLinear.whiskerLeft_smul,
        unmop_whiskerRight] }

end Monoidal

end CategoryTheory
