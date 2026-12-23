import Canon.Bicategory.Shifted
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalars on the 2-morphisms between shifted 1-morphisms

Let `B` be a graded bicategory whose categories of 1-morphisms are `k`-linear. When every
homogeneous part is closed under the multiplication by scalars, the 2-morphisms between two
shifted 1-morphisms form a `k`-module (`Shifted.homModule`) and the categories of shifted
1-morphisms are `k`-linear (`Shifted.homLinear`). The closure is an explicit hypothesis of these
definitions, which are therefore not instances.
-/

universe w v u uk

namespace CategoryTheory.Bicategory.Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {k : Type uk} [Semiring k] [∀ a b : B, Linear k (a ⟶ b)]

/-- The multiplication of a 2-morphism between shifted 1-morphisms by a scalar, when the
homogeneous parts of `B` are closed under the multiplication by scalars: the underlying
2-morphism of `r • x` is `r` times that of `x`. -/
@[instance_reducible]
def homSMul
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    {a b : Shifted B} (f g : a ⟶ b) : SMul k (f ⟶ g) :=
  ⟨fun r x => ⟨r • x.1, hdeg r x.2⟩⟩

/-- The `k`-module of the 2-morphisms between two shifted 1-morphisms, when the homogeneous
parts of `B` are closed under the multiplication by scalars. -/
@[instance_reducible]
def homModule
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    {a b : Shifted B} (f g : a ⟶ b) : Module k (f ⟶ g) :=
  letI := homSMul hdeg f g
  Function.Injective.module k (AddSubgroup.subtype (Grading.deg f.1 g.1 (f.2 - g.2)))
    Subtype.val_injective (fun _ _ => rfl)

/-- The categories of shifted 1-morphisms of `B` are `k`-linear, when the homogeneous parts of
`B` are closed under the multiplication by scalars. -/
@[instance_reducible]
def homLinear
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (a b : Shifted B) : Linear k (a ⟶ b) where
  homModule f g := homModule hdeg f g
  smul_comp _ _ _ r x y := Subtype.ext (Linear.smul_comp _ _ _ r x.1 y.1)
  comp_smul _ _ _ x r y := Subtype.ext (Linear.comp_smul _ _ _ x.1 r y.1)

end CategoryTheory.Bicategory.Shifted
