/-
Scalars on the 2-morphisms of the part of degree zero of a graded bicategory.
-/
import Canon.Lemmas.Bicategory.DegreeZero
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalars on the 2-morphisms of degree zero

Let `C` be a bicategory with a grading `G` whose categories of 1-morphisms are `k`-linear.  When
every homogeneous part is closed under the multiplication by scalars, the 2-morphisms of degree
zero between two 1-morphisms form a `k`-module (`DegreeZero.homModule`) and the categories of
1-morphisms of the part of degree zero are `k`-linear (`DegreeZero.homLinear`).  The closure is
an explicit hypothesis of these definitions, which are therefore not instances.
-/

universe w v u uk

namespace CategoryTheory.Bicategory.DegreeZero

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)] {G : Grading C}
  {k : Type uk} [Semiring k] [∀ a b : C, Linear k (a ⟶ b)]

/-- The multiplication of a 2-morphism of degree zero by a scalar, when the homogeneous parts
of `C` are closed under the multiplication by scalars: the underlying 2-morphism of `r • x` is
`r` times that of `x`. -/
@[instance_reducible]
def homSMul
    (hdeg : ∀ {a b : C} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ G.deg f g n → r • x ∈ G.deg f g n)
    {a b : DegreeZero G} (f g : a ⟶ b) : SMul k (f ⟶ g) :=
  ⟨fun r x => ⟨r • x.1, hdeg r x.2⟩⟩

/-- The `k`-module of the 2-morphisms of degree zero between two 1-morphisms, when the
homogeneous parts of `C` are closed under the multiplication by scalars. -/
@[instance_reducible]
def homModule
    (hdeg : ∀ {a b : C} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ G.deg f g n → r • x ∈ G.deg f g n)
    {a b : DegreeZero G} (f g : a ⟶ b) : Module k (f ⟶ g) :=
  letI := homSMul hdeg f g
  Function.Injective.module k (AddSubgroup.subtype (G.deg f.hom g.hom 0))
    Subtype.val_injective (fun _ _ => rfl)

/-- The categories of 1-morphisms of the part of degree zero of `C` are `k`-linear, when the
homogeneous parts of `C` are closed under the multiplication by scalars. -/
@[instance_reducible]
def homLinear
    (hdeg : ∀ {a b : C} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ G.deg f g n → r • x ∈ G.deg f g n)
    (a b : DegreeZero G) : Linear k (a ⟶ b) where
  homModule f g := homModule hdeg f g
  smul_comp _ _ _ r x y := Subtype.ext (Linear.smul_comp _ _ _ r x.1 y.1)
  comp_smul _ _ _ x r y := Subtype.ext (Linear.comp_smul _ _ _ x.1 r y.1)

end CategoryTheory.Bicategory.DegreeZero
