/-
Biadjoint 1-morphisms up to grading shift in a graded bicategory.
-/
import Canon.Bicategory.Graded
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Biadjoint 1-morphisms up to grading shift

In a graded bicategory, two 1-morphisms `f : a ⟶ b` and `g : b ⟶ a` are biadjoint up to
grading shift when `g` is a right adjoint and a left adjoint of `f`, by adjunctions whose units
and counits are homogeneous 2-morphisms, of any degrees.

* `CategoryTheory.Bicategory.Grading.IsBiadjointUpToShift G f g`
-/

namespace CategoryTheory.Bicategory.Grading

universe w v u

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The 1-morphisms `f : a ⟶ b` and `g : b ⟶ a` of the bicategory `B`, graded by `G`, are
biadjoint up to grading shift.  There is an adjunction between `f` and `g` with `f` on the
left, that is a unit `𝟙 a ⟶ f ≫ g` and a counit `g ≫ f ⟶ 𝟙 b` satisfying the two triangle
identities, in which the unit and the counit are homogeneous 2-morphisms; and there is an
adjunction between `g` and `f` with `g` on the left, with a unit `𝟙 b ⟶ g ≫ f` and a counit
`f ≫ g ⟶ 𝟙 a`, which are homogeneous as well.  So `g` is a right and a left adjoint of `f`.
The degrees of the four 2-morphisms are not asked to be zero.

See more: khovanov-lauda-iii p.22
See more: khovanov-lauda-iii p.21
Convention: the composite f ≫ g is in diagrammatic order, first f and then g; shifts of the 1-morphisms are not needed to state the notion and are not assumed, and the units and counits are asked to exist and are not chosen. -/
structure IsBiadjointUpToShift (G : Grading B) {a b : B} (f : a ⟶ b) (g : b ⟶ a) : Prop where
  /-- `g` is a right adjoint of `f`, by an adjunction with homogeneous unit and counit. -/
  exists_adjunction : ∃ adj : Adjunction f g,
    (∃ s, adj.unit ∈ G.deg (𝟙 a) (f ≫ g) s) ∧ ∃ s, adj.counit ∈ G.deg (g ≫ f) (𝟙 b) s
  /-- `g` is a left adjoint of `f`, by an adjunction with homogeneous unit and counit. -/
  exists_adjunction_symm : ∃ adj : Adjunction g f,
    (∃ s, adj.unit ∈ G.deg (𝟙 b) (g ≫ f) s) ∧ ∃ s, adj.counit ∈ G.deg (f ≫ g) (𝟙 a) s

end CategoryTheory.Bicategory.Grading
