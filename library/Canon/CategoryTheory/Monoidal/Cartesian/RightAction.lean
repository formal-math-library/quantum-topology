import Mathlib.CategoryTheory.Monoidal.Grp

/-!
# Right actions of group objects

A right action of a group object `G` of a cartesian monoidal category on an object `X` is an
action morphism `X ⊗ G ⟶ X` which is associative and unital. For the category of schemes over a
base scheme this is a right action of a group scheme on a scheme.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- A right action of a group object `G` of a cartesian monoidal category on an object `X`: an
action morphism `act : X ⊗ G ⟶ X` which is associative, `(x · g) · h = x · (g * h)`, and unital,
`x · 1 = x`.

Convention: the definition is stated for a group object of any cartesian monoidal category. In the
category `Over S` of schemes over a scheme `S`, where `X ⊗ Λ` is the fibre product `X ×_S Λ` and a
group object is a group scheme over `S`, it is a right action of the group scheme `Λ` on the
`S`-scheme `X`.

See more: goerss-quasi-coherent-sheaves p.51
Original citation: Poonen (2017), Rational points on varieties, p.132.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, §2.2.1, Definition 2.15 and Proposition 2.16 -/
structure GrpObj.RightAction {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] (X : C) where
  /-- The action morphism. -/
  act : X ⊗ G ⟶ X
  /-- Acting by two elements in turn is acting by their product. -/
  assoc : act ▷ G ≫ act = (α_ X G G).hom ≫ X ◁ μ[G] ≫ act
  /-- The unit acts as the identity. -/
  unit : (ρ_ X).inv ≫ X ◁ η[G] ≫ act = 𝟙 X

end CategoryTheory
