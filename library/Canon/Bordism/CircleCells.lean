/-
The circle as a balanced pseudomonoid of a bicategory of bordisms.
-/
import Canon.FurtherNotions.CirclePseudomonoid

/-!
# The circle pseudomonoid of a bicategory of bordisms

A symmetric monoidal bicategory whose cells are bordisms with further structure, such as bounding
manifolds, maps to the oriented bordism bicategory by a strict homomorphism, which forgets the
further structure (`BordismB.MonoidalCells`).  A balanced pseudomonoid of it is the circle if this
homomorphism carries it to the circle pseudomonoid of the oriented bordism bicategory
(`FurtherNotions.IsCirclePseudomonoid`).

## Main definitions

* `BordismB.MonoidalCells.CarriesPseudomonoid cells P Q`: the strict homomorphism `cells` carries
  the balanced pseudomonoid `P` to the balanced pseudomonoid `Q`.
* `BordismB.MonoidalCells.IsCirclePseudomonoid cells P`: the balanced pseudomonoid `P` is the
  circle.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace BordismB.MonoidalCells

/-- The strict homomorphism with the maps `obj`, `hom` and `hom₂` *carries* the balanced
pseudomonoid `P` to the balanced pseudomonoid `Q`: it carries the object of `P` to that of `Q`, the
multiplication and the unit to those of `Q`, and the associator, the two unitors, the braiding and
the twist to those of `Q`. -/
def CarriesPseudomonoid {N : SymMonBicat.{w₂, v₂, u₂}} {M : SymMonBicat.{w₁, v₁, u₁}}
    {obj : M.carrier → N.carrier} {hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
    (_ : MonoidalCells N M obj hom hom₂) (P : BalancedPseudomonoid M) (Q : BalancedPseudomonoid N) :
    Prop :=
  obj P.carrier = Q.carrier ∧ HEq (hom P.mul) Q.mul ∧ HEq (hom P.one) Q.one ∧
    HEq (hom₂ P.assoc.hom) Q.assoc.hom ∧
    HEq (hom₂ (P.leftUnit : _ ≅ M.monoidal.tensorUnit.lApp P.carrier).hom)
      (Q.leftUnit : _ ≅ N.monoidal.tensorUnit.lApp Q.carrier).hom ∧
    HEq (hom₂ P.rightUnit.hom) Q.rightUnit.hom ∧ HEq (hom₂ P.braid.hom) Q.braid.hom ∧
    HEq (hom₂ P.twist.hom) Q.twist.hom

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (cells : MonoidalCells 1 M obj @hom @hom₂)

/-- The balanced pseudomonoid `P` of a symmetric monoidal bicategory whose cells are bordisms with
further structure is the *circle*: the strict homomorphism `cells`, which forgets the further
structure, carries it to the circle pseudomonoid of the oriented bordism bicategory
(`FurtherNotions.IsCirclePseudomonoid`).

See more: bdsv-extended-3d-bordism-modular-objects p.6
See more: bdsv-modular-categories-bordism p.16
Convention: the cells may carry further structure, forgotten by the strict homomorphism; the balanced part only, as for `FurtherNotions.IsCirclePseudomonoid`. -/
def IsCirclePseudomonoid (P : BalancedPseudomonoid M) : Prop :=
  ∃ C : BalancedPseudomonoid (BordismBicat 1),
    FurtherNotions.IsCirclePseudomonoid C ∧ cells.CarriesPseudomonoid P C

end BordismB.MonoidalCells
