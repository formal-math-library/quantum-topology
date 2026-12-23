import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The kernel of a homomorphism of group schemes

A group scheme over a scheme `S` is a group object of the category of schemes over `S`, and a
homomorphism of group schemes is a morphism of group objects.  The kernel of a homomorphism
`f : G ⟶ H` is the base change of `f` along the identity section `e_H : S ⟶ H`, the fibre
product `G ×_H S`, with the group structure that it has as a fibre product of group schemes.

The definition is made for the group objects of any cartesian monoidal category `C` with fibre
products: the terminal object `𝟙_ C` is the trivial group object, the unit `η : 𝟙_ C ⟶ H` of `H`
is a homomorphism from it, and the kernel is the fibre product of `f` and `η` among the group
objects of `C`.  Group schemes over `S` are the case `C = Over S`, where `𝟙_ C` is `S` itself.

## Main definition

* `CategoryTheory.Grp.kernel f`: the kernel of the homomorphism `f`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory.Grp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]

/-- The kernel of a homomorphism `f : G ⟶ H` of group objects of `C`: the fibre product
`G ×_H 𝟙` of `f` and the unit section `η : 𝟙 ⟶ H` of `H`, formed among the group objects of
`C`.  Here `𝟙`, the terminal object of `C`, is the trivial group object and `η` is a
homomorphism.  For the schemes over a scheme `S`, `C = Over S`, the group objects are the group
schemes over `S`, the terminal object is `S`, the unit section is the identity section
`e_H : S ⟶ H`, and `kernel f` is the `S`-group scheme `ker f = G ×_H S`.

Convention: the fibre product is taken in the category `Grp C` of group objects; its underlying object is the fibre product in `C`, and its `T`-points are the kernel of `G(T) → H(T)`, for every object `T`.

See more: brinon-conrad-cmi p.85
Original citation: Poonen (2017), Rational points on varieties, p.133.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.1.4;
Poonen, Lectures on rational points on curves, Remark 4.1.6 -/
noncomputable def kernel {G H : Grp C} (f : G ⟶ H) : Grp C :=
  pullback f (Grp.ofHom η[H.X] : Grp.mk (𝟙_ C) ⟶ H)

end CategoryTheory.Grp
