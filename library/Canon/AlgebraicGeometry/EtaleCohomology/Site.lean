import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.Localization
import Canon.AlgebraicGeometry.EtaleCohomology.FundamentalGroup

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {A : Type u₂} [Category.{v₂} A]

/-- A morphism of presheaves `η : P ⟶ Q` *exhibits `Q` as the sheaf associated with `P`* (the
sheafification of `P`) if `Q` is a sheaf for `J` and every morphism from `P` to a sheaf `F` factors
uniquely through `η`. Equivalently, `g ↦ η ≫ g` is a bijection `Hom(Q, F) ≃ Hom(P, F)` for every
sheaf `F`, i.e. `η` lies in Mathlib's `J.W`.
Original citation: Milne, Lectures on Étale Cohomology, Definition 7.11.
See more: Stacks Project, Tag 00WG and Tag 00WH; Nicolaescu, Lectures on the Geometry of Manifolds,
Definition 7.5.10; Lurie, Higher Topos Theory, arXiv:math/0608040.
Original citation: Poonen, Rational Points on Varieties, Definition 6.3.21.
See more: Stacks Project, Sites and Sheaves, Definition 10.11, Proposition 10.12; Nicolaescu, Lectures
on the Geometry of Manifolds, Definition 7.5.10; Lurie, Higher Topos Theory, arXiv:math/0608040.
Catalogue: nt-def-sheafification. -/
def IsSheafification {P Q : Cᵒᵖ ⥤ A} (η : P ⟶ Q) : Prop :=
  Presheaf.IsSheaf J Q ∧ J.W η

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry.Scheme

/-- An *étale neighbourhood* of a point `x` of a scheme `X`: an étale morphism `U → X` (an object
of `X.Etale`) together with a point `u ∈ U` mapping to `x`.
Original citation: Milne, Lectures on Étale Cohomology, p. 12.
See more: Stacks Project, Tag 02LE; Kindler, Rülling, Introductory course on ℓ-adic sheaves and their
ramification theory on curves, arXiv:1409.6899.
Catalogue: nt-def-tale-neighbourhood. -/
structure EtaleNeighborhood (X : Scheme.{u}) (x : X) where
  /-- The étale `X`-scheme `U → X`. -/
  U : X.Etale
  /-- The point `u ∈ U`. -/
  pt : U.left
  /-- The point `u` maps to `x`. -/
  hom_pt : U.hom pt = x

namespace GeometricPoint

variable {X : Scheme.{u}}

/-- The category of *étale neighbourhoods* of a geometric point `x̄ : Spec Ω → X`. An object is an
étale morphism `U → X` together with a geometric point `ū : Spec Ω → U` over `x̄`, that is, an
`X`-morphism `Over.mk x̄ ⟶ U`. A morphism `(U, ū) ⟶ (V, v̄)` is an `X`-morphism `U → V` sending
`ū` to `v̄`. This is the category of elements of the fibre functor of
`Scheme.pointSmallEtale x̄.hom`.
Original citation: Milne, Lectures on Étale Cohomology, p. 36.
See more: Stacks Project, Tag 03PO; Kindler, Rülling, Introductory course on ℓ-adic sheaves and their
ramification theory on curves, arXiv:1409.6899; Anschütz, Lecture notes on étale cohomology, Remark
10.11.
Catalogue: nt-def-tale-neighbourhood-2. -/
abbrev EtaleNeighborhood (x : X.GeometricPoint) : Type (u + 1) :=
  (Etale.forget X ⋙ coyoneda.obj (op (Over.mk x.hom))).Elements

end GeometricPoint

end AlgebraicGeometry.Scheme
