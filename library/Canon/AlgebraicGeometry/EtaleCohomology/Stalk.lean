import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.FieldTheory.IsSepClosed

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- A *geometric point* of a scheme `X`: a separably closed field `Ω` together with a morphism
of schemes `x̄ : Spec Ω → X`. The field lives in the universe of `X`; its image point in `X` is
written `x̄.hom default`.
Original citation: Poonen, Rational Points on Varieties, p. 78.
See more: Anschütz, Lecture notes on étale cohomology, Example 10.5 (2); Ducros, Étale cohomology of
schemes and analytic spaces, arXiv:1101.0683.
Original citation: Milne, Lectures on Étale Cohomology, p. 36.
See more: Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683, §4, subsection
'The fundamental group of a scheme'.
Original citation: Milne, Lectures on Étale Cohomology, p. 26.
See more: Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683, §4, subsection
'The fundamental group of a scheme'.
Catalogue: nt-def-geometric-point-of-a-scheme. -/
structure GeometricPoint (X : Scheme.{u}) : Type (u + 1) where
  /-- The separably closed field `Ω` of the geometric point. -/
  field : Type u
  /-- The field structure on `Ω`. -/
  [instField : Field field]
  /-- `Ω` is separably closed. -/
  [isSepClosed : IsSepClosed field]
  /-- The morphism `Spec Ω → X`. -/
  hom : Spec (.of field) ⟶ X

attribute [instance] GeometricPoint.instField GeometricPoint.isSepClosed

namespace GeometricPoint

variable {X Y : Scheme.{u}}

/-- The image `f(x̄) = f ∘ x̄ : Spec Ω → Y` of a geometric point `x̄ : Spec Ω → X` under a
morphism of schemes `f : X ⟶ Y`. It has the same field `Ω`. The notion's defining passages
(Poonen p. 78, Milne) do not state this operation.
Original citation: Milne, Lectures on Étale Cohomology, §8.
See more: Achinger, Fundamental groups in algebraic geometry, Definition 4.5.2; Kindler and Rülling,
Introductory course on ℓ-adic sheaves and their ramification theory on curves, arXiv:1409.6899.
Original citation: Milne, Lectures on Étale Cohomology, Remark 8.9.
See more: Stacks Project, Tag 03PN.
Catalogue: nt-def-geometric-point-of-a-scheme. -/
noncomputable def map (f : X ⟶ Y) (x : X.GeometricPoint) : Y.GeometricPoint where
  field := x.field
  hom := x.hom ≫ f

end GeometricPoint

end AlgebraicGeometry.Scheme
