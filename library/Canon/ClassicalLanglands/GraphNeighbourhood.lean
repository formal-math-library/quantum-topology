import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The set-theoretic neighbourhood of a tuple of moving points

A family `x i : S ⟶ X` of `S`-points of a scheme has the union of its graphs as a subset of
`X ×ₖ S`. A point of the formal completion of `X ×ₖ S` along that subset is a map to `X ×ₖ S` whose
image lies in it. We phrase this condition on residue-field points, so that it refers to no
base and no fibre product.
-/

universe u v

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands

variable {X S T : Scheme.{u}} {ι : Type v}

/-- A point `(g, y)` of `X × S` with values in `T` lies set-theoretically in the union of the
graphs of the `x i`: at each point of `T`, with values in its residue field, `y` agrees with one
of the `x i ∘ g`. For `X` separated these are the `T`-points of the formal completion along the
union of the graphs.

See more: zhu-intro-affine-grassmannians p.38 -/
def LiesInGraphs (x : ι → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) : Prop :=
  ∀ t : T, ∃ i, T.fromSpecResidueField t ≫ y = T.fromSpecResidueField t ≫ g ≫ x i

/-- A point `(g, y)` of `X × S` with values in `T` lies off the union of the graphs of the `x i`.

See more: zhu-intro-affine-grassmannians p.38 -/
def LiesOffGraphs (x : ι → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) : Prop :=
  ∀ (t : T) (i : ι), T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ g ≫ x i

end ClassicalLanglands
