/-
The bounded derived category of equivariant coherent sheaves on a smooth variety.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentAbelian
import Canon.Lemmas.StatementNotions.EquivariantSheaf.BoundedCoherent
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The bounded derived category of equivariant coherent sheaves

On a smooth variety `X` with an action of `ℂˣ`, given by a stable affine cover, the equivariant
coherent sheaves form an abelian category.  Its bounded derived category is `D(X)`.

## Main definitions

* `FurtherTheory.EquivariantSheaf.BoundedDerived X`: the bounded derived category `D(X)`.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X]

instance : HasDerivedCategory.{1} (Coh X) := HasDerivedCategory.standard _

/-- The complexes of coherent sheaves with bounded cohomology. -/
abbrev bounded : ObjectProperty (DerivedCategory (Coh X)) := DerivedCategory.TStructure.t.bounded

/-- **The bounded derived category `D(X)`** of `ℂˣ`-equivariant coherent sheaves on a smooth variety
`X` with an action of `ℂˣ`: the complexes of coherent sheaves with bounded cohomology, up to
quasi-isomorphism.

See more: cautis-kamnitzer-knot-homology-derived p.9
Convention: wider than the page, where `X` is projective. -/
abbrev BoundedDerived : Type 1 := (bounded X).FullSubcategory

end FurtherTheory.EquivariantSheaf

end
