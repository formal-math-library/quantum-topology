/-
Flat `ℂˣ`-bundles trivialised at the base points of a punctured surface, after Blanchet,
Costantino, Geer and Patureau-Mirand.
-/
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Bordism.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Flat `ℂˣ`-bundles trivialised at the base points

The surfaces of the field theories of Blanchet, Costantino, Geer and Patureau-Mirand are closed
oriented surfaces whose connected components are ordered and carry a base point each, with
finitely many points `p₁, …, p_k` other than the base points, and a class `ω` of the first
cohomology of the complement of these points relative to the base points, with coefficients in
`ℂ / 2ℤ`.  As every component contains one base point, the relative group is the first cohomology
of the complement.  The group `ℂ / 2ℤ` is isomorphic to `ℂˣ`, and the value of `ω` on a loop is
read as the holonomy along the loop of a flat `ℂˣ`-bundle on the complement of the points; the
class `ω` is then called a flat `ℂˣ`-bundle trivialised at the base points.

## Main definitions

* `CGP.FlatBundle S base P`: the flat `ℂˣ`-bundles trivialised at the base points `base` on the
  complement of the finite set `P` in the closed oriented surface `S`.
-/

open AlgebraicTopology BordismB

namespace CGP

/-- A **flat `ℂˣ`-bundle trivialised at the base points** on the complement of the set `P` in
the closed oriented surface `S` with the base points `base i`, for `i < n`: a class `toClass` of
the first cohomology of the complement of `P` relative to the set of base points, with
coefficients in `ℂ / 2ℤ`.  The surface and the points are those of a decorated surface:

* every connected component of `S` contains exactly one base point, so that the base points, in
  their order, order the components;
* the set `P` of removed points is finite, and no base point is removed.

The value of the class on a loop of the complement of `P` is an element of `ℂ / 2ℤ`, the
holonomy of the bundle along the loop once `ℂ / 2ℤ` is identified with `ℂˣ`.

See more: bcgp-non-semisimple-tqft p.10
Convention: the bundle is recorded by its class alone, which is what the source gives this name; the identification of `ℂ / 2ℤ` with `ℂˣ`, which the source does not specify, is no part of the data: with `a ↦ exp(π i a)` the value of the class on a loop becomes the holonomy. -/
@[ext]
structure FlatBundle (S : ClosedOrientedManifold 2) {n : ℕ} (base : Fin n → S.carrier)
    (P : Set S.carrier) where
  /-- The class of the bundle. -/
  toClass : relativeCohomology ℤ ↥Pᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' Set.range base) 1
  /-- Every connected component of the surface contains exactly one base point. -/
  existsUnique_base : ∀ x : S.carrier, ∃! i, base i ∈ connectedComponent x
  /-- No base point is removed. -/
  base_notMem : ∀ i, base i ∉ P
  /-- Finitely many points are removed. -/
  finite : P.Finite

end CGP
