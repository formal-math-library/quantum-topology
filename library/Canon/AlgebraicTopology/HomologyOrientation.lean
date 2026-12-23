import Canon.Topology.CWComplex.Classical.Finite
import Canon.AlgebraicTopology.Homology.BorelMoore
import Mathlib.LinearAlgebra.Orientation

open Set DirectSum

namespace Topology

/-- A *homology orientation* of a finite CW-pair `(X, Y)`: an orientation of the real vector
space `V = H_∗(X, Y; ℝ) = ⨁_{i ≥ 0} H_i(X, Y; ℝ)`, that is, an element of Mathlib's
`Orientation ℝ V (Fin (Module.finrank ℝ V))`.

* `V` is the direct sum over `i : ℕ` of singular relative homology with real coefficients,
  `TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i`, following §3.1, pdf p. 11; each
  summand is the carrier of a `ModuleCat ℝ` object.
* The CW binders carry the printed regime ⸤finite CW-pair⸥: `[FiniteCWSpace X]` types the
  subcomplex `Y`, and the body reads the pair only through the carrier `(Y : Set X)`. The binder
  `[Module.Finite ℝ V]` is what the print's ⸤finite⸥ gives: it holds for every finite CW-pair,
  and with it `Module.finrank ℝ V` is the dimension of `V`.
* The type does not depend on the CW data chosen: two cell structures on `X` and two subcomplexes
  with the same carrier give the same type.
* The zero space is on the domain: when `V = 0` there are two orientations, and the empty basis
  gives `positiveOrientation` by Mathlib's convention (`Module.Basis.orientation_isEmpty`).
* The opposite orientation `−ω` is Mathlib's `Neg` on `Orientation` (on `Module.Ray`).
* The absolute case is `Y` the empty subcomplex.
* `X : Type`, universe `0`, since the coefficients `ℝ` fix the universe of
  `TopCat.relativeHomology`.

See more: turaev-surgery-formula-torsions-sw, §3.1 Homology orientations, unnumbered definition,
pdf p. 11 (printed p. 11).
Catalogue: qt-def-homology-orientation-of-a-finite-cw-space. -/
abbrev HomologyOrientation (X : Type) [TopologicalSpace X] [FiniteCWSpace X]
    (Y : RelCWComplex.Subcomplex (univ : Set X))
    [Module.Finite ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)] :
    Type :=
  Orientation ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)
    (Fin (Module.finrank ℝ (⨁ i : ℕ, TopCat.relativeHomology ℝ (TopCat.of X) (Y : Set X) i)))

end Topology
