/-
The minus version of grid homology as a module over the polynomial ring in the variables of
chosen `O`s.
-/
import Canon.Grid.MinusHomology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The minus version of grid homology over the variables of chosen `O`s

Let `G` be a grid diagram of grid number `n` of a link with `l` components.  Its minus grid
homology `HL⁻(G)` is a module over the polynomial ring in `n` variables, one for each `O`.  Two
diagrams of one link have different grid numbers in general, so their homology modules are
compared over a ring that does not depend on the diagram: one `O` is chosen on every component,
and `HL⁻(G)` is regarded as a module over the polynomial ring in the `l` variables of the chosen
`O`s.

## Main definitions

* `Grid.Diagram.markedMinusHomology G k S marked`: the module `HL⁻(G)` over the polynomial ring
  `k[U_0, …, U_(l-1)]`, the variable `U_i` acting as the variable of the `O` of the column
  `marked i`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The minus version `HL⁻(G)` of grid homology regarded as a module over the polynomial ring
`k[U_0, …, U_(l-1)]` in the variables of `l` chosen `O`s of the grid diagram `G`.  Its elements
and their sums are those of `G.minusHomology k S`, the homology module over the polynomial ring
with one variable for every `O`; only the ring of scalars changes.  A polynomial in the `l`
variables acts through the homomorphism of polynomial rings that sends the variable number `i`
to the variable of the `O` of the column `marked i`.

In the source the `O`s are numbered so that the first `l` of them lie on the `l` different
components of the link, and the homology is taken as a module over the polynomial ring in the
variables of these `l` markings.

See more: most-combinatorial-link-floer p.47
See more: most-combinatorial-link-floer p.4
Convention: the `O`s are named by their columns, and the chosen ones are those of the columns `marked 0`, …, `marked (l - 1)`, in this order; any number of columns in any position may be chosen, the source's case being one column on each component of the link; coefficients and signs are those of `Grid.Diagram.minusHomology`. -/
noncomputable def markedMinusHomology (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) {l : ℕ}
    (marked : Fin l → Fin n) : ModuleCat (MvPolynomial (Fin l) k) :=
  (ModuleCat.restrictScalars (MvPolynomial.rename (R := k) marked).toRingHom).obj
    (G.minusHomology k S).toModule

end Diagram

end Grid
