/-
The τ-invariant of a knot through grid diagrams, with integer coefficients and a sign assignment:
the least level of the Alexander filtration of `Ĉ(G)` whose inclusion is non-zero on homology.
-/
import Canon.Grid.Complex
import Canon.Grid.SignAssignment
import Canon.Homology.Filtration
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The `τ`-invariant of a grid diagram with signs

Let `G` be a grid diagram, `S` a sign assignment for its empty rectangles and `C⁻(G)` the grid
complex with the differential of `S`, over the polynomial ring `k[U_1, …, U_n]` with
coefficients in a commutative ring `k`, such as the integers.  Setting the variable `U_i` of one
`O` to zero gives the complex `Ĉ(G) = C⁻(G) / U_i C⁻(G)`, filtered by the images `F_m(Ĉ(G))` of
the levels of the Alexander filtration.  The `τ`-invariant is the least `m` such that the map
from the homology of `F_m(Ĉ(G))` to the homology of `Ĉ(G)` is non-zero.

## Main definitions

* `Grid.Diagram.IsTauInvariant.hatDifferential G k S i`: the differential of `Ĉ(G)`.
* `Grid.Diagram.IsTauInvariant.hatLevel G k i m`: the subcomplex `F_m(Ĉ(G))` of `Ĉ(G)`.
* `Grid.Diagram.IsTauInvariant G k S i m`: the integer `m` is the `τ`-invariant of `G`, taken
  with coefficients in `k`, the sign assignment `S` and the variable of the column `i`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The submodule `U_i C⁻(G)` of the grid complex over `k[U_1, …, U_n]`: the multiples of the
variable of the `O` of the column `i`. -/
noncomputable def IsTauInvariant.variableMultiples (k : Type*) [CommRing k] (n : ℕ) (i : Fin n) :
    Submodule (MvPolynomial (Fin n) k) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) k)
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) (MvPolynomial.X i))

/-- The differential of the complex `Ĉ(G) = C⁻(G) / U_i C⁻(G)` with coefficients in `k`: the map
induced on the quotient by the differential of the grid complex for the sign assignment `S`,
which counts all empty rectangles, whether or not they contain an `X`, with their signs and with
the variables of the `O`s they contain. -/
noncomputable def IsTauInvariant.hatDifferential (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) :
    ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ⧸ IsTauInvariant.variableMultiples k n i) →ₗ[
      MvPolynomial (Fin n) k]
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ⧸ IsTauInvariant.variableMultiples k n i) :=
  (IsTauInvariant.variableMultiples k n i).mapQ (IsTauInvariant.variableMultiples k n i)
    (G.gridDifferential k S.sign) (by
    rintro _ ⟨c, rfl⟩
    exact ⟨G.gridDifferential k S.sign c, by simp⟩)

/-- The subcomplex `F_m(Ĉ(G))` of `Ĉ(G) = C⁻(G) / U_i C⁻(G)`: the image of the level `m` of the
Alexander filtration of the grid complex, the level of every component of the link being at
most `m`. -/
noncomputable def IsTauInvariant.hatLevel (G : Diagram n) (k : Type*) [CommRing k] (i : Fin n)
    (m : ℤ) :
    Submodule (MvPolynomial (Fin n) k)
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ⧸ IsTauInvariant.variableMultiples k n i) :=
  (G.alexanderFiltration k fun _ => (m : ℚ)).map (IsTauInvariant.variableMultiples k n i).mkQ

/-- The integer `m` is the `τ`-invariant read off from the grid diagram `G` with coefficients in
the commutative ring `k`, the sign assignment `S` and the `O` of the column `i`: it is the least
integer `j` such that the map from the homology of the subcomplex `F_j(Ĉ(G))` to the homology of
`Ĉ(G) = C⁻(G) / U_i C⁻(G)` induced by the inclusion is non-zero, that is, such that some cycle
of `F_j(Ĉ(G))` is not a boundary of `Ĉ(G)`.  Here `C⁻(G)` is the grid complex over
`k[U_1, …, U_n]` with the differential of `S`, and `U_i` is the variable set to zero.

For `k = ℤ` and a grid diagram `G` of a knot `K`, the source calls this integer `τ(K)`.

See more: most-combinatorial-link-floer p.48
See more: most-combinatorial-link-floer p.47
See more: most-combinatorial-link-floer p.48
Convention: a relation between the diagram with its choices and the integer: a least such integer is part of the claim; `k` is any commutative ring (the source: the integers), `G` any grid diagram (the source: one of a knot); for a link the level bounds the Alexander grading of every component. -/
def IsTauInvariant (G : Diagram n) (k : Type*) [CommRing k] (S : SignAssignment n) (i : Fin n)
    (m : ℤ) : Prop :=
  IsLeast {j : ℤ | FilteredComplex.inducedFiltration (IsTauInvariant.hatDifferential G k S i)
    (IsTauInvariant.hatLevel G k i) j ≠ ⊥} m

end Diagram

end Grid
