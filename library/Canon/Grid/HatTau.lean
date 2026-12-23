/-
The grid τ-invariant in the form of Manolescu, Ozsváth and Sarkar: the least filtration level of
the complex `C⁻(G) / U C⁻(G)` whose inclusion is non-zero on homology.
-/
import Canon.Grid.Complex
import Canon.Homology.Filtration
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The grid τ-invariant through the complex `Ĉ(G)`

Let `G` be a grid diagram of a knot, with grid complex `C⁻(G)` over the polynomial ring
`F[U_1, …, U_n]`, `F` the field with two elements.  Setting one variable `U_i` to zero gives the
complex `Ĉ(G) = C⁻(G) / U_i C⁻(G)`, filtered by the images `F̂(G, m)` of the levels of the
Alexander filtration.  The homology of `Ĉ(G)` is `F`, and the grid `τ`-invariant is the least
`m` such that the map from the homology of `F̂(G, m)` to the homology of `Ĉ(G)` is non-zero.

## Main definitions

* `Grid.Diagram.IsHatTau.differential G i`: the differential of `Ĉ(G)`.
* `Grid.Diagram.IsHatTau.level G i m`: the subcomplex `F̂(G, m)` of `Ĉ(G)`.
* `Grid.Diagram.IsHatTau.atColumn G i m`: the integer `m` is the least level of `Ĉ(G)`, taken
  with the variable of the column `i`, whose map to the homology of `Ĉ(G)` is non-zero.
* `Grid.Diagram.IsHatTau G m`: the integer `m` is the grid `τ`-invariant of `G`, taken with the
  variable of the first column.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The submodule `U_i C⁻(G)` of the grid complex over the field with two elements: the
multiples of the variable of the column `i`. -/
noncomputable def IsHatTau.varMultiples (n : ℕ) (i : Fin n) :
    Submodule (MvPolynomial (Fin n) (ZMod 2))
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2))
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (MvPolynomial.X i))

/-- The differential of the complex `Ĉ(G) = C⁻(G) / U_i C⁻(G)`: the map induced on the quotient
by the differential of the grid complex over the field with two elements, which counts all
empty rectangles, whether or not they contain an `X`, with the variables of the `O`'s they
contain.  On the classes of the elements `U^a x`, with `x` a grid state and `a` a family of
exponents that vanishes at `i`, it counts the empty rectangles that do not contain the `O` of
the column `i`. -/
noncomputable def IsHatTau.differential (G : Diagram n) (i : Fin n) :
    ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) →ₗ[
      MvPolynomial (Fin n) (ZMod 2)]
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :=
  (IsHatTau.varMultiples n i).mapQ (IsHatTau.varMultiples n i)
    (G.differential (ZMod 2) fun _ => 1) (by
    rintro _ ⟨c, rfl⟩
    exact ⟨G.differential (ZMod 2) (fun _ => 1) c, by simp⟩)

/-- The subcomplex `F̂(G, m)` of `Ĉ(G) = C⁻(G) / U_i C⁻(G)`: the image of the level `m` of the
Alexander filtration of the grid complex.  For a diagram of a knot it is spanned by the classes
of the elements `U^a x`, with `x` a grid state and `a` a family of exponents that vanishes at
`i`, such that the Alexander grading of `x` minus the sum of the exponents is at most `m`. -/
noncomputable def IsHatTau.level (G : Diagram n) (i : Fin n) (m : ℤ) :
    Submodule (MvPolynomial (Fin n) (ZMod 2))
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :=
  (G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ)).map (IsHatTau.varMultiples n i).mkQ

/-- The integer `m` is the least integer `k` such that the map from the homology of the
subcomplex `F̂(G, k)` to the homology of `Ĉ(G) = C⁻(G) / U_i C⁻(G)` induced by the inclusion is
non-zero, that is, such that some cycle of `F̂(G, k)` is not a boundary of `Ĉ(G)`.  Here the
variable `U_i` of any column `i` is set to zero. -/
def IsHatTau.atColumn (G : Diagram n) (i : Fin n) (m : ℤ) : Prop :=
  IsLeast {k : ℤ | FilteredComplex.inducedFiltration (IsHatTau.differential G i)
    (IsHatTau.level G i) k ≠ ⊥} m

/-- The integer `m` is the grid `τ`-invariant of the grid diagram `G`: the grid number is not
zero and, with the variable `U` of the first column set to zero, `m` is the least integer `k`
such that the map from the homology of the subcomplex `F̂(G, k)` to the homology of
`Ĉ(G) = C⁻(G) / U C⁻(G)` induced by the inclusion is non-zero.  The differential counts all
empty rectangles; the `X`'s of the diagram enter only through the Alexander filtration.

See more: manolescu-ozsvath-sarkar-combinatorial p.18
Convention: coefficients in ZMod 2, all signs 1; the white dots are numbered by their columns, so the source's first white dot is the O of column 0; a relation: a least such integer is part of the claim, and a grid with no column has none; for a link the level k bounds the Alexander grading of every component. -/
def IsHatTau (G : Diagram n) (m : ℤ) : Prop :=
  ∃ h : 0 < n, IsHatTau.atColumn G ⟨0, h⟩ m

end Diagram

end Grid
