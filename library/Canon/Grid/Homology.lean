/-
Bigraded homology of the associated graded grid complexes: minus, hat and tilde versions.
-/
import Canon.Grid.Grading
import Canon.Grid.Rect
import Canon.Grid.SignAssignment
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Grid homology in one bidegree

Let `G` be a grid diagram of size `n` and `k` a commutative ring.  The free `k`-module on the
pairs `(x, m)`, with `x` a grid state and `m : Fin n → ℕ` an exponent vector, is the free module
on the grid states over the polynomial ring `k[U_0, …, U_(n-1)]`: the pair `(x, m)` stands for
`U^m x`, where `U_i` is the variable of the `O` in column `i`.

The associated graded object of the grid complex for the Alexander filtration keeps, in the
differential, only the empty rectangles that contain no `X`.  Setting some of the variables `U_i`
equal to zero keeps the pairs `(x, m)` whose exponents vanish on these variables, and only the
rectangles that contain none of the corresponding `O`s.

The rectangles are counted with signs.  Over a ring in which `2 = 0`, such as the field with two
elements, the signs play no role; over any other ring they are those of a sign assignment, and the
signed count squares to zero.

## Main definitions

* `Grid.Diagram.generatorDegree`: the Maslov grading and the Alexander multi-grading of `U^m x`.
* `Grid.Diagram.blockedBoundary`: the signed count of rectangles of the associated graded complex
  in which the variables of a set `Z` of columns are set to zero.
* `Grid.Diagram.gridBoundary`: the differential of this complex.
* `Grid.Diagram.gridHomology`: its homology in one bidegree.
-/

namespace Grid

variable {n : ℕ}

/-- For an endomorphism `d` of a module and two submodules `A`, `B`: the elements of `A` killed by
`d`, modulo those of them that are images under `d` of elements of `B`. -/
abbrev cyclesModBoundaries {k V : Type*} [Ring k] [AddCommGroup V] [Module k V] (d : V →ₗ[k] V)
    (A B : Submodule k V) : Type _ :=
  ↥(LinearMap.ker d ⊓ A) ⧸ (B.map d).comap (LinearMap.ker d ⊓ A).subtype

/-- A function `S` giving a sign to every empty rectangle can serve as the signs of the grid
complex with coefficients in `k` when `2 = 0` in `k`, where the signs play no role, or when `S`
is the sign function of a sign assignment. -/
def IsSignFunction (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) : Prop :=
  (2 : k) = 0 ∨ ∃ T : SignAssignment n, T.sign = S

namespace Diagram

variable (G : Diagram n)

/-- The exponents contributed by a rectangle: `G.rectExponent r i` is `1` when the `O` of
column `i` lies in the rectangle `r`, and `0` otherwise.  It is the exponent vector of the
monomial `U_0^(O_0(r)) ⋯ U_(n-1)^(O_(n-1)(r))`. -/
def rectExponent (r : RectB n) : Fin n → ℕ :=
  fun i => (r.chain (i, G.O i)).toNat

/-- The bidegree of the generator `U^m x`, given as the pair `g = (x, m)`: its Maslov grading
`M(x) - 2 ∑ i, m i` and its Alexander multi-grading, whose entry at the component `c` is
`A_c(x) - ∑ m i`, the sum over the columns `i` whose `O` lies on `c`. -/
def generatorDegree (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) : ℤ × (G.Component → ℚ) :=
  (G.maslov g.1 - 2 * ∑ i, (g.2 i : ℤ),
    fun c => G.alexander g.1 c - ∑ i ∈ G.columns c, (g.2 i : ℚ))

/-- The signed count of rectangles of the associated graded grid complex in which the variables
`U_i`, for `i` in the set `Z` of columns, are set to zero.  It is the `k`-linear endomorphism of
the free module on the pairs `(x, m)` sending `(x, m)` to the sum, over the empty rectangles `r`
starting at `x` that contain no `X` and no `O` of a column of `Z`, of `S r` times
`(r.tgt, m + O(r))`, where `O(r)` is the exponent vector `G.rectExponent r.rect` and the sign
`S r` is read in `k`. -/
noncomputable def blockedBoundary (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = g.1 ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i ∈ Z, r.rect.chain (i, G.O i) = 0),
      Finsupp.single (r.tgt, g.2 + G.rectExponent r.rect) (((S r : ℤ) : k))

/-- The differential of the associated graded grid complex in which the variables `U_i`, for `i`
in the set `Z` of columns, are set to zero, with coefficients in `k` and signs `S`: the signed
count of rectangles `G.blockedBoundary k S Z` when `2 = 0` in `k` or `S` is the sign function of
a sign assignment, and the zero map for any other signs. -/
noncomputable def gridBoundary (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  open Classical in if IsSignFunction k S then G.blockedBoundary k S Z else 0

/-- The span of the generators `U^m x` of bidegree `(d, s)` in which no variable `U_i` with `i`
in `Z` occurs. -/
def gradedPiece (k : Type*) [CommRing k] (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    Submodule k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.supported k k
    {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)}

/-- Grid homology of the grid diagram `G` in Maslov grading `d` and Alexander multi-grading `s`,
with coefficients in `k` and signs `S`, after setting the variables `U_i` with `i` in `Z` to
zero: the homology of the associated graded object, for the Alexander filtration, of the grid
complex modulo these variables.  The complex has the generators `U^m x` with `x` a grid state
and `m` an exponent vector vanishing on `Z`; its differential counts, with the sign `S r` and
the factor `U^(O(r))`, the empty rectangles `r` that contain no `X` and no `O` of a column of
`Z`.  The group is the cycles of bidegree `(d, s)` modulo the boundaries of the elements of
bidegree `(d + 1, s)`.

* `Z = ∅` gives the summand `HL⁻_d(G, s)` of the minus version.
* `Z` consisting of one `O`-column on each component gives the summand of the hat version.
* `Z = Finset.univ` gives the summand of the tilde version.

See more: most-combinatorial-link-floer p.11
See more: most-combinatorial-link-floer p.10
See more: most-combinatorial-link-floer p.26
Convention: `k` is any commutative ring and `Z` any set of columns; the signs `S` count when `2 = 0` in `k`, as in the source's field with two elements, or when `S` comes from a sign assignment, as over the source's integers; for other `S`, outside the source's domain, the differential is zero. -/
noncomputable def gridHomology (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) : ModuleCat k :=
  ModuleCat.of k (cyclesModBoundaries (G.gridBoundary k S Z) (G.gradedPiece k Z d s)
    (G.gradedPiece k Z (d + 1) s))

end Diagram

end Grid
