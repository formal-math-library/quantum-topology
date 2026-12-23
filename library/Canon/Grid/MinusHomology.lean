/-
The minus version of grid homology as a module over the polynomial ring, with its bigrading.
-/
import Canon.Grid.Homology
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The minus version of grid homology as a module

Let `G` be a grid diagram of grid number `n` and `k` a commutative ring.  The associated graded
object `CL⁻(G)` of the grid complex for the Alexander filtration is the free module over
`k[U_0, …, U_(n-1)]` on the grid states, that is, `Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k`,
with the differential that counts the empty rectangles containing no `X`.  Its homology `HL⁻(G)`
is a module over the polynomial ring, and it is the direct sum of its summands of each Maslov
grading and Alexander multi-grading.

## Main definitions

* `Grid.BigradedHomology`: a module with the subgroups of its elements of each bidegree.
* `Grid.Diagram.gradedDifferential`: the signed count of rectangles of `CL⁻(G)`.
* `Grid.Diagram.minusDifferential`: the differential of `CL⁻(G)`.
* `Grid.Diagram.minusHomology`: the bigraded module `HL⁻(G)`.
* `Grid.Diagram.minusHomologyPiece`: the summand `HL⁻_d(G, s)`, a subgroup of `HL⁻(G)`.
-/

universe u v w

namespace Grid

/-- A module together with the subgroups of its elements of each Maslov grading `d : ℤ` and
Alexander multi-grading `s : ι → ℚ`. -/
def BigradedHomology (R : Type u) [Ring R] (ι : Type w) : Type (max u (v + 1) w) :=
  (M : ModuleCat.{v} R) × (ℤ → (ι → ℚ) → AddSubgroup M)

/-- The module that underlies a bigraded module. -/
abbrev BigradedHomology.toModule {R : Type u} [Ring R] {ι : Type w}
    (M : BigradedHomology.{u, v, w} R ι) : ModuleCat.{v} R :=
  M.1

/-- The subgroup of the elements of Maslov grading `d` and Alexander multi-grading `s`. -/
abbrev BigradedHomology.piece {R : Type u} [Ring R] {ι : Type w}
    (M : BigradedHomology.{u, v, w} R ι) (d : ℤ) (s : ι → ℚ) : AddSubgroup M.toModule :=
  M.2 d s

instance {R : Type u} [Ring R] {ι : Type w} : CoeSort (BigradedHomology.{u, v, w} R ι) (Type v) :=
  ⟨fun M => M.toModule⟩

/-- The homology of an endomorphism `d` of a module: the kernel of `d` modulo the elements of the
kernel that lie in the range of `d`. -/
abbrev endHomology {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (d : V →ₗ[R] V) :
    Type _ :=
  ↥(LinearMap.ker d) ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

/-- The subgroup of the homology of an endomorphism `d` formed by the classes of the cycles that
lie in a subgroup `P` of the module. -/
def endHomologyClasses {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (d : V →ₗ[R] V)
    (P : AddSubgroup V) : AddSubgroup (endHomology d) :=
  (P.comap (LinearMap.ker d).subtype.toAddMonoidHom).map
    ((LinearMap.range d).comap (LinearMap.ker d).subtype).mkQ.toAddMonoidHom

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The signed count of rectangles of the associated graded object `CL⁻(G)` of the grid complex:
the linear map over the polynomial ring sending a grid state `x` to the sum, over the empty
rectangles `r` starting at `x` that contain no `X`, of `S r` times the product of the variables
`U_i` of the `O`s contained in `r` times the grid state at which `r` ends. -/
noncomputable def gradedDifferential (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = x ∧ ∀ i, r.rect.chain (i, G.X i) = 0),
      Finsupp.single r.tgt
        ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
            (r.rect.chain (i, G.O i)).toNat)

/-- The differential of the associated graded object `CL⁻(G)` of the grid complex, with
coefficients in `k` and signs `S`: the signed count of rectangles `G.gradedDifferential k S` when
`2 = 0` in `k` or `S` is the sign function of a sign assignment, and the zero map for any other
signs. -/
noncomputable def minusDifferential (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  open Classical in if IsSignFunction k S then G.gradedDifferential k S else 0

/-- The span over `k` of the generators `U^m x` of `CL⁻(G)` of Maslov grading `d` and Alexander
multi-grading `s`. -/
noncomputable def bigradedPiece (k : Type*) [CommRing k] (d : ℤ) (s : G.Component → ℚ) :
    Submodule k (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  Submodule.span k
    {c | ∃ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
      G.generatorDegree (x, fun i => m i) = (d, s) ∧
        c = Finsupp.single x (MvPolynomial.monomial m 1)}

/-- The minus version `HL⁻(G)` of grid homology, with coefficients in `k` and signs `S`: the
homology of the associated graded object `CL⁻(G)` of the grid complex, with its gradings.  The
module consists of the cycles of the differential modulo its boundaries.  The differential
counts, with the sign `S r` and the variables of the `O`s that they contain, the empty rectangles
`r` that contain no `X`; the signs `S` are those of a sign assignment, and when `2 = 0` in `k`,
as in the field with two elements, they play no role and may be arbitrary.  The module is over
the polynomial ring `k[U_0, …, U_(n-1)]`, the variable `U_i` being the one of the `O` of column
`i`.  The elements of Maslov grading `d` and Alexander multi-grading `s` are the classes of the
cycles that are combinations, with coefficients in `k`, of the generators `U^m x` of bidegree
`(d, s)`.

For signs that are not those of a sign assignment, over a ring in which `2 ≠ 0`, the signed count
of rectangles need not square to zero; there the differential is taken to be zero.

See more: most-combinatorial-link-floer p.47
See more: most-combinatorial-link-floer p.3
See more: most-combinatorial-link-floer p.26
Convention: the module is over the ring in all `n` variables, as the source's complex; `markedMinusHomology` restricts it to the `ℓ` of p.47; `k` is any commutative ring; `S` counts if `2 = 0` in `k` (𝔽₂) or it is a sign assignment (ℤ); for any other `S`, outside the source's domain, the differential is zero. -/
noncomputable def minusHomology (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    BigradedHomology (MvPolynomial (Fin n) k) G.Component :=
  ⟨ModuleCat.of (MvPolynomial (Fin n) k) (endHomology (G.minusDifferential k S)),
    fun d s =>
      endHomologyClasses (G.minusDifferential k S) (G.bigradedPiece k d s).toAddSubgroup⟩

/-- The summand `HL⁻_d(G, s)` of the minus version of grid homology in Maslov grading `d` and
Alexander multi-grading `s`: the subgroup of `HL⁻(G)` of the classes of the cycles that are
combinations, with coefficients in `k`, of generators `U^m x` of bidegree `(d, s)`.

See more: most-combinatorial-link-floer p.11
See more: most-combinatorial-link-floer p.4 -/
noncomputable def minusHomologyPiece (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (d : ℤ)
    (s : G.Component → ℚ) : AddSubgroup (G.minusHomology k S) :=
  (G.minusHomology k S).piece d s

end Diagram

end Grid
