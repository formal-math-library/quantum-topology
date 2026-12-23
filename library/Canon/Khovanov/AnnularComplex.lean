/-
The annular grading of the Khovanov complex of an annular diagram and its filtration.
-/
import Canon.Diagram.AnnularCode
import Canon.Khovanov.Homology
import Canon.Khovanov.SignAssignment
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# The annular grading

The generators of the Khovanov complex of a diagram on the annulus carry a third grading `k`,
which counts the labels on the essential circles.  The Khovanov differential does not raise it;
so the complex is filtered, and the differential has homogeneous components.

## Main definitions

* `KhovanovB.kDegree`: the annular grading of a generator.
* `KhovanovB.annularFiltration`: the subgroups of the generators of grading at most `p`.
* `KhovanovB.signedDifferential`: the Khovanov differential of a sign assignment of the cube.
* `KhovanovB.kComponent`, `KhovanovB.annularDifferential`: homogeneous components in `k`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The annular grading `k` of a generator: the number of essential circles labelled `v₊` minus
the number of essential circles labelled `v₋`; trivial circles do not count.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.11
Convention: the source fixes k up to an overall shift; here an essential circle counts ±1 by its label, so that k is the weight in the tensor product of the two-dimensional representations; the label `false` stands for v₊. -/
def kDegree (A : AnnularPD) (x : EnhancedState A.toPD) : ℤ :=
  ((Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false).card : ℤ) -
    ((Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = true).card : ℤ)

/-- The annular filtration of the Khovanov complex: `annularFiltration R A p` is the submodule
spanned by the generators of annular grading at most `p`.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.9
Convention: the filtration is increasing; coefficients in a commutative ring, the chains being the functions on the generators. -/
def annularFiltration (R : Type u) [CommRing R] (A : AnnularPD) (p : ℤ) :
    Submodule R (EnhancedState A.toPD → R) :=
  Submodule.span R (Pi.basisFun R (EnhancedState A.toPD) '' {x | kDegree A x ≤ p})

/-- The Khovanov differential with the signs `σ` on the edges of the cube: the signed sum of the
multiplications on the edges that merge two circles and the comultiplications on the edges that
split one.

See more: lawson-lipshitz-sarkar-burnside p.8
See more: bar-natan-khovanov-2002 p.7
Convention: σ is the sign assignment s, as ±1; p. 7's signs are the case `edgeSign`, other assignments being the generalisation it allows; on other integer functions the same formula is a stated default; h = t = 0; an edge that neither merges nor splits gets zero, a case no link diagram has. -/
def signedDifferential (R : Type u) [CommRing R] (D : PD) (σ : D.State → D.Crossing → ℤ) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    ((∑ c : D.Crossing, σ x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : R))

/-- The component of `k`-degree `r` of the map of the cube of resolutions built from the structure
constants `m` and `Δ`: the matrix entries between generators whose annular gradings differ
by `r`. -/
def kComponent (R : Type u) [CommRing R] (m Δ : Bool → Bool → Bool → ℤ) (A : AnnularPD) (r : ℤ) :
    (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    if kDegree A y = kDegree A x + r then (cubeIncidence m Δ A.toPD x y : R) else 0)

/-- The sutured annular differential `∂₀`: the part of the Khovanov differential that preserves
the annular grading.  Since the Khovanov differential never raises `k`, this is the differential
of the associated graded complex of the annular filtration.  On a generator `S` it is the sum
over the crossings `v` of the partial derivatives with the signs `(-1) ^ t(S, v)`, where `t(S, v)`
is the number of negative markers at the crossings bigger than `v`, in the ordering below.

See more: glw-annular-khovanov-homology p.8
See more: aps-categorification-kauffman-bracket p.6
Convention: the order on crossings reverses their listing, so t(S,v) counts negative markers (1-smoothings) listed before v; + on a circle is v₋; the graded complex is the chains, a generator standing for its class in F_k/F_(k-1); an edge neither merging nor splitting gets 0, a case that planarity excludes. -/
def annularDifferential (R : Type u) [CommRing R] (A : AnnularPD) :
    (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R) :=
  kComponent R mulCoeff comulCoeff A 0

end KhovanovB
