/-
Sutured annular Khovanov homology and its three gradings.
-/
import Canon.Khovanov.AnnularComplex
import Canon.Khovanov.QuantumGrading

/-!
# Sutured annular Khovanov homology

The homology of the Khovanov chains with the part of the differential that keeps the annular
grading is graded by the homological, the quantum and the annular degree.

## Main definitions

* `KhovanovB.SKh R A`: sutured annular Khovanov homology, all gradings together.
* `KhovanovB.skhPiece R A o i j k`: its part of degree `(i, j, k)`.
* `KhovanovB.skhWeightPiece R A k`: its part of annular degree `k`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The sutured annular Khovanov homology `SKh(L) = ⨁ SKh^i(L; j, k)` of an annular diagram with
coefficients in `R`, as one module with all three gradings summed: the cycles of `∂₀` modulo its
boundaries.  As `∂₀` is homogeneous, it is the internal direct sum of its parts
`KhovanovB.skhPiece` of one tridegree.

See more: glw-annular-khovanov-homology p.9
Convention: the direct sum over tridegrees is taken as the homology of the total complex, which is the same module as `∂₀` is homogeneous; it is cycles modulo the boundaries that are cycles, which are all boundaries as `∂₀` squares to zero; the orientation enters only the gradings. -/
def SKh (R : Type u) [CommRing R] (A : AnnularPD) : Type u :=
  ↥(LinearMap.ker (annularDifferential R A)) ⧸
    (LinearMap.range (annularDifferential R A)).submoduleOf
      (LinearMap.ker (annularDifferential R A))
deriving AddCommGroup, Module R

/-- The class of a cycle in sutured annular Khovanov homology. -/
def SKh.class (R : Type u) [CommRing R] (A : AnnularPD) :
    ↥(LinearMap.ker (annularDifferential R A)) →ₗ[R] SKh R A :=
  Submodule.mkQ _

/-- The chains of homological degree `i`, quantum degree `j` and annular degree `k`: the
submodule spanned by the generators of this tridegree.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.9
Convention: i = r - n₋ and j = #v₊ - #v₋ + r + n₊ - 2 n₋ as in Khovanov's paper, k the annular grading; coefficients in any commutative ring. -/
def annularPiece (R : Type u) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation) (i j k : ℤ) :
    Submodule R (EnhancedState A.toPD → R) :=
  Submodule.span R (Pi.basisFun R (EnhancedState A.toPD) ''
    {x | x.homologicalDegree o = i ∧ x.quantumDegree o = j ∧ kDegree A x = k})

/-- The group `SKh^{i,j,k}` of an oriented annular diagram: the classes in sutured annular
Khovanov homology of the cycles of tridegree `(i, j, k)`.  Here `i = r - n₋` and
`j = #v₊ - #v₋ + r + n₊ - 2 n₋`, for `r` crossings with the 1-smoothing, and `k` is the annular
grading.  Since `∂₀` is homogeneous, this is also the homology at `(i, j, k)` of the trigraded
complex.

See more: glw-annular-khovanov-homology p.9
See more: aps-categorification-kauffman-bracket p.7
Convention: gradings as in Khovanov's paper with the annular grading k = #essential v₊ - #essential v₋; the part of a tridegree is given as a submodule of the homology of all degrees. -/
def skhPiece (R : Type u) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation) (i j k : ℤ) :
    Submodule R (SKh R A) :=
  ((annularPiece R A o i j k).submoduleOf (LinearMap.ker (annularDifferential R A))).map
    (SKh.class R A)

/-- The summand `SKh(L; k)` of annular degree `k`: the classes of the cycles that are combinations
of generators of annular grading `k`.

See more: glw-annular-khovanov-homology p.15 -/
def skhWeightPiece (R : Type u) [CommRing R] (A : AnnularPD) (k : ℤ) : Submodule R (SKh R A) :=
  ((Submodule.span R (Pi.basisFun R (EnhancedState A.toPD) ''
      {x | kDegree A x = k})).submoduleOf (LinearMap.ker (annularDifferential R A))).map
    (SKh.class R A)

end KhovanovB
