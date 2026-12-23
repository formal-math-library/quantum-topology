/-
The bigraded Khovanov cohomology of an oriented link diagram, as the cohomology of the
subcomplexes of the Khovanov complex of a fixed quantum grading.
-/
import Canon.Khovanov.Homology
import Canon.Khovanov.QuantumGrading

/-!
# Bigraded Khovanov cohomology

The Khovanov differential of a link diagram keeps the quantum grading, so that the chains of one
quantum grading `j`, in all cohomological degrees, form a subcomplex `C^{*,j}` of the Khovanov
complex.  The group `H^{i,j}` is the cohomology of this subcomplex in the cohomological degree
`i`.

## Main definitions

* `KhovanovB.homologicalGrading R D o i`: the chains of cohomological degree `i`.
* `KhovanovB.bigradedCochains R D o i j`: the chains of cohomological degree `i` and quantum
  degree `j`.
* `KhovanovB.bigradedCohomology D o i j`: the group `H^{i,j}(D)` of an oriented diagram, with
  integer coefficients.
-/

namespace KhovanovB

open Diagram

/-- The homological grading on the Khovanov complex of an oriented diagram, with coefficients in
`R`: its piece of degree `i`, the submodule spanned by the generators `x` whose homological
grading `gr(x)`, the number of 1-resolutions of the vertex minus the number of negative
crossings, is `i`.  Its elements are the chains of cohomological degree `i`.

See more: lipshitz-sarkar-steenrod-square p.4
See more: rasmussen-slice-genus p.3
Convention: the complex is the module of the functions on the enhanced states with values in `R`, for any coefficient ring, the generator of an enhanced state being its basis function; a diagram is a code `Diagram.PD` with an orientation. -/
def homologicalGrading (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (i : ℤ) :
    Submodule R (EnhancedState D → R) :=
  Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.homologicalDegree o = i})

/-- The chains of cohomological degree `i` and internal (quantum) degree `j` of the Khovanov
complex of an oriented diagram, with coefficients in `R`: the part in the cohomological degree `i`
of the chains `KhovanovB.quantumGrading R D o j` of quantum degree `j`, which form the subcomplex
`C^{*,j}`. -/
def bigradedCochains (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ) :
    Submodule R (EnhancedState D → R) :=
  homologicalGrading R D o i ⊓ quantumGrading R D o j

/-- The bigraded Khovanov cohomology group `H^{i,j}(D)` of an oriented link diagram `(D, o)`,
with integer coefficients: the cohomology, in the cohomological degree `i`, of the subcomplex
`C^{*,j}(D)` of the Khovanov complex formed by the chains of internal (quantum) degree `j`.  It
is the group of the cocycles of cohomological degree `i` and quantum degree `j` modulo the
coboundaries of the chains of cohomological degree `i - 1` and quantum degree `j`.  The
differential raises the cohomological degree by one and keeps the quantum degree,
and the cohomology `H^i(D)` of the whole complex in the degree `i` is the direct sum over `j` of
the groups `H^{i,j}(D)`.

See more: lipshitz-sarkar-steenrod-square p.4
See more: lipshitz-sarkar-steenrod-square p.5
See more: bar-natan-khovanov-2002 p.9
See more: lipshitz-sarkar-steenrod-square p.4
Convention: the Khovanov complex is the module of the functions on the enhanced states with values in `ℤ`, with the differential `KhovanovB.differential ℤ D`; the chains of internal degree `j` are `KhovanovB.quantumGrading ℤ D o j`, with the quantum grading `p + gr + n₊ - n₋`, and the cohomological degree is `gr`, the number of 1-resolutions minus `n₋`; a diagram is a code `Diagram.PD` with an orientation. -/
def bigradedCohomology (D : PD) (o : D.Orientation) (i j : ℤ) : Type :=
  ↥(LinearMap.ker (differential ℤ D) ⊓ bigradedCochains ℤ D o i j) ⧸
    ((bigradedCochains ℤ D o (i - 1) j).map (differential ℤ D)).comap
      (LinearMap.ker (differential ℤ D) ⊓ bigradedCochains ℤ D o i j).subtype
deriving AddCommGroup, Module ℤ

end KhovanovB
