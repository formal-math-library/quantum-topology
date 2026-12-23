/-
The bigraded Khovanov homology of an oriented link diagram.
-/
import Canon.BarNatan.Bracket
import Canon.BarNatan.KhovanovHomology

/-!
# The bigraded Khovanov homology of a link diagram

Khovanov's topological field theory `F` takes the formal Khovanov bracket of an oriented link
diagram `D`, a tangle diagram in a disk without ends, to a complex of abelian groups, whose
homology in degree `i` is `Hⁱ(F [[D]])`.  The field theory has values in graded abelian groups,
and the differentials respect the degrees once the degrees of the chain group in homological
degree `i` are raised by `i + n₊ - n₋`.  So every homology group is graded: it is the direct sum
of the subgroups `H^{i,j}(D)` of the classes of the cycles of degree `j`.

## Main definitions

* `BarNatan.tqftComplex Ω`: the complex of abelian groups `F Ω` of a formal complex `Ω` over
  `Cob³/l(∅)`.
* `BarNatan.homogeneousChains Ω i q`: the chains of `F Ω` in degree `i` all of whose components
  have degree `q`.
* `BarNatan.homologyPart Ω i q`: the classes in `Hⁱ(F Ω)` of the cycles among these chains.
* `BarNatan.khovanovHomologyPart D lo so i j`: the Khovanov homology group `H^{i,j}(D)`, as a
  subgroup of `Hⁱ(F [[D]])`.
-/

open CategoryTheory

namespace BarNatan

/-- The complex of abelian groups `F Ω` that Khovanov's topological field theory `F`, with the
degrees forgotten, makes of a formal complex `Ω` over `Cob³/l(∅)`: formal direct sums become
direct sums of abelian groups.  Its homology in degree `i` is the value on `Ω` of the functor
`homology F i` for this functor `F`. -/
noncomputable def tqftComplex (Ω : Kom (Mat_ (Cob3l 0))) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Ω.obj

/-- The chains of `F Ω` in degree `i` that are homogeneous of degree `q`.  The chain group is
the direct sum of the graded groups that Khovanov's topological field theory assigns to the
summands of the chain object of `Ω` in degree `i`; a chain is homogeneous of degree `q` when
each of its components lies in the part of degree `q` of the graded group of its summand. -/
noncomputable def homogeneousChains (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    Submodule ℤ ((tqftComplex Ω).X i) :=
  ⨅ p : (Ω.obj.X i).ι, Submodule.comap
    (Limits.biproduct.π
      (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj ((Ω.obj.X i).X p)) p).hom
    ((khovanovTQFT.obj ((Ω.obj.X i).X p)).part q)

/-- The classes, in the homology `Hⁱ(F Ω)` of a formal complex `Ω` over `Cob³/l(∅)`, of the
cycles that are homogeneous of degree `q`. -/
noncomputable def homologyPart (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    Submodule ℤ
      ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj ⟨Ω⟩) :=
  ((homogeneousChains Ω i q).comap ((tqftComplex Ω).iCycles i).hom).map
    ((tqftComplex Ω).homologyπ i).hom

/-- **The Khovanov homology group `H^{i,j}(D)`** of an oriented link diagram `D`, a tangle
diagram in a disk without ends, as a subgroup of the homology `Hⁱ(F [[D]])` of its formal
Khovanov bracket: the classes of the cycles of degree `j`.

Khovanov's topological field theory `F` makes a graded abelian group of every smoothing, and the
chain group of `F Kh(D)` in homological degree `i` is the direct sum of the graded groups of the
smoothings of height `i + n₋`, with all degrees raised by `i + n₊ - n₋`, where `n₊` and `n₋`
are the numbers of positive and of negative crossings of `D`.  So a chain in homological degree
`i` has degree `j` when each of its components lies in the part of degree
`j - (i + n₊ - n₋)` of the graded group of its smoothing.  The differentials respect these
degrees, and `Hⁱ(F [[D]])` is the direct sum over `j` of the subgroups `H^{i,j}(D)`.

The crossings and the states of `D` are ordered by `lo` and `so`, as in the bracket.

See more: bar-natan-tangles-cobordisms p.27
See more: bar-natan-tangles-cobordisms p.26 -/
noncomputable def khovanovHomologyPart (D : OrientedTangleDiagram [])
    (lo : LinearOrder D.Crossing) (so : LinearOrder D.State) (i j : ℤ) :
    Submodule ℤ ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      ⟨(toKob 0).obj (khovanovBracket D lo so)⟩) :=
  homologyPart ((toKob 0).obj (khovanovBracket D lo so)) i
    (j - (i + D.numPositive - D.numNegative))

end BarNatan
