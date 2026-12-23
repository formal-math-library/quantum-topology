/-
The Khovanov homology groups of an oriented link diagram.
-/
import Canon.BarNatan.GradedHomology
import Canon.Lemmas.BarNatan.CubeGrading

/-!
# The Khovanov homology groups of a link diagram

An oriented link diagram, that is, a tangle diagram in a disk without ends, has a formal
Khovanov complex over `Cob³/l(∅)`.  Khovanov's topological field theory makes a complex of
abelian groups of it, and the homology of this complex is the Khovanov homology of the diagram.
It is graded: in each homological degree it is a graded abelian group, whose part of degree `j`
is the subgroup `BarNatan.khovanovHomologyPart` of `Canon.BarNatan.GradedHomology`.  The
homomorphism of a movie between the underlying groups of two diagrams is
`BarNatan.Movie.homologyMap` of `Canon.BarNatan.MovieHomology`.

## Main definition

* `BarNatan.khovanovHomology D lo so i`: the Khovanov homology of `D` in degree `i`.
-/

open CategoryTheory

namespace BarNatan

/-- The **Khovanov homology** `Hⁱ(F Kh(D))` of an oriented link diagram `D` in the homological
degree `i`, a graded abelian group.  Its underlying group is the homology in degree `i` of the
complex of abelian groups which Khovanov's topological field theory `F` makes of the formal
Khovanov complex of `D`, whose smoothings of height `i + n₋` sit in degree `i`.  Its part of
degree `j` is `H^{i,j}(D)`: the classes of the cycles of degree `j`, the degrees of the field
theory in the homological degree `i` being raised by `i + n₊ - n₋`, where `n₊` and `n₋` are the
numbers of positive and negative crossings.  The crossings and the states are ordered by `lo`
and `so`, as in the bracket.

See more: bar-natan-tangles-cobordisms p.27
See more: bar-natan-tangles-cobordisms p.28
See more: bar-natan-tangles-cobordisms p.26 -/
noncomputable def khovanovHomology (D : OrientedTangleDiagram []) (lo : LinearOrder D.Crossing)
    (so : LinearOrder D.State) (i : ℤ) : GradedModuleCatB ℤ :=
  GradedModuleCatB.mk
    ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      ⟨(toKob 0).obj (khovanovBracket D lo so)⟩)
    (khovanovHomologyPart D lo so i)
    (by
      obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D lo so
      unfold khovanovHomologyPart
      generalize (toKob 0).obj (khovanovBracket D lo so) = Ω at hΩ ⊢
      subst hΩ
      exact isInternal_map_comap_cubeComplex D h lo so D.numNegative i D.numPositive D.numNegative)

end BarNatan
