import Canon.Coxeter.ArtinOrbitSpace
import Canon.Coxeter.ArtinTypes
import Canon.Coxeter.TitsCone
import Canon.GroupTheory.Coxeter.Basic
import Canon.Topology.EilenbergMacLane

/-!
# The `K(π, 1)` problem for Artin groups

For a Coxeter matrix `M` with finite index set the Coxeter group `W = M.Group` acts on the
complement of its complexified reflection arrangement, and the orbit space is conjectured to be
an Eilenberg–MacLane space of the Artin group `M.BraidGroup`. The conjecture is known for finite
`W` (Deligne), for irreducible affine type (Paolini–Salvetti), and for FC type and two-dimensional
type (Charney–Davis).
-/

namespace CoxeterMatrix

/-- **Deligne's theorem.** For a finite Coxeter group `W` acting through its canonical
representation on `V`, the action on the complement `M_W` of the complexified reflection
hyperplanes in `V_ℂ` is free, and the orbit space `N_W = M_W / W` is a `K(A_W, 1)` for the Artin
group `A_W`.

Catalogue: qt-thm-w-deligne-s-theorem-asphericity-of-the-orbit-space
First proved or stated (we believe): Fox, Neuwirth (1962), The braid groups [type A]; Brieskorn (1971), Sur les groupes de tresses [types B, D, F4, dihedral]; Deligne (1972), Les immeubles des groupes de tresses généralisés [all finite Coxeter groups]. -/
theorem isEilenbergMacLane_orbitSpace_of_finite {B : Type*} [Finite B] (M : CoxeterMatrix B)
    [Finite M.Group] :
    M.titsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.complexArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement) :=
  sorry

/-- **The `K(π, 1)` theorem for affine Artin groups** (Paolini–Salvetti). For a Coxeter matrix of
irreducible affine type, let `Y` be the complement of the complexified reflection hyperplanes in
`{x + iy | x ∈ U°}`, with `U°` the interior of the Tits cone in `V*`. Then `W` acts freely and
properly discontinuously on `Y`, and `Y / W` is a `K(A_W, 1)`.

Catalogue: qt-thm-w-paolinisalvetti-the-k-1-property-for-affine-arti
First proved or stated (we believe): Okonek (1979), Das K(π,1)-Problem für die affinen Wurzelsysteme vom Typ A_n, C_n [types Ã_n, C̃_n]; Callegaro, Moroni, Salvetti (2010), The K(π,1) problem for the affine Artin group of type B̃_n and its cohomology [type B̃_n]; Paolini, Salvetti (2019), Proof of the K(π,1) conjecture for affine Artin groups [all affine types]. -/
theorem isEilenbergMacLane_orbitSpace_of_isIrreducibleAffine {B : Type*} [Finite B]
    (M : CoxeterMatrix B) (hM : M.IsIrreducibleAffine) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.tubeArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) :=
  sorry

/-- **The `K(π, 1)` theorem for Artin groups of FC type** (Charney–Davis). For a Coxeter matrix
of FC type, let `Y` be the complement of the complexified reflection hyperplanes in
`{x + iy | x ∈ I}`, with `I` the interior of the Tits cone in `V*`. Then `W` acts freely and
properly discontinuously on `Y`, and `Y / W` is a `K(A_W, 1)`.

Catalogue: qt-thm-w-charneydavis-the-k-1-conjecture-holds-for-artin
First proved or stated (we believe): Charney, Davis (1995), The K(π,1)-problem for hyperplane complements associated to infinite reflection groups. -/
theorem isEilenbergMacLane_orbitSpace_of_isOfFCType {B : Type*} [Finite B]
    (M : CoxeterMatrix B) (hM : M.IsOfFCType) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.tubeArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) :=
  sorry

/-- **The `K(π, 1)` theorem for two-dimensional Artin groups** (Charney–Davis). For a Coxeter
matrix of two-dimensional type, let `Y` be the complement of the complexified reflection
hyperplanes in `{x + iy | x ∈ I}`, with `I` the interior of the Tits cone in `V*`. Then `W` acts
freely and properly discontinuously on `Y`, and `Y / W` is a `K(A_W, 1)`.

Catalogue: qt-thm-w-charneydavis-the-k-1-conjecture-for-two-dimensio
First proved or stated (we believe): Hendriks (1985), Hyperplane complements of large type [large type case]; Charney, Davis (1995), The K(π,1)-problem for hyperplane complements associated to infinite reflection groups [general two-dimensional case]. -/
theorem isEilenbergMacLane_orbitSpace_of_isTwoDimensional {B : Type*} [Finite B]
    (M : CoxeterMatrix B) (hM : M.IsTwoDimensional) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.tubeArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) :=
  sorry

/-- **The `K(π, 1)` conjecture** (Arnold, Brieskorn, Pham, Thom). For every Coxeter matrix with
finite index set, with `I` the interior of the Tits cone in `V*`, the group `W` acts freely and
properly discontinuously on the complement `Y` of the sets `H_r × H_r` in `I × I`, and `Y / W` is
a `K(A_W, 1)`.

Catalogue: qt-thm-w-the-k-1-conjecture-for-artin-groups
First proved or stated (we believe): Brieskorn (1971), Sur les groupes de tresses [stated for finite Coxeter groups]; van der Lek (1983), The homotopy type of complex hyperplane complements [general statement, crediting Arnold, Pham, Thom]. -/
theorem isEilenbergMacLane_orbitSpace {B : Type*} [Finite B] (M : CoxeterMatrix B) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.squareArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.squareArrangementComplement) :=
  sorry

end CoxeterMatrix
