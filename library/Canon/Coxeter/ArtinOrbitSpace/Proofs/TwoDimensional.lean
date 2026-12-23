import Canon.Coxeter.ArtinOrbitSpace.Statements
import Canon.Lemmas.Coxeter.ArtinKPiOne.SimplyConnected
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Cochains
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.Topology.StrataNull

/-!
# Artin groups of two-dimensional type

* `CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isTwoDimensional_proved`: the `K(π, 1)` theorem
  for Artin groups of two-dimensional type.
-/

open Topology

namespace CoxeterMatrix

/-- The covering space of a matrix of two-dimensional type is compactly null. -/
theorem isCompactlyNull_tubeCover_of_isTwoDimensional {B : Type*} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (hM : M.IsTwoDimensional) :
    IsCompactlyNull (Set.univ : Set M.TubeCover) :=
  have := M.simplyConnectedSpace_tubeCover
  (tubeStrata hM).isCompactlyNull_univ fun n₀ n₁ n₂ i₀ i₁ i₂ h₀ h₁ h₂ A _ k =>
    exists_triangle_cochain hM n₀ n₁ n₂ i₀ i₁ i₂ h₀ h₁ h₂ A k

/-- **The `K(π, 1)` theorem for Artin groups of two-dimensional type** (Charney–Davis).

Route: Charney and Davis start from van der Lek's theorem that the fundamental group is the Artin
group, here the simply connected covering space with that group as its deck transformations
(`CoxeterMatrix.simplyConnectedSpace_tubeCover`, `CoxeterMatrix.isQuotientCoveringMap_tubeProj`),
from van der Lek's theorem on parabolic subgroups (`CoxeterMatrix.restrictBraidHom_injective`), from
Deligne's for finite groups (`CoxeterMatrix.isCompactlyNull_tubeCover_of_finite`) and from the bound
of Appel and Schupp for syllables (`DihedralSyllable.two_mul_le_card_turns`). That the action on the
complement is free and properly discontinuous is
`CoxeterMatrix.actsFreelyProperlyDiscontinuouslyOn_dual`.

Departure: instead of the Deligne complex with a CAT(0) metric, the covering space is shown to see
no homotopy of compact spaces; neither Gromov's criterion for links nor the theorem of Cartan and
Hadamard is used. The space is covered by pieces with that property for the elements, the cosets of
one generator and the cosets of two generators with a finite entry (`CoxeterMatrix.tubeStrata`). A
map of a compact space contracts once every cochain on the triangles of these pieces extends to
their edges, up to coboundaries (`StrataCover.isCompactlyNull_univ`). That follows from the boundary
of triangles being injective modulo every integer, a small-cancellation count on planar pictures
over the relators: a relation in two generators with entry `m` has at least `2m` syllables, and
two-dimensionality makes `1/p + 1/q + 1/r ≤ 1` for every triangle of entries
(`CoxeterMatrix.dvd_of_dvd_cellBoundary`). -/
theorem isEilenbergMacLane_orbitSpace_of_isTwoDimensional_proved {B : Type*} [Finite B]
    (M : CoxeterMatrix B) (hM : M.IsTwoDimensional) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.tubeArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) := by
  classical
  have := Fintype.ofFinite B
  have hnull := M.isCompactlyNull_tubeCover_of_isTwoDimensional hM
  have hp := M.isQuotientCoveringMap_tubeProj
  refine ⟨M.actsFreelyProperlyDiscontinuouslyOn_dual, ?_⟩
  have := hnull.pathConnectedSpace
  have := hnull.simplyConnectedSpace
  refine ⟨hp.surjective.pathConnectedSpace hp.continuous, fun x => ?_⟩
  obtain ⟨e, rfl⟩ := hp.surjective x
  refine ⟨⟨(hp.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' M.BraidGroup).symm⟩,
    fun n hn => ?_⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : NeZero n := ⟨by omega⟩
  exact hp.isCoveringMap.subsingleton_homotopyGroup_base e (hnull.subsingleton_homotopyGroup e)

end CoxeterMatrix
