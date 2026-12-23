import Canon.Braid.OrthoschemeComplex.Statements
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Braid.OrthoschemeComplex.ConeCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingSixCATZero

/-!
# The braid group on six strands is CAT(0): proof

The orthoscheme complex of the braid group on six strands is CAT(0).
-/

namespace Braid

/-- For six strands the orthoscheme complex is CAT(0).

Route: the lattice of noncrossing partitions and its isomorphism with the simple elements are
`Braid.DualSimples.exists_partition_lattice_and_equiv`, and the bands are simple by
`Braid.DualSimples.band_mem_simples`. The step from the lattice to the braids is
`Braid.OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone`, with the action by
`Braid.OrthoschemeComplex.isGeometricAction` and
`Braid.OrthoschemeComplex.properlyDiscontinuousSMul`. The cone of the lattice is the slice times a
line, and the slice is CAT(0) when it is so locally and has no short loop
(`Metric.RadialStructure.isCATZeroSet_univ_of_forall_not_isShortLoop`), which stands for the
criterion of Gromov and Bowditch. Locally it is so by
`Geometry.OrthoschemeCone.Slice.exists_isCATZeroSet_ball`, which stands for the theorem of Bridson
and Haefliger that small balls are balls in the cones over the links, as the proper intervals reduce
to five points (`NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_succ`, on
`NoncrossingPartition.isCATZeroSet_univ_cone_of_le_five`). A short loop turns at a pair without
intersection or sum in the embedding of the lattice into the subspaces over the field of two
elements (`Geometry.OrthoschemeCone.exists_not_closed_of_isShortLoop`), and each such pair shares
with every chain a product sublattice of two adjacent points
(`NoncrossingPartition.exists_adjacent_of_turning_six`), in which no loop has two points half a
period apart (`Geometry.OrthoschemeCone.not_forall_mem_and_add_of_meets`).
Departure: as in the source a short loop turns and the turning point shares two opposite
universal elements with the point half a period on, but the source's lists of turning faces are
replaced by one kernel check of the finite lattice, the spherical building enters only as the
subspaces with the distances in their apartments, and concavity on the product sublattice stands
for shrinking at universal vertices and Bowditch's lemma on shortcuts.
The complex on the braids is used throughout, as in the statement, in place of the diagonal
link. -/
theorem orthoschemeComplex_isCATZero_six_proved :
    (bandGenerators 6 ⊆ Garside.simples (bandGenerators 6) (dualGarside 6) ∧
      (∀ p q : NoncrossingPartition 6, (∃ m, IsLUB {p, q} m) ∧ ∃ m, IsGLB {p, q} m) ∧
        ∃ e : Garside.simples (bandGenerators 6) (dualGarside 6) ≃ NoncrossingPartition 6,
          ∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup 6) t) ∧
    CompleteSpace (OrthoschemeComplex 6) ∧
    EMetric.IsCATZero (OrthoschemeComplex 6) ∧
    EMetric.IsGeometricAction (BraidGroup 6) (OrthoschemeComplex 6) ∧
    ProperlyDiscontinuousSMul (BraidGroup 6) (OrthoschemeComplex 6) ∧
    EMetric.IsCATZeroGroup (BraidGroup 6) := by
  have hcat : EMetric.IsCATZero (OrthoschemeComplex 6) :=
    OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone (by decide) fun _ _ =>
      NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_six
  refine ⟨⟨?_, DualSimples.exists_partition_lattice_and_equiv (by decide)⟩,
    OrthoschemeComplex.completeSpace, hcat, OrthoschemeComplex.isGeometricAction,
    OrthoschemeComplex.properlyDiscontinuousSMul, OrthoschemeComplex 6, _, _,
    ⟨Geometry.OrthoschemeComplex.vertex _ _ 1⟩, OrthoschemeComplex.completeSpace, hcat,
    OrthoschemeComplex.isGeometricAction⟩
  rintro g ⟨i, j, hij, rfl⟩
  exact DualSimples.band_mem_simples i j

end Braid
