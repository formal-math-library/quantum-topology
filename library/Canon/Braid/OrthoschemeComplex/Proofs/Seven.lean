import Canon.Braid.OrthoschemeComplex.Statements
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Braid.OrthoschemeComplex.ConeCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingSevenCATZero

/-!
# The braid group on seven strands is CAT(0): proof

The orthoscheme complex of the braid group on seven strands is CAT(0).
-/

namespace Braid

/-- The orthoscheme complex on seven strands is CAT(0).

Route: completeness and the geometric, properly discontinuous action are
`Braid.OrthoschemeComplex.completeSpace`, `Braid.OrthoschemeComplex.isGeometricAction` and
`Braid.OrthoschemeComplex.properlyDiscontinuousSMul`. By the theorem of Cartan and Hadamard it is
enough that the cone of the lattice of noncrossing partitions of seven points is CAT(0)
(`Braid.OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone`). That cone is the slice times a
line, and the slice is CAT(0) when it is so locally and has no short loop
(`Metric.RadialStructure.isCATZeroSet_univ_of_forall_not_isShortLoop`), which stands for the
criterion of Gromov and Bowditch. Locally it is so as the proper intervals reduce to six points
and to products (`NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_succ`, on
`NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_six`). In the lattice of subspaces over
the field of two elements, into which the partitions embed
(`NoncrossingPartition.isLinearGrading_blockSubspace`), a short loop turns at a pair without
intersection or sum among the subspaces of partitions
(`Geometry.OrthoschemeCone.exists_not_closed_of_isShortLoop`). Every such pair shares with every
chain the product sublattice of two adjacent points
(`NoncrossingPartition.exists_adjacent_of_turning_seven`), and no short loop has two points half
a period apart in one (`Geometry.OrthoschemeCone.not_forall_mem_and_add_of_meets`).
Departure: the spherical building is used only through distances in apartments of subspaces, and
the published computer search is replaced by the check of pairs against chains, run by the
kernel. The complex on the braids is used throughout, as in the statement, in place of the
diagonal link. -/
theorem orthoschemeComplex_isCATZero_seven_proved :
    IsPartialOrder (BraidGroup 7) dualPrefixLE ∧
    CompleteSpace (OrthoschemeComplex 7) ∧
    EMetric.IsCATZero (OrthoschemeComplex 7) ∧
    EMetric.IsGeometricAction (BraidGroup 7) (OrthoschemeComplex 7) ∧
    ProperlyDiscontinuousSMul (BraidGroup 7) (OrthoschemeComplex 7) ∧
    EMetric.IsCATZeroGroup (BraidGroup 7) := by
  have hcat : EMetric.IsCATZero (OrthoschemeComplex 7) :=
    OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone (by decide) fun _ _ h =>
      NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_seven h
  exact ⟨{ refl := dualPrefixLE_refl
           trans := fun _ _ _ => dualPrefixLE_trans
           antisymm := fun g h h₁ h₂ => inv_mul_eq_one.1
             (DualGarside.eq_one_of_mem_of_inv_mem h₁
               (show (g⁻¹ * h)⁻¹ ∈ bandSubmonoid 7 by rw [mul_inv_rev, inv_inv]; exact h₂)) },
    OrthoschemeComplex.completeSpace, hcat, OrthoschemeComplex.isGeometricAction,
    OrthoschemeComplex.properlyDiscontinuousSMul, OrthoschemeComplex 7, _, _,
    ⟨Geometry.OrthoschemeComplex.vertex _ _ 1⟩, OrthoschemeComplex.completeSpace, hcat,
    OrthoschemeComplex.isGeometricAction⟩

end Braid
