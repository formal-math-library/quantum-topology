import Canon.Braid.OrthoschemeComplex.Statements
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Braid.OrthoschemeComplex.ConeCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingCATZero

/-!
# The braid groups on at most five strands are CAT(0): proof

For at most five strands the orthoscheme complex of the dual Garside structure is a complete
CAT(0) space on which the braid group acts geometrically.
-/

namespace Braid

/-- **The theorem of Brady and McCammond, proved.**

Route: the lattice of noncrossing partitions and its isomorphism with the simple elements are
`Braid.DualSimples.exists_partition_lattice_and_equiv`. The step from the lattice to the braids
is `Braid.OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone`: small balls of the complex are
balls in the cone of the lattice, so the theorem of Cartan and Hadamard applies
(`Metric.isCATZeroSet_univ_of_sections`). For Brady's theorem that the complex is contractible
stands `Braid.OrthoschemeComplex.exists_continuous_section`: its coverings have sections.
Completeness and the action are `Braid.OrthoschemeComplex.completeSpace` and
`Braid.OrthoschemeComplex.isGeometricAction`. The cone is CAT(0) by
`NoncrossingPartition.isCATZeroSet_univ_cone_of_le_five`. For the theorem that a poset of rank at
most four without short spindles has a CAT(0) complex stands
`Geometry.OrthoschemeCone.hasGeodesics_and_isCATZeroSet_univ`, an induction on the rank of the
interval in which the slices of the cone have no short loop.
Departure: the line along the diagonal is not split off from the complex, only from the cone of
the lattice. The list of short geodesics behind that theorem, a computer search of Elder and
McCammond, the proposition on the shapes of short spindles and the self-duality of the lattice are
not used: for at most four points
`NoncrossingPartition.not_isShortLoop_of_le_four` excludes short loops directly, and for five points
`NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_of_turning` uses the turning points in the
lattice of subspaces over the field with two elements, with one check of the finite lattice run by
the kernel, `NoncrossingPartition.exists_adjacent_of_turning_five`. -/
theorem orthoschemeComplex_isCATZero_of_le_five_proved :
    ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
      ((∀ p q : NoncrossingPartition n, (∃ m, IsLUB {p, q} m) ∧ ∃ m, IsGLB {p, q} m) ∧
        ∃ e : Garside.simples (bandGenerators n) (dualGarside n) ≃ NoncrossingPartition n,
          ∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup n) t) ∧
      CompleteSpace (OrthoschemeComplex n) ∧
      EMetric.IsCATZero (OrthoschemeComplex n) ∧
      EMetric.IsGeometricAction (BraidGroup n) (OrthoschemeComplex n) ∧
      EMetric.IsCATZeroGroup (BraidGroup n) := by
  intro n hn2 hn5
  have hcat : EMetric.IsCATZero (OrthoschemeComplex n) :=
    OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone hn2 fun _ _ h =>
      NoncrossingPartition.isCATZeroSet_univ_cone_of_le_five hn5 h
  exact ⟨DualSimples.exists_partition_lattice_and_equiv (by omega),
    OrthoschemeComplex.completeSpace, hcat, OrthoschemeComplex.isGeometricAction,
    OrthoschemeComplex n, _, _, ⟨Geometry.OrthoschemeComplex.vertex _ _ 1⟩,
    OrthoschemeComplex.completeSpace, hcat, OrthoschemeComplex.isGeometricAction⟩

end Braid
