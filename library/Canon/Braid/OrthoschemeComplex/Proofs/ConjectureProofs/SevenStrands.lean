import Canon.Braid.OrthoschemeComplex.Proofs
import Canon.Braid.OrthoschemeComplex.Proofs.Six
import Canon.Braid.OrthoschemeComplex.Proofs.Seven
import Canon.Lemmas.Braid.ExponentSum

/-!
# Braid groups on at most seven strands are CAT(0) groups

The special cases of the conjecture that every braid group is a CAT(0) group that are theorems.
The conjecture itself is not proved here.

Seven strands are due to Jeong, *The seven-strand braid group is CAT(0)* (arXiv 2009.09350), and six
to Haettel, Kielak and Schwer.

## Main results

* `ConjectureProofs.CATZeroBraid.isCATZeroGroup_of_le_seven`: the cases of at most seven strands.
-/

open Set

namespace ConjectureProofs.CATZeroBraid

/-- A group with one element acts geometrically on a point, so it is a CAT(0) group. -/
theorem isCATZeroGroup_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    EMetric.IsCATZeroGroup G := by
  let _ : MulAction G PUnit.{1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine ⟨PUnit.{1}, inferInstance, inferInstance, ⟨PUnit.unit⟩, inferInstance,
    ⟨fun x y _ => Subsingleton.elim x y, fun x y => ?_, ?_⟩, fun _ => isometry_id,
    fun _ => ⟨1, one_pos, toFinite _⟩, {PUnit.unit}, isCompact_singleton,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨1, PUnit.unit, rfl, Subsingleton.elim _ _⟩⟩
  · refine ⟨fun _ => x, 0, le_rfl, rfl, Subsingleton.elim _ _, fun s hs t ht => ?_⟩
    simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]
  · intro a γ L b _ _ i j s _ t _
    rw [Subsingleton.elim (γ i s) (γ j t), edist_self]
    exact zero_le

/-- **The special cases of the CAT(0) conjecture that are theorems**: the braid group on at most
seven strands is a CAT(0) group. -/
theorem isCATZeroGroup_of_le_seven {n : ℕ} (hn : n ≤ 7) :
    EMetric.IsCATZeroGroup (Braid.BraidGroup n) := by
  rcases le_or_gt n 1 with h | h
  · have := Braid.BraidGroup.subsingleton_of_le_one h
    exact isCATZeroGroup_of_subsingleton _
  rcases le_or_gt n 5 with h5 | h5
  · exact (Braid.orthoschemeComplex_isCATZero_of_le_five_proved n h h5).2.2.2.2
  obtain rfl | rfl : n = 6 ∨ n = 7 := by omega
  · exact Braid.orthoschemeComplex_isCATZero_six_proved.2.2.2.2.2
  · exact Braid.orthoschemeComplex_isCATZero_seven_proved.2.2.2.2.2

end ConjectureProofs.CATZeroBraid
