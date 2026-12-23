import Canon.Lemmas.Braid.Combing.Basic
import Canon.Lemmas.Braid.PureGenerators

/-!
# Splitting the stabiliser of the last strand

A braid on `n + 1` strands whose permutation fixes the last point is a braid on the first `n`
strands followed by a loop of the last strand. The loops are the products of the pure braids
`Braid.PureBraidGroup.A i.castSucc (Fin.last n)`.

## Main results

* `Export.exists_inclSucc_mul_lastStrandLoop`: the splitting.
* `Export.inclSucc_range_sup_lastStrandLoop_range`: the two images generate the stabiliser.
-/

namespace Export

open Braid Braid.BraidGroup Braid.Combing

variable {n : ℕ}

/-- A braid whose permutation fixes the last point is a braid on the first `n` strands times a
loop of the last strand. -/
theorem exists_inclSucc_mul_lastStrandLoop {g : BraidGroup (n + 1)}
    (hg : toPerm (n + 1) g (Fin.last n) = Fin.last n) :
    ∃ (b : BraidGroup n) (u : FreeGroup (Fin n)), g = inclSucc n b *
      FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) u := by
  obtain ⟨x, rfl⟩ := exists_stabHom_eq hg
  refine ⟨x.right, artin n x.right⁻¹ x.left, ?_⟩
  rw [PureBraidGroup.lift_A_last_eq_freeToBraid, stabHom_apply]
  have h := inclSucc_mul_freeToBraid x.right⁻¹ x.left
  rw [map_inv, inv_inv] at h
  rw [← h]
  group

/-- The braids on the first `n` strands and the loops of the last strand generate exactly the
stabiliser of the last point. -/
theorem inclSucc_range_sup_lastStrandLoop_range (n : ℕ) :
    (inclSucc n).range ⊔
        (FreeGroup.lift fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)).range =
      (MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n)).comap (toPerm (n + 1)) := by
  refine le_antisymm (sup_le ?_ ?_) fun g hg => ?_
  · rintro _ ⟨b, rfl⟩
    exact toPerm_inclSucc_last b
  · rintro _ ⟨u, rfl⟩
    rw [PureBraidGroup.lift_A_last_eq_freeToBraid]
    simp [toPerm_freeToBraid]
  · obtain ⟨b, u, rfl⟩ := exists_inclSucc_mul_lastStrandLoop (n := n) (g := g) (by simpa using hg)
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ ⟨u, rfl⟩

end Export
