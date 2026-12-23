/-
The pure braids of the surgery links of Seifert type in the two presentations.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.Export.Invariant.SeifertSurgeryBraid
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel

/-!
# The braid of a surgery link of Seifert type in the two presentations

## Main results

* `Export.groupEquiv_fullTwistAt`: a full twist is the square of a band generator.
* `Export.groupEquiv_seifertSurgeryBraid`: the braid is the model braid.
-/

noncomputable section

open scoped commutatorElement

namespace Export

open Canon.BraidGroup (natBand natGen chainBraid chainsBraid seifertBraid)

variable {n : ℕ}

/-- A full twist of two strands is the square of their band generator. -/
theorem groupEquiv_fullTwistAt {s t : ℕ} (hst : s < t) (ht : t < n) :
    Bridge.Braid.groupEquiv n (fullTwistAt n s t) = natBand n s t ^ 2 := by
  rw [fullTwistAt, dif_pos ⟨hst.trans ht, ht⟩]
  obtain ⟨d, rfl⟩ : ∃ d, t = s + 1 + d := ⟨t - (s + 1), by omega⟩
  induction d with
  | zero =>
    rw [Braid.PureBraidGroup.A_adjacent ⟨s, by omega⟩, map_pow, Bridge.Braid.groupEquiv_σ,
      Canon.BraidGroup.natBand_succ_self, Canon.BraidGroup.natGen_of_lt]
  | succ d ih =>
    have h := Braid.PureBraidGroup.A_succ_right (n := n) (s := ⟨s, by omega⟩)
      (t := ⟨s + 1 + d, by omega⟩) (by simp [Fin.lt_def]; omega) (by omega)
    simp only [← add_assoc] at h ⊢
    rw [h, map_mul, map_mul, map_inv, Bridge.Braid.groupEquiv_σ, ih (by omega) (by omega),
      Canon.BraidGroup.natBand_succ (by omega), Canon.BraidGroup.natGen_of_lt (by omega), conj_pow]

/-- A chain is the chain of the model. -/
theorem groupEquiv_legBraid {o l : ℕ} (h : o + l < n) :
    Bridge.Braid.groupEquiv n (legBraid n o l) = chainBraid n o l := by
  rw [legBraid, chainBraid, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  have := List.mem_range.1 hj
  exact groupEquiv_fullTwistAt (by split_ifs <;> omega) (by omega)

/-- The chains are those of the model. -/
theorem groupEquiv_legsBraid (cs : List (List ℤ)) (o : ℕ) (h : o + cs.flatten.length < n) :
    Bridge.Braid.groupEquiv n (legsBraid n (cs.map List.length) o) = chainsBraid n cs o := by
  induction cs generalizing o with
  | nil => exact map_one _
  | cons c cs ih =>
    simp only [List.flatten_cons, List.length_append] at h
    simp only [List.map_cons, legsBraid, chainsBraid, map_mul]
    rw [groupEquiv_legBraid (by omega), ih _ (by omega)]

/-- The handles are those of the model. -/
theorem groupEquiv_handlesBraid (g o : ℕ) (h : o + 2 * g < n) :
    Bridge.Braid.groupEquiv n (handlesBraid n g o) = Canon.BraidGroup.handlesBraid n g o := by
  induction g generalizing o with
  | zero => exact map_one _
  | succ g ih =>
    simp only [handlesBraid, Canon.BraidGroup.handlesBraid, commutatorElement_def, map_mul,
      map_inv]
    rw [groupEquiv_fullTwistAt (by omega) (by omega), groupEquiv_fullTwistAt (by omega) (by omega),
      ih _ (by omega)]

/-- **The braid of the model.** -/
theorem groupEquiv_seifertSurgeryBraid (cs : List (List ℤ)) (g : ℕ) :
    Bridge.Braid.groupEquiv _ (seifertSurgeryBraid cs g) = seifertBraid cs g := by
  rw [seifertSurgeryBraid, map_mul, groupEquiv_legsBraid _ _ (by omega),
    groupEquiv_handlesBraid _ _ (by omega)]
  rfl

end Export

end
