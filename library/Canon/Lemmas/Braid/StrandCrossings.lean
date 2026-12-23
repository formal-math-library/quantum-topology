/-
The signed numbers of crossings between the strands of a braid.
-/
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Export.ClosureLinking

/-!
# Crossing numbers of the strands of a braid

Two strands of a braid cross a certain number of times, counted with signs. For a pure braid this
number is twice their linking number, and it is additive.

## Main definition

* `Braid.strandCrossings β a b`: the signed number of crossings of the strands starting at `a`, `b`.

## Main results

* `Braid.strandCrossings_mul_of_mem`: the crossing numbers of pure braids add up.
* `Braid.strandCrossings_A`: a full twist of two strands has two crossings between these and none
  between other ones.
-/

namespace Braid

open Equiv ReshetikhinTuraev BraidGroup

variable {n : ℕ}

/-- The crossings of a word that starts from another order of the strands are those of the strands
at the same positions. -/
theorem crossingAux_mul (w : List (Fin (n - 1) × Bool)) (p q : Perm (Fin n)) (a b : Fin n) :
    crossingAux w (p * q) a b = crossingAux w q (p.symm a) (p.symm b) := by
  induction w generalizing q with
  | nil => rfl
  | cons l w ih =>
    simp only [crossingAux, mul_assoc, ih]
    exact congrArg (· + _) (if_congr (by simp only [Perm.mul_apply, Equiv.symm_apply_eq]) rfl rfl)

/-- The crossings of a word followed by another. -/
theorem crossingAux_append (u v : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) (a b : Fin n) :
    crossingAux (u ++ v) p a b = crossingAux u p a b +
      crossingAux v (p * toPerm n (mk n (FreeGroup.mk u))) a b := by
  induction u generalizing p with
  | nil =>
    have h : mk n (FreeGroup.mk []) = 1 := map_one (mk n)
    rw [List.nil_append, h, map_one, mul_one]
    exact (zero_add _).symm
  | cons l u ih =>
    have hl : mk n (FreeGroup.mk (l :: u)) = mk n (FreeGroup.mk [l]) * mk n (FreeGroup.mk u) := by
      rw [← map_mul, FreeGroup.mul_mk]
      rfl
    have hp : toPerm n (mk n (FreeGroup.mk [l])) = adjSwap n l.1 := by
      obtain ⟨i, b⟩ := l
      cases b
      · exact (congrArg (toPerm n) (map_inv (mk n) (FreeGroup.of i))).trans (toPerm_σ_inv i)
      · exact toPerm_σ i
    rw [List.cons_append, crossingAux, crossingAux, ih, hl, map_mul, hp, mul_assoc, add_assoc]

/-- Every braid is spelled by a word. -/
theorem exists_crossingWord (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk w) = β := by
  obtain ⟨x, rfl⟩ := mk_surjective n β
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- The signed number of crossings of a braid between the strands that start at the positions `a`
and `b`. -/
noncomputable def strandCrossings (β : BraidGroup n) (a b : Fin n) : ℤ :=
  crossing (exists_crossingWord β).choose a b

/-- The crossings are counted on any word. -/
theorem strandCrossings_mk (w : List (Fin (n - 1) × Bool)) (a b : Fin n) :
    strandCrossings (mk n (FreeGroup.mk w)) a b = crossing w a b :=
  Export.crossing_congr (exists_crossingWord (mk n (FreeGroup.mk w))).choose_spec a b

/-- The crossing numbers are symmetric in the two strands. -/
theorem strandCrossings_comm (β : BraidGroup n) (a b : Fin n) :
    strandCrossings β a b = strandCrossings β b a :=
  crossing_comm _ a b

/-- The trivial braid has no crossings. -/
theorem strandCrossings_one (a b : Fin n) : strandCrossings (1 : BraidGroup n) a b = 0 :=
  (congrArg (strandCrossings · a b) (map_one (mk n)).symm).trans (strandCrossings_mk [] a b)

/-- In a product the strands cross first in the one braid and then, at the positions where they have
arrived, in the other. -/
theorem strandCrossings_mul (α β : BraidGroup n) (a b : Fin n) :
    strandCrossings (α * β) a b = strandCrossings α a b +
      strandCrossings β ((toPerm n α).symm a) ((toPerm n α).symm b) := by
  obtain ⟨u, rfl⟩ := exists_crossingWord α
  obtain ⟨v, rfl⟩ := exists_crossingWord β
  rw [← map_mul, FreeGroup.mul_mk, strandCrossings_mk, strandCrossings_mk, strandCrossings_mk]
  refine (crossingAux_append u v 1 a b).trans ?_
  rw [one_mul]
  exact congrArg (_ + ·) ((congrArg (crossingAux v · a b) (mul_one _).symm).trans
    (crossingAux_mul v _ 1 a b))

/-- The crossing numbers of pure braids add up. -/
theorem strandCrossings_mul_of_mem {α : BraidGroup n} (h : α ∈ PureBraidGroup n)
    (β : BraidGroup n) (a b : Fin n) :
    strandCrossings (α * β) a b = strandCrossings α a b + strandCrossings β a b := by
  rw [strandCrossings_mul, PureBraidGroup.mem_iff.1 h]
  rfl

/-- A pure braid conjugated by another braid has the crossings of the strands that arrive there. -/
theorem strandCrossings_conj (α : BraidGroup n) {β : BraidGroup n} (h : β ∈ PureBraidGroup n)
    (a b : Fin n) : strandCrossings (α * β * α⁻¹) a b =
      strandCrossings β ((toPerm n α).symm a) ((toPerm n α).symm b) := by
  have h1 := strandCrossings_mul α α⁻¹ a b
  rw [mul_inv_cancel, strandCrossings_one] at h1
  rw [mul_assoc, strandCrossings_mul, strandCrossings_mul_of_mem h]
  linarith

/-- A full twist of two neighbouring strands has two crossings between these and no others. -/
theorem strandCrossings_σ_sq (i : Fin (n - 1)) (a b : Fin n) :
    strandCrossings (σ i ^ 2) a b =
      if (a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i) then 2 else 0 := by
  have h : σ i ^ 2 = mk n (FreeGroup.mk [(i, true), (i, true)]) :=
    (sq _).trans (map_mul (mk n) (FreeGroup.of i) (FreeGroup.of i)).symm
  rw [h, strandCrossings_mk]
  simp only [crossing, crossingAux, Perm.one_apply, one_mul, adjSwap, swap_apply_left,
    swap_apply_right, Fin.ext_iff, if_true, add_zero]
  split_ifs <;> omega

/-- **A full twist of two strands** has two crossings between these and no others. -/
theorem strandCrossings_A {s t : Fin n} (hst : s < t) (a b : Fin n) :
    strandCrossings (PureBraidGroup.A s t) a b =
      if (a = s ∧ b = t) ∨ (a = t ∧ b = s) then 2 else 0 := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  obtain ⟨d, rfl⟩ : ∃ d, t = s + 1 + d := ⟨t - (s + 1), by simp [Fin.lt_def] at hst; omega⟩
  clear hst
  induction d generalizing a b with
  | zero =>
    have h := PureBraidGroup.A_adjacent (n := n) ⟨s, by omega⟩
    refine (congrArg (strandCrossings · a b) h).trans ?_
    rw [strandCrossings_σ_sq]
    simp only [Fin.ext_iff, add_zero]
  | succ d ih =>
    have h := PureBraidGroup.A_succ_right (n := n) (s := ⟨s, hs⟩) (t := ⟨s + 1 + d, by omega⟩)
      (by simp [Fin.lt_def]; omega) (by simpa [add_assoc] using ht)
    refine (congrArg (strandCrossings · a b) h).trans ?_
    rw [strandCrossings_conj _ (PureBraidGroup.A_mem _ _), ih _ _ (by omega), toPerm_σ, adjSwap,
      symm_swap]
    refine if_congr (or_congr (and_congr ?_ ?_) (and_congr ?_ ?_)) rfl rfl <;>
    · rw [swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end Braid
