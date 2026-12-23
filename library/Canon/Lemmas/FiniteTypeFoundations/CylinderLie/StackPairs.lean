/-
The clasps of one frame stacked on another.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames

/-!
# Stacked frames

When the frame of a family of leaves is stacked on that of another, the arc that the product shares
carries the leaves round its bottom in the upper frame through the clasps of the lower one: each
clasp with a top arc of the lower frame becomes a clasp with these leaves, the nearer first, and
one with the top arc.  These clasps differ from those of the frame of both families by clasps of
leaves of different families only.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.stackPairs`, `stackBraid`.

## Main results

* `FiniteTypeFoundations.CylinderLie.stackBraid_mem_normalClosure`: the difference from the frame
  of both families.
-/

open Braid Braid.PureBraidGroup
open FiniteTypeFoundations

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m n : ℕ}

/-- The strands over which the product arc `i` of the lower frame goes on: the legs of the upper
leaves round the bottom arc `i` and the top arc. -/
def throughStrands (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) (i : Fin g) :
    List ℕ :=
  (((List.finRange n).flatMap fun b =>
    bottomStrands i (Fin.natAdd m b) (besideSites col col' (Fin.natAdd m b))).map Prod.snd) ++
      [2 * (g + (m + n) + i.val)]

/-- The strands of the lower frame clasped with what the product arc `i` goes on over. -/
def intoStrands (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) (i : Fin g) :
    List ℕ :=
  (2 * i.val + 1) :: ((List.finRange m).flatMap fun a =>
    topStrands i (Fin.castAdd n a) (besideSites col col' (Fin.castAdd n a))).map Prod.fst

/-- The pairs of strands clasped in the frame at `col'` stacked on that at `col`. -/
def stackPairs (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) : List (ℕ × ℕ) :=
  ((List.finRange (m + n)).flatMap fun a => pairStrands a (besideSites col col' a)) ++
    (List.finRange g).reverse.flatMap fun i : Fin g =>
      ((List.finRange m).flatMap fun a =>
        bottomStrands i (Fin.castAdd n a) (besideSites col col' (Fin.castAdd n a))) ++
      ((intoStrands col col' i).flatMap fun p =>
        (throughStrands col col' i).map fun q => (p, q)) ++
      (List.finRange n).flatMap fun b =>
        topStrands i (Fin.natAdd m b) (besideSites col col' (Fin.natAdd m b))

/-- The braid of stacked frames. -/
def stackBraid (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) :
    ↥(PureBraidGroup (2 * (g + (m + n) + g))) :=
  ((stackPairs col col').reverse.map (claspBraid _)).prod

/-- The clasp joins no leaf of the first family to one of the second. -/
def uncrossed (g m n : ℕ) (pq : ℕ × ℕ) : Bool :=
  decide (¬((2 * g ≤ pq.1 ∧ pq.1 < 2 * (g + m)) ∧
    (2 * (g + m) ≤ pq.2 ∧ pq.2 < 2 * (g + (m + n)))))

/-- The clasps which join no two families are those of the frame of both. -/
theorem filter_stackPairs (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) :
    (stackPairs col col').filter (uncrossed g m n) = framePairs (besideSites col col') := by
  set C := besideSites col col' with hC
  have hU : ∀ a, C (Fin.castAdd n a) = (col a).move (Fin.castAdd n) := fun a =>
    Fin.addCases_left a
  have hV : ∀ b, C (Fin.natAdd m b) = (col' b).move (Fin.natAdd m) := fun b =>
    Fin.addCases_right b
  have hbot : ∀ i a pq, pq ∈ bottomStrands i a (C a) → pq.1 = 2 * i.val + 1 := by
    intro i a pq h
    cases hx : C a <;> simp only [hx, bottomStrands, List.not_mem_nil] at h
    split_ifs at h
    · rw [List.mem_singleton.1 h]
    · simp at h
  simp only [stackPairs, framePairs, List.filter_append, List.filter_flatMap, ← hC,
    flatMap_finRange_add]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (List.flatMap_congr fun i _ => ?_)
  · refine List.flatMap_congr fun a _ => List.filter_eq_self.2 fun pq h => ?_
    rw [hU] at h
    cases hx : col a <;> simp only [hx, LeafSite.move, pairStrands, List.not_mem_nil] at h
    rename_i b σ
    split_ifs at h
    · obtain rfl := List.mem_singleton.1 h
      simp [uncrossed, leafLeg]
    · simp at h
  · refine List.flatMap_congr fun a _ => List.filter_eq_self.2 fun pq h => ?_
    rw [hV] at h
    cases hx : col' a <;> simp only [hx, LeafSite.move, pairStrands, List.not_mem_nil] at h
    rename_i b σ
    split_ifs at h
    · obtain rfl := List.mem_singleton.1 h
      simp [uncrossed, leafLeg]
      omega
    · simp at h
  · have hq : ∀ q ∈ (((List.finRange n).flatMap fun b =>
        bottomStrands i (Fin.natAdd m b) (C (Fin.natAdd m b))).map Prod.snd),
        2 * (g + m) ≤ q ∧ q < 2 * (g + (m + n)) := by
      intro q h
      obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 h
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hpq
      rw [hV] at hb
      cases hx : col' b <;> simp only [hx, LeafSite.move, bottomStrands, List.not_mem_nil] at hb
      rename_i j σ
      split_ifs at hb
      · obtain rfl := List.mem_singleton.1 hb
        have := (!σ).toNat_le
        simp only [leafLeg, Fin.val_natAdd]
        omega
      · simp at hb
    have htop : ∀ a pq, pq ∈ topStrands i (Fin.castAdd n a) (C (Fin.castAdd n a)) →
        (2 * g ≤ pq.1 ∧ pq.1 < 2 * (g + m)) ∧ pq.2 = 2 * (g + (m + n) + i.val) := by
      intro a pq h
      rw [hU] at h
      cases hx : col a <;> simp only [hx, LeafSite.move, topStrands, List.not_mem_nil] at h
      rename_i j σ
      split_ifs at h
      · obtain rfl := List.mem_singleton.1 h
        have := σ.toNat_le
        simp only [leafLeg, Fin.val_castAdd, and_true]
        omega
      · simp at h
    have hfirst : (throughStrands col col' i).map (fun q => (2 * i.val + 1, q)) =
        ((List.finRange n).flatMap fun b =>
          bottomStrands i (Fin.natAdd m b) (C (Fin.natAdd m b))) ++
            [(2 * i.val + 1, 2 * (g + (m + n) + i.val))] := by
      simp only [throughStrands, ← hC, List.map_append, List.map_map, List.map_singleton]
      refine congrArg (· ++ _) ((List.map_congr_left fun pq hpq => ?_).trans (List.map_id _))
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hpq
      exact Prod.ext (hbot _ _ _ hb).symm rfl
    simp only [intoStrands, ← hC, List.flatMap_cons, List.filter_append, hfirst]
    have hkeep : ∀ (x : List (ℕ × ℕ)), (∀ pq ∈ x, uncrossed g m n pq = true) →
        x.filter (uncrossed g m n) = x := fun x hx => List.filter_eq_self.2 hx
    have hbU : ∀ a, (bottomStrands i (Fin.castAdd n a) (C (Fin.castAdd n a))).filter
        (uncrossed g m n) = bottomStrands i (Fin.castAdd n a) (C (Fin.castAdd n a)) := fun a =>
      hkeep _ fun pq h => by
        have := hbot _ _ _ h
        simp [uncrossed]
        omega
    have hbV : ∀ b, (bottomStrands i (Fin.natAdd m b) (C (Fin.natAdd m b))).filter
        (uncrossed g m n) = bottomStrands i (Fin.natAdd m b) (C (Fin.natAdd m b)) := fun b =>
      hkeep _ fun pq h => by
        have := hbot _ _ _ h
        simp [uncrossed]
        omega
    have htV : ∀ b, (topStrands i (Fin.natAdd m b) (C (Fin.natAdd m b))).filter
        (uncrossed g m n) = topStrands i (Fin.natAdd m b) (C (Fin.natAdd m b)) := fun b =>
      hkeep _ fun pq h => by
        rw [hV] at h
        cases hx : col' b <;> simp only [hx, LeafSite.move, topStrands, List.not_mem_nil] at h
        rename_i j σ
        split_ifs at h
        · obtain rfl := List.mem_singleton.1 h
          have := σ.toNat_le
          simp [uncrossed, leafLeg]
        · simp at h
    simp only [hbU, hbV, htV, List.filter_flatMap,
      hkeep [(2 * i.val + 1, 2 * (g + (m + n) + i.val))] fun pq h => by
        rw [List.mem_singleton.1 h]; simp [uncrossed]]
    have hmid : ((((List.finRange m).flatMap fun a =>
        topStrands i (Fin.castAdd n a) (C (Fin.castAdd n a))).map Prod.fst).flatMap fun p =>
          ((throughStrands col col' i).map fun q => (p, q)).filter (uncrossed g m n)) =
        (List.finRange m).flatMap fun a =>
          topStrands i (Fin.castAdd n a) (C (Fin.castAdd n a)) := by
      rw [List.flatMap_map]
      refine (List.flatMap_congr fun pq hpq => ?_).trans (List.flatMap_singleton' _)
      obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hpq
      obtain ⟨hp, hp'⟩ := htop a pq ha
      simp only [throughStrands, ← hC, List.map_append, List.filter_append]
      rw [List.filter_eq_nil_iff.2 fun x hx => by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hx
        simp [uncrossed, hp, hq q hq'], List.nil_append, List.map_singleton,
        List.filter_eq_self.2 fun x hx => by
          rw [List.mem_singleton.1 hx]; simp [uncrossed], ← hp']
    rw [hmid]
    simp only [List.append_assoc]

/-- A product of clasps does not see, modulo a normal subgroup, those which lie in it. -/
theorem prod_claspBraid_filter {N : ℕ} (H : Subgroup ↥(PureBraidGroup N)) [H.Normal]
    (p : ℕ × ℕ → Bool) (l : List (ℕ × ℕ))
    (hl : ∀ pq ∈ l, p pq = false → claspBraid N pq ∈ H) :
    (l.map (claspBraid N)).prod⁻¹ * ((l.filter p).map (claspBraid N)).prod ∈ H := by
  induction l with
  | nil => simp
  | cons pq l ih =>
    have ih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    cases hp : p pq
    · have h := hl pq List.mem_cons_self hp
      rw [List.filter_cons_of_neg (by simp [hp]), List.map_cons, List.prod_cons, mul_inv_rev,
        mul_assoc, ← mul_inv_cancel_left (l.map (claspBraid N)).prod
          ((l.filter p).map (claspBraid N)).prod, ← mul_assoc, ← mul_assoc]
      exact mul_mem (Subgroup.Normal.conj_mem' inferInstance _ (inv_mem h) _) ih
    · rw [List.filter_cons_of_pos (by simp [hp]), List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact ih

/-- **Stacked frames differ from the frame of both by crossed clasps.** -/
theorem stackBraid_mem_normalClosure (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) :
    (stackBraid col col')⁻¹ * frameBraid (besideSites col col') ∈ Subgroup.normalClosure
      {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) | ∃ a ∈ leafStrands g (m + n) 0 m,
        ∃ b ∈ leafStrands g (m + n) m (m + n), (z : BraidGroup _) = A a b} := by
  rw [stackBraid, frameBraid, ← filter_stackPairs, ← List.filter_reverse]
  refine prod_claspBraid_filter _ _ _ fun pq _ h => ?_
  simp only [uncrossed, decide_eq_false_iff_not, not_not] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  have hp : pq.1 < 2 * (g + (m + n) + g) ∧ pq.2 < 2 * (g + (m + n) + g) := by omega
  rw [claspBraid, dif_pos hp]
  refine inv_mem (x := (⟨_, A_mem _ _⟩ : ↥(PureBraidGroup _))) (Subgroup.subset_normalClosure ?_)
  refine ⟨⟨pq.1, hp.1⟩, ?_, ⟨pq.2, hp.2⟩, ?_, rfl⟩ <;>
    simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and] <;> omega

/-- The clasped strands of stacked frames are in increasing order and in range. -/
theorem lt_of_mem_stackPairs {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
    {pq : ℕ × ℕ} (h : pq ∈ stackPairs col col') :
    pq.1 < pq.2 ∧ pq.2 < 2 * (g + (m + n) + g) := by
  by_cases hu : uncrossed g m n pq = true
  · exact lt_of_mem_framePairs (filter_stackPairs col col' ▸ List.mem_filter.2 ⟨h, hu⟩)
  · simp only [uncrossed, decide_eq_true_eq, not_not] at hu
    omega

end FiniteTypeFoundations.CylinderLie

end
