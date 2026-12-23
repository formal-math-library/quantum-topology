/-
The clasps of stacked frames as stages.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackedStages
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.StackPairs

/-!
# The stages of stacked frames

About the arc that two stacked frames share at `i` are the leaves of the lower frame round the
bottom arc `i`, what the arc is clasped with below and above, and the leaves of the upper frame
round the top arc `i`.

## Main definitions

* `FiniteTypeFoundations.markAt`, `FiniteTypeFoundations.CylinderLie.stageAt`.

## Main results

* `FiniteTypeFoundations.CylinderLie.stagesLower_stageAt`, `stagesUpper_stageAt`,
  `stagesStacked_stageAt`.
-/

open TangleB

noncomputable section

namespace FiniteTypeFoundations

/-- Signs, those at the positions in `P` marked. -/
def markAt : (ℕ → Bool) → List Bool → List (Bool × Bool)
  | _, [] => []
  | P, a :: M => (P 0, a) :: markAt (fun j => P (j + 1)) M

theorem map_snd_markAt : ∀ (P : ℕ → Bool) (M : List Bool), (markAt P M).map Prod.snd = M
  | _, [] => rfl
  | _, a :: M => congrArg (a :: ·) (map_snd_markAt _ M)

theorem selPos_markAt : ∀ (P : ℕ → Bool) (M : List Bool),
    selPos (markAt P M) = (List.range M.length).filter P
  | _, [] => rfl
  | P, a :: M => by
    have ih := selPos_markAt (fun j => P (j + 1)) M
    cases hP : P 0 <;>
      simp [markAt, selPos, hP, ih, List.range_succ_eq_map, List.filter_map,
        Function.comp_def]

/-- An increasing list of positions is the list of the marked ones. -/
theorem selPos_markAt_list {l : List ℕ} {M : List Bool} (hl : l.Pairwise (· < ·))
    (hb : ∀ j ∈ l, j < M.length) : selPos (markAt (fun j => decide (j ∈ l)) M) = l := by
  rw [selPos_markAt]
  have h₁ : ((List.range M.length).filter fun j => decide (j ∈ l)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  refine ((List.perm_ext_iff_of_nodup h₁.nodup hl.nodup).2 fun j => ?_).eq_of_pairwise
    (fun a b _ _ h h' => absurd h' (Nat.lt_asymm h)) h₁ hl
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨hb j h, h⟩⟩

namespace CylinderLie

variable {g m n : ℕ} (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n)

/-- The places, among the strands right of the arcs, of those which the shared arc `i` passes. -/
def throughPos (i : Fin g) : List ℕ :=
  (throughStrands col col' i).map (· - 2 * (g + m))

/-- The clasps about the arc that two stacked frames share at `i`. -/
def stageAt (i : ℕ) : Stage :=
  if h : i < g then
    { below := (List.finRange m).flatMap fun a => bottomStrands ⟨i, h⟩ a (col a)
      into := intoStrands col col' ⟨i, h⟩
      through := markAt (fun j => decide (j ∈ throughPos col col' ⟨i, h⟩)) (pairSigns (n + g))
      above := ((List.finRange n).flatMap fun b => topStrands ⟨i, h⟩ b (col' b)).map
        fun pq => (pq.1 - 2 * g, pq.2 - 2 * g) }
  else ⟨[], [], markAt (fun _ => false) (pairSigns (n + g)), []⟩

variable {col col'}

private theorem mem_bottom {i : Fin g} {a : Fin m} {x : LeafSite g m} {pq : ℕ × ℕ}
    (h : pq ∈ bottomStrands i a x) :
    ∃ σ, x = .bottom i σ ∧ pq = (2 * i.val + 1, leafLeg g a !σ) := by
  cases x <;> simp only [bottomStrands, List.not_mem_nil] at h
  rename_i j σ
  split_ifs at h with hj
  · exact ⟨σ, by rw [hj], List.mem_singleton.1 h⟩
  · simp at h

private theorem mem_top {i : Fin g} {a : Fin m} {x : LeafSite g m} {pq : ℕ × ℕ}
    (h : pq ∈ topStrands i a x) :
    ∃ σ, x = .top i σ ∧ pq = (leafLeg g a σ, 2 * (g + m + i.val)) := by
  cases x <;> simp only [topStrands, List.not_mem_nil] at h
  rename_i j σ
  split_ifs at h with hj
  · exact ⟨σ, by rw [hj], List.mem_singleton.1 h⟩
  · simp at h

/-- Leaves of the second family keep their clasps with the bottom arcs, further to the right. -/
private theorem bottomStrands_natAdd (i : Fin g) (b : Fin n) :
    bottomStrands i (Fin.natAdd m b) (besideSites col col' (Fin.natAdd m b)) =
      (bottomStrands i b (col' b)).map fun pq => (pq.1, pq.2 + 2 * m) := by
  rw [show besideSites col col' (Fin.natAdd m b) = (col' b).move (Fin.natAdd m) from
    Fin.addCases_right b]
  cases col' b <;> simp [LeafSite.move, bottomStrands]
  split_ifs <;> simp [leafLeg, Nat.mul_add, Nat.add_left_comm, Nat.add_comm]

/-- Leaves of the first family keep their clasps with the bottom arcs. -/
private theorem bottomStrands_castAdd (i : Fin g) (a : Fin m) :
    bottomStrands i (Fin.castAdd n a) (besideSites col col' (Fin.castAdd n a)) =
      bottomStrands i a (col a) := by
  rw [show besideSites col col' (Fin.castAdd n a) = (col a).move (Fin.castAdd n) from
    Fin.addCases_left a]
  cases col a <;> rfl

/-- Leaves of the first family keep their legs at the top arcs. -/
private theorem topStrands_castAdd (i : Fin g) (a : Fin m) :
    topStrands i a (col a) = ((topStrands i (Fin.castAdd n a)
      (besideSites col col' (Fin.castAdd n a))).map Prod.fst).map
        fun p => (p, 2 * (g + m + i.val)) := by
  rw [show besideSites col col' (Fin.castAdd n a) = (col a).move (Fin.castAdd n) from
    Fin.addCases_left a]
  cases col a <;> simp [LeafSite.move, topStrands]
  split_ifs <;> simp [leafLeg]

/-- Leaves of the second family keep their clasps with the top arcs, further to the right. -/
private theorem topStrands_natAdd (i : Fin g) (b : Fin n) :
    topStrands i (Fin.natAdd m b) (besideSites col col' (Fin.natAdd m b)) =
      (topStrands i b (col' b)).map fun pq => (pq.1 + 2 * m, pq.2 + 2 * m) := by
  rw [show besideSites col col' (Fin.natAdd m b) = (col' b).move (Fin.natAdd m) from
    Fin.addCases_right b]
  cases col' b <;> simp [LeafSite.move, topStrands]
  split_ifs <;> simp [leafLeg, Nat.mul_add, Nat.add_left_comm, Nat.add_comm]

/-- What the shared arc passes, from the clasps of the upper frame with the bottom arc. -/
private theorem throughPos_eq (i : Fin g) :
    throughPos col col' i =
      ((List.finRange n).flatMap fun b => (bottomStrands i b (col' b)).map fun pq => pq.2 - 2 * g)
        ++ [2 * (n + i.val)] := by
  simp only [throughPos, throughStrands, List.map_append, List.map_flatMap, bottomStrands_natAdd,
    List.map_map, List.map_singleton]
  refine congrArg₂ _ (List.flatMap_congr fun b _ => List.map_congr_left fun pq _ => ?_) ?_
  · simp
    omega
  · simp
    omega

private theorem lt_throughPos (i : Fin g) :
    ∀ j ∈ throughPos col col' i, j < 2 * (n + g) := by
  intro j hj
  rw [throughPos_eq] at hj
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hj
  rcases hj with ⟨b, -, pq, hpq, rfl⟩ | rfl
  · obtain ⟨σ, -, rfl⟩ := mem_bottom hpq
    have := (!σ).toNat_le
    simp [leafLeg]
    omega
  · omega

private theorem pairwise_throughPos (i : Fin g) :
    (throughPos col col' i).Pairwise (· < ·) := by
  rw [throughPos_eq, List.pairwise_append]
  refine ⟨List.pairwise_flatMap.2 ⟨fun b _ => ?_, ?_⟩, List.pairwise_singleton _ _, ?_⟩
  · cases col' b <;> simp [bottomStrands]
    split_ifs <;> simp
  · refine (List.pairwise_lt_finRange n).imp fun {b c} hbc x hx y hy => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    obtain ⟨σ, -, rfl⟩ := mem_bottom hp
    obtain ⟨τ, -, rfl⟩ := mem_bottom hq
    have := (!σ).toNat_le
    have := Fin.lt_def.1 hbc
    simp [leafLeg]
    omega
  · intro x hx y hy
    obtain ⟨b, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨σ, -, rfl⟩ := mem_bottom hp
    rw [List.mem_singleton.1 hy]
    have := (!σ).toNat_le
    simp [leafLeg]
    omega

theorem selPos_through {i : ℕ} (h : i < g) :
    selPos (stageAt col col' i).through = throughPos col col' ⟨i, h⟩ := by
  rw [stageAt, dif_pos h]
  exact selPos_markAt_list (pairwise_throughPos _) fun j hj => by
    simpa [length_pairSigns] using lt_throughPos _ j hj

/-- The stages lie on the strands left and right of the arcs. -/
theorem isOn_stageAt {i : ℕ} (h : i < g) :
    (stageAt col col' i).IsOn (pairSigns (g + m)) (pairSigns (n + g)) := by
  rw [stageAt, dif_pos h]
  refine ⟨fun pq hpq => ?_, fun p hp => ?_, map_snd_markAt _ _, fun pq hpq => ?_⟩
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hpq
    obtain ⟨σ, -, rfl⟩ := mem_bottom ha
    have := (!σ).toNat_le
    simp [leafLeg, length_pairSigns]
    omega
  · simp only [intoStrands, List.mem_cons, List.mem_map, List.mem_flatMap] at hp
    rcases hp with rfl | ⟨pq, ⟨a, -, ha⟩, rfl⟩
    · simp [length_pairSigns]; omega
    · obtain ⟨σ, -, rfl⟩ := mem_top ha
      have := σ.toNat_le
      simp [leafLeg, length_pairSigns]
      omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpq
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hx
    obtain ⟨σ, -, rfl⟩ := mem_top hb
    have := σ.toNat_le
    simp [leafLeg, length_pairSigns]
    omega

/-- The clasps of a family of arcs in decreasing order. -/
private theorem flatMap_range_reverse {β : Type*} (F : ℕ → List β) :
    (List.range g).reverse.flatMap F = (List.finRange g).reverse.flatMap fun i => F i.val := by
  rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.flatMap_map]

/-- **The lower clasps of the stages are those of the lower frame.** -/
theorem stagesLower_stageAt :
    ((List.finRange m).flatMap fun a => pairStrands a (col a)) ++
      stagesLower (2 * (g + m)) g (stageAt col col') = framePairs col := by
  rw [stagesLower, flatMap_range_reverse, framePairs]
  refine congrArg₂ _ rfl (List.flatMap_congr fun i _ => ?_)
  simp only [stageAt, dif_pos i.isLt, Fin.eta, intoStrands, List.map_cons, List.map_flatMap,
    List.singleton_append]
  refine congrArg₂ _ rfl (congrArg₂ _ (by simp; omega) (List.flatMap_congr fun a _ => ?_))
  rw [topStrands_castAdd (col' := col') i a, show 2 * (g + m) + 2 * i.val = 2 * (g + m + i.val)
    by omega]

/-- **The upper clasps of the stages are those of the upper frame**, among the strands right of
the first ones. -/
theorem stagesUpper_stageAt :
    (((List.finRange n).flatMap fun b => pairStrands b (col' b)).map fun pq =>
        (pq.1 + 2 * (g + m), pq.2 + 2 * (g + m))) ++
      stagesUpper (2 * (g + m)) g (stageAt col col') =
      (framePairs col').map fun pq => (pq.1 + 2 * (g + m), pq.2 + 2 * (g + m)) := by
  rw [stagesUpper, flatMap_range_reverse, framePairs, List.map_append]
  refine congrArg₂ _ rfl ((List.flatMap_congr fun i _ => ?_).trans List.map_flatMap.symm)
  rw [selPos_through i.isLt, Fin.eta, throughPos_eq, stageAt, dif_pos i.isLt, Fin.eta]
  simp only [List.map_append, List.map_flatMap, List.map_map, List.map_singleton,
    List.append_assoc]
  refine congrArg₂ _ (List.flatMap_congr fun b _ => List.map_congr_left fun pq hpq => ?_)
    (congrArg₂ _ (by simp; omega) (List.flatMap_congr fun b _ =>
      List.map_congr_left fun pq hpq => ?_))
  · obtain ⟨σ, -, rfl⟩ := mem_bottom hpq
    simp [leafLeg]
    omega
  · obtain ⟨σ, -, rfl⟩ := mem_top hpq
    simp [leafLeg]
    omega

/-- **The stages come to the clasps of stacked frames.** -/
theorem stagesStacked_stageAt :
    (((List.finRange m).flatMap fun a => pairStrands a (col a)) ++
        ((List.finRange n).flatMap fun b => pairStrands b (col' b)).map fun pq =>
          (pq.1 + 2 * m, pq.2 + 2 * m)) ++
      stagesStacked (2 * (g + m)) g (stageAt col col') = stackPairs col col' := by
  rw [stagesStacked, flatMap_range_reverse, stackPairs, flatMap_finRange_add]
  refine congrArg₂ _ (congrArg₂ _ (List.flatMap_congr fun a _ => ?_) ?_)
    (List.flatMap_congr fun i _ => ?_)
  · rw [show besideSites col col' (Fin.castAdd n a) = (col a).move (Fin.castAdd n) from
      Fin.addCases_left a]
    cases col a <;> simp [LeafSite.move, pairStrands]
    split_ifs with h₁ h₂ <;> simp_all [leafLeg] <;>
      simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_lt, -Fin.val_fin_le] at * <;> omega
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun b _ => ?_
    rw [show besideSites col col' (Fin.natAdd m b) = (col' b).move (Fin.natAdd m) from
      Fin.addCases_right b]
    cases col' b <;> simp [LeafSite.move, pairStrands]
    split_ifs <;> simp_all [leafLeg, Nat.mul_add, Nat.add_left_comm, Nat.add_comm]
  · rw [selPos_through i.isLt, Fin.eta]
    simp only [stageAt, dif_pos i.isLt, Fin.eta, bottomStrands_castAdd, topStrands_natAdd,
      List.map_flatMap, List.map_map, List.append_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ (List.flatMap_congr fun p _ => ?_)
      (List.flatMap_congr fun b _ => List.map_congr_left fun pq hpq => ?_))
    · rw [throughPos, List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have : 2 * (g + m) ≤ q := by
        simp only [throughStrands, List.map_flatMap, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_singleton, bottomStrands_natAdd] at hq
        rcases hq with ⟨b, -, x, ⟨y, hy, rfl⟩, rfl⟩ | rfl
        · obtain ⟨σ, -, rfl⟩ := mem_bottom hy
          simp [leafLeg]
          omega
        · omega
      simp
      omega
    · obtain ⟨σ, -, rfl⟩ := mem_top hpq
      simp [leafLeg]
      omega

end CylinderLie

end FiniteTypeFoundations

end
