/-
The rows of branches between the events of the tilted drawing of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Order
import Canon.Homfly.GraphBasis.Proofs.Pairing.Word

/-!
# The rows between the events

Between two events of a hole its branches form one of five rows, those of the rows of ends in the
word, and in a slab with one event of a hole they are a pair and the branches on its two sides.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.branchTip`: the colour and the direction of a branch.
* `SkeinStructure.GraphBasis.Pairing.stageRow`, `stageEnds`, `IsStage`: the five rows.
* `SkeinStructure.GraphBasis.Pairing.linkLeft`, `linkPair`, `linkRight`: the slab of an event.

## Main results

* `SkeinStructure.GraphBasis.Pairing.mem_stageRow_of_mem`, `pairwise_stageRow`: the branches at a
  height of a stage and their order.
* `SkeinStructure.GraphBasis.Pairing.linkParts_spec`: the slab of an event.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set
open Canon (TangleEnd)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

universe u

variable {C : Type u} {G : ℕ} {c : ℝ}

/-- The colour and the direction of a branch. -/
def branchTip (row : List (TangleEnd C)) (l m : Fin G → C) :
    PairingBranch G row.length → TangleEnd C
  | .leg i => row.get i
  | .loop j e => (l j, e)
  | .hook j e => (m j, !e)

/-- The ends of a hole in each of the five rows. -/
def stageEnds : ℕ → C × C → List (TangleEnd C)
  | 0 => lowerFeet
  | 1 => hookEnds
  | 2 => rightEnds
  | 3 => leftEnds
  | _ => upperFeet

variable {n : ℕ}

/-- The branches of a hole in each of the five rows, from the left. -/
def stageRow (k : ℕ) (j : Fin G) : List (PairingBranch G n) :=
  match k with
  | 0 => [.loop j false, .loop j true]
  | 1 => [.loop j false, .hook j false, .hook j true, .loop j true]
  | 2 => [.loop j false, .hook j false, .loop j true, .hook j true]
  | 3 => [.hook j false, .loop j false, .loop j true, .hook j true]
  | _ => [.hook j false, .hook j true]

/-- The branches left of the event `k + 1` of a hole. -/
def linkLeft (k : ℕ) (j : Fin G) : List (PairingBranch G n) :=
  match k with
  | 0 => [.loop j false]
  | 1 => [.loop j false, .hook j false]
  | 2 => []
  | _ => [.hook j false]

/-- The pair of the event `k + 1` of a hole, from the left below it. -/
def linkPair (k : ℕ) (j : Fin G) : PairingBranch G n × PairingBranch G n :=
  match k with
  | 0 => (.hook j false, .hook j true)
  | 1 => (.hook j true, .loop j true)
  | 2 => (.loop j false, .hook j false)
  | _ => (.loop j false, .loop j true)

/-- The branches right of the event `k + 1` of a hole. -/
def linkRight (k : ℕ) (j : Fin G) : List (PairingBranch G n) :=
  match k with
  | 0 => [.loop j true]
  | 1 => []
  | 2 => [.loop j true, .hook j true]
  | _ => [.hook j true]

/-- All branches at a hole in the slab of one of its events. -/
def linkMembers (k : ℕ) (j : Fin G) : List (PairingBranch G n) :=
  linkLeft k j ++ [(linkPair k j).1, (linkPair k j).2] ++ linkRight k j

/-- The branches of a row are at their hole. -/
theorem group_of_mem_stageRow {k : ℕ} {j : Fin G} {x : PairingBranch G n}
    (hx : x ∈ stageRow k j) : x.group = n + j := by
  rcases k with _ | _ | _ | _ | k <;> simp [stageRow] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl <;> rfl

/-- The branches in a slab of an event are at their hole. -/
theorem group_of_mem_linkMembers {k : ℕ} {j : Fin G} {x : PairingBranch G n}
    (hx : x ∈ linkMembers k j) : x.group = n + j := by
  rcases k with _ | _ | _ | k <;> simp [linkMembers, linkLeft, linkPair, linkRight] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl <;> rfl

/-- All sides of the loop and the hook of a hole are among them. -/
theorem mem_linkMembers (k : ℕ) (j : Fin G) (e : Bool) :
    (.loop j e : PairingBranch G n) ∈ linkMembers k j ∧
      (.hook j e : PairingBranch G n) ∈ linkMembers k j := by
  rcases k with _ | _ | _ | k <;> cases e <;> simp [linkMembers, linkLeft, linkPair, linkRight]

/-- The ends of a row are those of the word. -/
theorem map_branchTip_stageRow (row : List (TangleEnd C)) (l m : Fin G → C) (k : ℕ) (j : Fin G) :
    (stageRow k j).map (branchTip row l m) = stageEnds k (l j, m j) := by
  rcases k with _ | _ | _ | _ | k <;> rfl

variable (hc : IsSmallTilt G c)

/-- The hole `j` shows its row `k` at the height `y`. -/
def IsStage (k : ℕ) (j : Fin G) (y : ℝ) : Prop :=
  y ∈ Icc (-(3 / 2)) (upperLevel G) ∧ event hc k j < y ∧ y < event hc (k + 1) j

/-- One branch is left of the other at a height at which both are. -/
def IsBefore (y : ℝ) (a b : PairingBranch G n) : Prop :=
  a.abscissa hc y < b.abscissa hc y

/-- The events of a hole come in order. -/
theorem event_lt_event (j : Fin G) :
    event hc 1 j < event hc 2 j ∧ event hc 2 j < event hc 3 j ∧ event hc 3 j < event hc 4 j := by
  obtain ⟨h1, h2, h3, h4⟩ := event_mem hc j
  exact ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h3.1], by linarith [h3.2, h4.1]⟩

/-- The branches of a row reach over the heights of its stage. -/
theorem spans_stageRow {k : ℕ} (hk : k ≤ 4) {j : Fin G} {y : ℝ} (hy : IsStage hc k j y)
    {x : PairingBranch G n} (hx : x ∈ stageRow k j) : y ∈ Icc (x.lo hc) x.hi := by
  obtain ⟨⟨h0, h1⟩, ha, hb⟩ := hy
  obtain ⟨h12, h23, h34⟩ := event_lt_event hc j
  have htop := loopTop_le j
  interval_cases k <;> simp [stageRow] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [PairingBranch.lo, PairingBranch.hi, Set.mem_Icc, event] at * <;>
    constructor <;> linarith

/-- Only the branches of its row are at a height of the stage. -/
theorem mem_stageRow_of_mem {k : ℕ} (hk : k ≤ 4) {j : Fin G} {y : ℝ} (hy : IsStage hc k j y)
    {x : PairingBranch G n} (hx : x.group = n + j) (hxy : y ∈ Icc (x.lo hc) x.hi) :
    x ∈ stageRow k j := by
  obtain ⟨-, ha, hb⟩ := hy
  cases x with
  | leg i => exact absurd hx (by simp only [PairingBranch.group]; omega)
  | loop j' e =>
    obtain rfl : j' = j := Fin.ext (by simp only [PairingBranch.group] at hx; omega)
    simp only [PairingBranch.lo, PairingBranch.hi, Set.mem_Icc] at hxy
    interval_cases k <;> simp only [event] at ha hb <;> cases e <;> simp [stageRow] <;>
      linarith [hxy.2]
  | hook j' e =>
    obtain rfl : j' = j := Fin.ext (by simp only [PairingBranch.group] at hx; omega)
    simp only [PairingBranch.lo, PairingBranch.hi, Set.mem_Icc] at hxy
    interval_cases k <;> simp only [event] at ha hb <;> cases e <;> simp [stageRow] <;>
      linarith [hxy.1]

/-- The row of a stage is in its order. -/
theorem pairwise_stageRow {k : ℕ} (hk : k ≤ 4) {j : Fin G} {y : ℝ} (hy : IsStage hc k j y) :
    (stageRow (n := n) k j).Pairwise (IsBefore hc y) := by
  obtain ⟨⟨h0, h1⟩, ha, hb⟩ := hy
  obtain ⟨h12, h23, h34⟩ := event_lt_event hc j
  interval_cases k <;> simp only [event] at ha hb h12 h23 h34 <;>
    simp only [stageRow, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
      implies_true, IsBefore]
  · exact abscissa_loop_lt hc j ⟨h0, by linarith⟩
  · have hI : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) := ⟨ha.le, by linarith⟩
    exact ⟨⟨abscissa_loop_hook hc j false hI (Or.inl (by linarith)),
      abscissa_loop_hook hc j true hI (Or.inr rfl), abscissa_loop_lt hc j ⟨h0, by linarith⟩⟩,
      ⟨abscissa_hook_lt hc j ⟨ha, h1⟩, abscissa_hook_loop hc j false hI (Or.inr rfl)⟩,
      abscissa_hook_loop hc j true hI (Or.inl hb)⟩
  · have hI : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) := ⟨by linarith, by linarith⟩
    exact ⟨⟨abscissa_loop_hook hc j false hI (Or.inl (by linarith)),
      abscissa_loop_lt hc j ⟨h0, by linarith⟩, abscissa_loop_hook hc j true hI (Or.inr rfl)⟩,
      ⟨abscissa_hook_loop hc j false hI (Or.inr rfl), abscissa_hook_lt hc j ⟨by linarith, h1⟩⟩,
      abscissa_loop_lt_hook_of_gt hc j ⟨ha, by linarith⟩⟩
  · have hI : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) := ⟨by linarith, by linarith⟩
    exact ⟨⟨abscissa_hook_lt_loop_of_gt hc j ⟨ha, hb.le⟩,
      abscissa_hook_loop hc j false hI (Or.inr rfl), abscissa_hook_lt hc j ⟨by linarith, h1⟩⟩,
      ⟨abscissa_loop_lt hc j ⟨h0, hb⟩, abscissa_loop_hook hc j true hI (Or.inr rfl)⟩,
      abscissa_loop_lt_hook_of_gt hc j ⟨by linarith, by linarith⟩⟩
  · exact abscissa_hook_lt hc j ⟨by linarith, h1⟩

/-- In the slab of an event the branches outside its pair run through, the left ones left of the
pair and the right ones right of it. -/
theorem linkParts_spec {k : ℕ} (hk : k < 4) (j : Fin G) {y : ℝ}
    (hy : y ∈ Icc (cutLevel G k) (cutLevel G (k + 1))) :
    (linkLeft (n := n) k j ++ linkRight k j).Pairwise (IsBefore hc y) ∧
      (∀ x ∈ linkLeft (n := n) k j ++ linkRight k j, y ∈ Icc (x.lo hc) x.hi) ∧
      (∀ x ∈ linkLeft (n := n) k j, ∀ z ∈ [(linkPair k j).1, (linkPair k j).2],
        y ∈ Icc (z.lo hc) z.hi → IsBefore hc y x z) ∧
      ∀ z ∈ [(linkPair (n := n) k j).1, (linkPair k j).2], ∀ x ∈ linkRight k j,
        y ∈ Icc (z.lo hc) z.hi → IsBefore hc y z x := by
  have hG : G ≠ 0 := (Nat.zero_lt_of_lt j.2).ne'
  obtain ⟨e1, e2, e3, e4⟩ := event_mem hc j
  have hY := four_le_upperLevel G
  obtain ⟨hlo, hhi⟩ := hy
  simp only [event] at e1 e2 e3 e4
  interval_cases k <;> simp only [cutLevel, hG, if_false] at hlo hhi <;>
    simp [linkLeft, linkRight, linkPair, IsBefore, PairingBranch.lo, PairingBranch.hi]
  · refine ⟨abscissa_loop_lt hc j ⟨by linarith, by linarith [e4.1]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith
    · linarith [e4.1]
    all_goals intro hb _
    · exact abscissa_loop_hook hc j false ⟨hb, by linarith [e4.1]⟩ (Or.inl (by linarith [e3.1]))
    · exact abscissa_loop_hook hc j true ⟨hb, by linarith [e4.1]⟩ (Or.inr rfl)
    · exact abscissa_hook_loop hc j false ⟨hb, by linarith [e4.1]⟩ (Or.inr rfl)
    · exact abscissa_hook_loop hc j true ⟨hb, by linarith [e4.1]⟩ (Or.inl (by linarith [e2.1]))
  · have hI : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) :=
      ⟨by linarith [e1.2], by linarith [e4.1]⟩
    refine ⟨abscissa_loop_hook hc j false hI (Or.inl (by linarith [e3.1])),
      ⟨⟨by linarith, hI.2⟩, hI.1, by linarith⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals intro _ _
    · exact abscissa_loop_hook hc j true hI (Or.inr rfl)
    · exact abscissa_loop_lt hc j ⟨by linarith, by linarith [e4.1]⟩
    · exact abscissa_hook_lt hc j ⟨by linarith [e1.2], by linarith⟩
    · exact abscissa_hook_loop hc j false hI (Or.inr rfl)
  · have hI : y ∈ Icc (hookBottomHeight hc j) (loopTop G j) :=
      ⟨by linarith [e1.2], by linarith [e4.1]⟩
    refine ⟨abscissa_loop_lt_hook_of_gt hc j ⟨by linarith [e2.2], hI.2⟩,
      ⟨⟨by linarith, hI.2⟩, hI.1, by linarith⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals intro _ _
    · exact abscissa_loop_lt hc j ⟨by linarith, by linarith [e4.1]⟩
    · exact abscissa_loop_hook hc j true hI (Or.inr rfl)
    · exact abscissa_hook_loop hc j false hI (Or.inr rfl)
    · exact abscissa_hook_lt hc j ⟨by linarith [e1.2], by linarith⟩
  · refine ⟨abscissa_hook_lt hc j ⟨by linarith [e1.2], by linarith⟩,
      ⟨by linarith [e1.2], by linarith⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals intro _ ht
    · exact abscissa_hook_lt_loop_of_gt hc j ⟨by linarith [e3.2], ht⟩
    · exact abscissa_hook_loop hc j false ⟨by linarith [e1.2], ht⟩ (Or.inr rfl)
    · exact abscissa_loop_hook hc j true ⟨by linarith [e1.2], ht⟩ (Or.inr rfl)
    · exact abscissa_loop_lt_hook_of_gt hc j ⟨by linarith [e2.2], ht⟩

end SkeinStructure.GraphBasis.Pairing

end
