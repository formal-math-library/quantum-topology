/-
The events of the tilted drawing of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Fans

/-!
# The events of the drawing

From the bottom come the lowest points of the hooks, the crossings with the right sides of the
loops, those with the left sides and the tops of the loops, each kind from the first hole to the
last, with levels between the kinds.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.hookBottom`, `hookBottomHeight`: the lowest point of a hook.
* `SkeinStructure.GraphBasis.Pairing.crossHeight`, `loopTop`: crossings and tops.
* `SkeinStructure.GraphBasis.Pairing.event`, `cutLevel`: all of them, and the levels between.

## Main results

* `SkeinStructure.GraphBasis.Pairing.strictMono_event`, `event_lt_cutLevel`, `cutLevel_lt_event`.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable {G : ℕ} {c : ℝ} (hc : IsSmallTilt G c)

/-- The parameter of the lowest point of a hook. -/
def hookBottom (j : Fin G) : ℝ := (exists_hookBottom hc j).choose

/-- The lowest point of a hook is inside it. -/
theorem hookBottom_mem (j : Fin G) : hookBottom hc j ∈ Ioo (0 : ℝ) 1 :=
  (exists_hookBottom hc j).choose_spec.1

/-- The lowest point is within a quarter of the width of the bottom of the middle. -/
theorem abs_hookBottom_lt (j : Fin G) : |2 * hookBottom hc j - 1| < hookWidth G / 4 :=
  (exists_hookBottom hc j).choose_spec.2.1

/-- Before its lowest point a hook falls. -/
theorem strictAntiOn_hookHeight (j : Fin G) :
    StrictAntiOn (hookHeight G c j) (Icc 0 (hookBottom hc j)) :=
  (exists_hookBottom hc j).choose_spec.2.2.2.1

/-- After its lowest point a hook rises. -/
theorem strictMonoOn_hookHeight (j : Fin G) :
    StrictMonoOn (hookHeight G c j) (Icc (hookBottom hc j) 1) :=
  (exists_hookBottom hc j).choose_spec.2.2.2.2

/-- The height of the lowest point of a hook. -/
def hookBottomHeight (j : Fin G) : ℝ := hookHeight G c j (hookBottom hc j)

/-- No point of a hook is below its lowest point. -/
theorem hookBottomHeight_le (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hookBottomHeight hc j ≤ hookHeight G c j s := by
  obtain ⟨h0, h1⟩ := hookBottom_mem hc j
  rcases le_total s (hookBottom hc j) with h | h
  · exact (strictAntiOn_hookHeight hc j).antitoneOn ⟨hs.1, h⟩ ⟨h0.le, le_rfl⟩ h
  · exact (strictMonoOn_hookHeight hc j).monotoneOn ⟨le_rfl, h1.le⟩ ⟨h, hs.2⟩ h

/-- The lowest points of the hooks come in the order of the holes. -/
theorem hookBottomHeight_lt_of_lt {i j : Fin G} (h : i < j) :
    hookBottomHeight hc i < hookBottomHeight hc j := by
  refine (hookBottomHeight_le hc i (Ioo_subset_Icc_self (hookBottom_mem hc j))).trans_lt ?_
  set s := hookBottom hc j
  have hY := four_le_upperLevel G
  have hsq : (2 * s - 1) ^ 2 < 1 / 4 := by
    have h1 := abs_hookBottom_lt hc j
    have := hookWidth_le (G := G)
    rw [← sq_abs]
    nlinarith [abs_nonneg (2 * s - 1)]
  have hst : stagger G i < stagger G j :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (stagger_add_le G h)
  have ho : hookOrdinate G i s < hookOrdinate G j s := by
    simp only [hookOrdinate]
    nlinarith [mul_pos (sub_pos.2 hst) (show (0 : ℝ) < 1 - (2 * s - 1) ^ 2 by linarith)]
  have hcut : ∀ k : Fin G, hookOrdinate G k s ≤ 3 / 4 * upperLevel G := fun k => by
    obtain ⟨h0, h1⟩ := stagger_mem G k
    simp only [hookOrdinate]
    nlinarith
  have hd : hookDepth G i s = hookDepth G j s := by
    simp only [hookDepth, smoothStep_of_le (show 3 / 4 * upperLevel G < 7 / 8 * upperLevel G by
      linarith) (hcut i), smoothStep_of_le (show 3 / 4 * upperLevel G < 7 / 8 * upperLevel G by
      linarith) (hcut j)]
  show hookHeight G c i s < hookHeight G c j s
  rw [hookHeight, hookHeight, hd]
  linarith

/-- The lowest points are near the line of the marks. -/
theorem hookBottomHeight_mem (j : Fin G) :
    hookBottomHeight hc j ∈ Ioo (-(1 / 100) : ℝ) (1 / 50) := by
  have hc1 := hc.two_mul_lt
  obtain ⟨-, hs⟩ := stagger_mem G j
  constructor
  · have h := abs_le.1 (abs_hookHeight_sub_le hc (j : ℕ) (hookBottom hc j))
    have := (hookOrdinate_mem G j (Ioo_subset_Icc_self (hookBottom_mem hc j))).1
    show _ < hookHeight G c j _
    linarith [h.1]
  · refine (hookBottomHeight_le hc j (s := 1 / 2) ⟨by norm_num, by norm_num⟩).trans_lt ?_
    have h := abs_le.1 (abs_hookHeight_sub_le hc (j : ℕ) (1 / 2))
    have ho : hookOrdinate G j (1 / 2) = stagger G j := by norm_num [hookOrdinate]
    linarith [h.2]

/-! ### Crossings and tops -/

/-- The cosine at which a loop passes the side `e` of its hook. -/
def crossCos (e : Bool) : ℝ := if e then 20 / 87 else 5 / 29

variable (G) in
/-- The height of the crossing of the loop of the hole `j` with the side `e` of its hook. -/
def crossHeight (e : Bool) (j : ℕ) : ℝ := -(3 / 2) + loopRise G j * √(1 - crossCos e ^ 2)

variable (G) in
/-- The height of the top of a loop. -/
def loopTop (j : ℕ) : ℝ := -(3 / 2) + loopRise G j

/-- The sines at the two crossings. -/
theorem crossSin_mem : √(1 - crossCos true ^ 2) ∈ Ioo (973 / 1000 : ℝ) (974 / 1000) ∧
    √(1 - crossCos false ^ 2) ∈ Ioo (985 / 1000 : ℝ) (986 / 1000) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [crossCos, if_true, Bool.false_eq_true, if_false] <;>
    first
      | (rw [Real.lt_sqrt (by norm_num)]; norm_num)
      | (rw [Real.sqrt_lt' (by norm_num)]; norm_num)

/-- The events of a hole from below: the lowest point of the hook, the two crossings and the top
of the loop, between a level below and one above all. -/
def event (k : ℕ) (j : Fin G) : ℝ :=
  match k with
  | 0 => -2
  | 1 => hookBottomHeight hc j
  | 2 => crossHeight G true j
  | 3 => crossHeight G false j
  | 4 => loopTop G j
  | _ => upperLevel G + 1

variable (G) in
/-- The levels between the four kinds of events, the first below and the last above them. -/
def cutLevel (k : ℕ) : ℝ :=
  if G = 0 then -(1 / 4) else
    match k with
    | 0 => -(1 / 4)
    | 1 => 1 / 2
    | 2 => 168 / 100
    | 3 => 173 / 100
    | _ => 19 / 10

/-- The bounds of each kind of event. -/
theorem event_mem (j : Fin G) :
    event hc 1 j ∈ Ioo (-(1 / 100) : ℝ) (1 / 50) ∧
      event hc 2 j ∈ Ioo (166 / 100 : ℝ) (1678 / 1000) ∧
      event hc 3 j ∈ Ioo (170 / 100 : ℝ) (172 / 100) ∧
      event hc 4 j ∈ Icc (175 / 100 : ℝ) (176 / 100) := by
  obtain ⟨h0, h1⟩ := stagger_mem G j
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := crossSin_mem
  refine ⟨hookBottomHeight_mem hc j, ?_, ?_, ?_⟩ <;>
    simp only [event, crossHeight, loopTop, loopRise, Set.mem_Ioo, Set.mem_Icc] <;>
    constructor <;> nlinarith

/-- Each kind of event comes in the order of the holes. -/
theorem strictMono_event {k : ℕ} (hk : k ∈ Icc 1 4) : StrictMono (event hc k) := fun i j h => by
  have hst : stagger G i < stagger G j :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (stagger_add_le G h)
  obtain ⟨⟨a0, -⟩, b0, -⟩ := crossSin_mem
  obtain ⟨h1, h4⟩ := hk
  interval_cases k
  · exact hookBottomHeight_lt_of_lt hc h
  all_goals simp only [event, crossHeight, loopTop, loopRise]; nlinarith

/-- A kind of event is above the level before it. -/
theorem cutLevel_lt_event {k : ℕ} (hk : k < 4) (j : Fin G) : cutLevel G k < event hc (k + 1) j := by
  obtain ⟨h1, h2, h3, h4⟩ := event_mem hc j
  have hG : G ≠ 0 := (Nat.zero_lt_of_lt j.2).ne'
  interval_cases k <;> simp only [cutLevel, hG, if_false] <;>
    linarith [h1.1, h2.1, h3.1, h4.1]

/-- A kind of event is below the level after it. -/
theorem event_lt_cutLevel {k : ℕ} (hk : k < 4) (j : Fin G) :
    event hc (k + 1) j < cutLevel G (k + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := event_mem hc j
  have hG : G ≠ 0 := (Nat.zero_lt_of_lt j.2).ne'
  interval_cases k <;> simp only [cutLevel, hG, if_false] <;>
    linarith [h1.2, h2.2, h3.2, h4.2]

/-- The bottom is below the first level. -/
theorem event_zero_lt_cutLevel (j : Fin G) : event hc 0 j < cutLevel G 0 := by
  have hG : G ≠ 0 := (Nat.zero_lt_of_lt j.2).ne'
  norm_num [event, cutLevel, hG]

/-- The levels are between the two coupons. -/
theorem cutLevel_mem (k : ℕ) : cutLevel G k ∈ Icc (-(1 / 4) : ℝ) (19 / 10) := by
  unfold cutLevel
  split_ifs
  · norm_num
  · split <;> norm_num

end SkeinStructure.GraphBasis.Pairing

end
