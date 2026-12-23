/-
The map of the box model of a node into its star chart.
-/
import Canon.Bridge.Proofs.Clasper.Model.Scalar
import Canon.Bridge.Proofs.Clasper.Model.Triangular
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.StdTube

/-!
# The box model of a node in the star chart

In the box model a node is three boxes along the coordinate axes; in a star chart it is a disc
with three bands, with a height over it.  The map `Clasper.ModelBridge.nodeMap` squeezes the
middle cube, follows it by the projection along the diagonal of the cube and, on each arm,
straightens the skew coordinates and compresses the arm into the strip at its slot.

The four stages commute with the turns of coordinates at a node, which become the rotations to
the slots.

## Main results

* `Clasper.ModelBridge.region_subset_nodeNhd`: the model lies in the neighbourhood `nodeNhd`.
* `Clasper.ModelBridge.nodeMap_nodeTurn`: the map carries turns to rotations to the slots.
* `Clasper.ModelBridge.injOn_patch_armShear`: the straightening is injective.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (nodeTurn)
open Canon.ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)

/-! ### The stages -/

/-- The squeeze and stretch of the three coordinates. -/
def stretchAll (p : V) : V := !₂[stretch (p 0), stretch (p 1), stretch (p 2)]

/-- The straightening of the skew coordinates along the first arm. -/
def armShear (p : V) : V :=
  !₂[p 0 + ramp (p 0) * ((p 1 + ramp (p 0) * p 2 + p 2) / 2 + 2), p 1 + ramp (p 0) * p 2, p 2]

/-- The coordinate along the first slot, in units of `reach`. -/
def along (p : V) : ℝ := p 0 - (p 1 + p 2) / 2

/-- The coordinate across the first slot, in units of `breadth`. -/
def across (p : V) : ℝ := p 1 - p 2

/-- The narrowing of the coordinate across an arm. -/
def narrow (x y : ℝ) : ℝ :=
  (1 - step (21 / 20) (213 / 200) x) * y + step (21 / 20) (213 / 200) x * clamp (8 / 5) (17 / 10) y

/-- The compression of the first arm: the diagonal coordinate is kept. -/
def compress (p : V) : V :=
  !₂[p 0 + 2 / 3 * (nodeU (along p) - along p),
    p 1 - 1 / 3 * (nodeU (along p) - along p) + (narrow (along p) (across p) - across p) / 2,
    p 2 - 1 / 3 * (nodeU (along p) - along p) - (narrow (along p) (across p) - across p) / 2]

/-- The node model in the squeezed coordinates. -/
def nodeStages (p : V) : V := patch compress (patch armShear (stretchAll p))

/-- The projection of space to the plane of a node along the diagonal, with the height along it. -/
def starOf (p : V) : ℝ × ℂ :=
  ((p 0 + p 1 + p 2) / 100, ⟨reach * along p, breadth * across p⟩)

/-- The map of the box model of a node into its star chart. -/
def nodeMap (p : V) : ℝ × ℂ := starOf (nodeStages p)

/-- A neighbourhood of the box model of a node. -/
def nodeNhd : Set V :=
  {p | (∀ i, p i < 61 / 10) ∧ ∀ i j, i ≠ j → p i < 103 / 50 ∨ p j < 103 / 50}

/-- At most one coordinate is large, and none is very negative. -/
def IsSpread (p : V) : Prop :=
  (∀ i, -101 / 100 < p i) ∧ ∀ i j, i ≠ j → p i < 101 / 100 ∨ p j < 101 / 100

theorem isOpen_nodeNhd : IsOpen nodeNhd := by
  have hc : ∀ i : Fin 3, Continuous fun p : V => p i := fun i =>
    (Canon.UnknotTube.contDiff_coord i).continuous
  have h : nodeNhd = (⋂ i, {p : V | p i < 61 / 10}) ∩
      ⋂ i, ⋂ j, {p : V | i ≠ j → p i < 103 / 50 ∨ p j < 103 / 50} := by
    ext p; simp [nodeNhd]
  rw [h]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt (hc i) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij, ofPred_or] using
      (isOpen_lt (hc i) continuous_const).union (isOpen_lt (hc j) continuous_const)

/-- The model of a node lies in the neighbourhood. -/
theorem region_subset_nodeNhd : Canon.Clasper.Constituent.node.region ⊆ nodeNhd := by
  intro p hp
  simp only [Canon.Clasper.Constituent.region, mem_iUnion] at hp
  obtain ⟨k, q, ⟨h0, h1, h2⟩, rfl⟩ := hp
  have hb : ∀ i : Fin 3, i ≠ 0 → q i < 103 / 50 := fun i hi => by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · linarith [h1.2]
    · linarith [h2.2]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · show q (i - k) < 61 / 10
    by_cases hi : i - k = 0
    · rw [hi]; linarith [h0.2]
    · linarith [hb _ hi]
  · by_cases hi : i - k = 0
    · exact .inr (hb _ fun hj => hij ((sub_eq_zero.1 hi).trans (sub_eq_zero.1 hj).symm))
    · exact .inl (hb _ hi)

theorem nodeTurn_mem_nodeNhd {p : V} (hp : p ∈ nodeNhd) (k : Fin 3) :
    nodeTurn k p ∈ nodeNhd :=
  ⟨fun _ => hp.1 _, fun _ _ hij => hp.2 _ _ fun h => hij (sub_left_injective h)⟩

theorem IsSpread.nodeTurn {p : V} (hp : IsSpread p) (k : Fin 3) : IsSpread (nodeTurn k p) :=
  ⟨fun _ => hp.1 _, fun _ _ hij => hp.2 _ _ fun h => hij (sub_left_injective h)⟩

theorem isSpread_stretchAll {p : V} (hp : p ∈ nodeNhd) : IsSpread (stretchAll p) := by
  have hi : ∀ i, stretchAll p i = stretch (p i) := fun i => by fin_cases i <;> simp [stretchAll]
  refine ⟨fun i => by rw [hi]; exact neg_lt_stretch _, fun i j hij => ?_⟩
  have key : ∀ x, x < 103 / 50 → stretch x < 101 / 100 := fun x hx => by
    rw [stretch_eq_squeeze hx.le]
    exact (abs_lt.1 (abs_squeeze_lt x)).2
  rw [hi, hi]
  exact (hp.2 i j hij).imp (key _) (key _)

theorem stretchAll_nodeTurn (k : Fin 3) (p : V) :
    stretchAll (nodeTurn k p) = nodeTurn k (stretchAll p) := by
  have hi : ∀ q : V, ∀ i, stretchAll q i = stretch (q i) := fun q i => by
    fin_cases i <;> simp [stretchAll]
  ext i
  simp [hi, nodeTurn]

theorem nodeStages_nodeTurn (k : Fin 3) (p : V) :
    nodeStages (nodeTurn k p) = nodeTurn k (nodeStages p) := by
  simp [nodeStages, stretchAll_nodeTurn, patch_nodeTurn]

/-- The turns at a node become the rotations to the slots. -/
theorem starOf_nodeTurn (k : Fin 3) (p : V) : starOf (nodeTurn k p) = slotRot k (starOf p) := by
  fin_cases k <;>
    (simp only [Fin.isValue, slotRot, starOf, nodeTurn, along, across, slotDir_eq_cases];
     refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp [reach, show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
        show (1 : Fin 3) - 2 = 2 from rfl] <;>
      field_simp <;>
      (try simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) <;> ring)

theorem nodeMap_nodeTurn (k : Fin 3) (p : V) : nodeMap (nodeTurn k p) = slotRot k (nodeMap p) := by
  rw [nodeMap, nodeMap, nodeStages_nodeTurn, starOf_nodeTurn]

/-! ### The straightening -/

/-- The coordinates after straightening are balanced: a point well out along the first slot is
not far across it. -/
def IsBalanced (p : V) : Prop :=
  ∀ k, 26 / 25 < along (nodeTurn (-k) p) → |across (nodeTurn (-k) p)| < 207 / 100

theorem armShear_eq_self {q : V} (h : q 0 ≤ 21 / 10) : armShear q = q := by
  ext i; fin_cases i <;> simp [armShear, ramp_eq_zero h]

theorem armShear_off {q : V} (h : q ∉ {q : V | 21 / 10 < q 0}) : armShear q = q :=
  armShear_eq_self (not_lt.1 h)

/-- On a spread point the straightening is the copy at the large coordinate, if there is one. -/
theorem patch_armShear_eq {p : V} (hp : IsSpread p) {k : Fin 3} (hk : 101 / 100 ≤ p k) :
    patch armShear p = nodeTurn k (armShear (nodeTurn (-k) p)) := by
  refine patch_eq_turn k fun j hj => armShear_eq_self ?_
  rw [nodeTurn_apply_add, zero_add]
  rcases hp.2 j k hj with h | h <;> linarith

/-- Where no coordinate is large the straightening does nothing. -/
theorem patch_armShear_eq_self {p : V} (h : ∀ i, p i ≤ 21 / 10) : patch armShear p = p :=
  patch_eq_self fun j => armShear_eq_self (by rw [nodeTurn_apply_add, zero_add]; exact h j)

theorem across_lt_aux {p : V} (hp : IsSpread p) (ha : 26 / 25 < along (patch armShear p)) :
    |across (patch armShear p)| < 207 / 100 := by
  by_cases h : ∀ i, p i ≤ 21 / 10
  · rw [patch_armShear_eq_self h] at ha ⊢
    simp only [along, across, abs_lt] at ha ⊢
    obtain ⟨hl, hh⟩ := hp
    rcases hh 1 2 (by decide) with h12 | h12 <;> rcases hh 0 2 (by decide) with h02 | h02 <;>
      rcases hh 0 1 (by decide) with h01 | h01 <;>
      constructor <;> linarith [hl 0, hl 1, hl 2, h 0, h 1, h 2]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [not_le] at hk
    rw [patch_armShear_eq hp (k := k) (by linarith)] at ha ⊢
    have hs : ∀ j, j ≠ k → -101 / 100 < p j ∧ p j < 101 / 100 := fun j hj =>
      ⟨hp.1 j, (hp.2 j k hj).resolve_right (by linarith)⟩
    have ht0 : 0 ≤ ramp (p k) := step_nonneg
    have ht1 : ramp (p k) ≤ 1 := step_le_one
    fin_cases k <;>
      simp [along, across, abs_lt, nodeTurn, armShear, show (0 : Fin 3) - 1 = 2 from rfl,
        show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at ha hk ht0 ht1 ⊢
    · obtain ⟨a1, a2⟩ := hs 1 (by decide)
      obtain ⟨b1, b2⟩ := hs 2 (by decide)
      constructor <;> nlinarith
    · obtain ⟨a1, a2⟩ := hs 2 (by decide)
      obtain ⟨b1, b2⟩ := hs 0 (by decide)
      constructor <;> nlinarith
    · obtain ⟨a1, a2⟩ := hs 0 (by decide)
      obtain ⟨b1, b2⟩ := hs 1 (by decide)
      constructor <;> nlinarith

theorem isBalanced_patch_armShear {p : V} (hp : IsSpread p) : IsBalanced (patch armShear p) := by
  intro k
  rw [← patch_nodeTurn]
  exact across_lt_aux (hp.nodeTurn (-k))

theorem injOn_patch_armShear : InjOn (patch armShear) {p | IsSpread p} := by
  refine injOn_patch (Z := {q | 21 / 10 < q 0})
    (T := {q | 21 / 10 < q 0 ∧ |q 1| < 101 / 100 ∧ |q 2| < 101 / 100})
    (fun q hq => armShear_off hq) ?_ ?_ ?_ ?_ ?_
  · intro p hp q hq h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [armShear] at h0 h1 h2
    have e0 : p 0 = q 0 := by
      have key : ∀ r : V, |r 1| < 101 / 100 → |r 2| < 101 / 100 →
          0 < (r 1 + ramp (r 0) * r 2 + r 2) / 2 + 2 := fun r ha hb => by
        have : 0 ≤ ramp (r 0) := step_nonneg
        have : ramp (r 0) ≤ 1 := step_le_one
        rw [abs_lt] at ha hb
        nlinarith
      rw [h1] at h0
      have hm := key q hq.2.1 hq.2.2
      rw [← h2] at hm h0
      rcases lt_trichotomy (p 0) (q 0) with hlt | he | hlt
      · have hle : ramp (p 0) ≤ ramp (q 0) := monotone_step (by norm_num) hlt.le
        linarith [mul_le_mul_of_nonneg_right hle hm.le]
      · exact he
      · have hle : ramp (q 0) ≤ ramp (p 0) := monotone_step (by norm_num) hlt.le
        linarith [mul_le_mul_of_nonneg_right hle hm.le]
    rw [e0, h2] at h1
    ext i
    fin_cases i
    · exact e0
    · exact add_right_cancel h1
    · exact h2
  · rintro p hp k (hk : 21 / 10 < nodeTurn (-k) p 0)
    rw [nodeTurn_apply_add, zero_add] at hk
    have key : ∀ i : Fin 3, i ≠ 0 → |nodeTurn (-k) p i| < 101 / 100 := fun i hi => by
      rw [nodeTurn_apply_add, abs_lt]
      have := (hp.2 (i + k) k fun h => hi (add_eq_right.1 h)).resolve_right (by linarith)
      constructor <;> linarith [hp.1 (i + k)]
    exact ⟨by show _ < _; rw [nodeTurn_apply_add, zero_add]; exact hk, key 1 (by decide),
      key 2 (by decide)⟩
  · rintro q ⟨h0, h1, h2⟩
    have : 0 ≤ ramp (q 0) := step_nonneg
    have : ramp (q 0) ≤ 1 := step_le_one
    rw [abs_lt] at h1 h2
    show 21 / 10 < armShear q 0
    have hm : 0 ≤ (q 1 + ramp (q 0) * q 2 + q 2) / 2 + 2 := by nlinarith
    simp [armShear]
    nlinarith [mul_nonneg ‹0 ≤ ramp (q 0)› hm]
  · rintro p hp j k (hj : 21 / 10 < nodeTurn (-j) p 0) (hk : 21 / 10 < nodeTurn (-k) p 0)
    rw [nodeTurn_apply_add, zero_add] at hj hk
    by_contra h
    rcases hp.2 j k h with h' | h' <;> linarith
  · rintro p hp j k (hj : 21 / 10 < nodeTurn (-j) p 0)
      (hk : 21 / 10 < nodeTurn (-k) (patch armShear p) 0)
    rw [nodeTurn_apply_add, zero_add] at hj hk
    by_contra h
    rw [patch_armShear_eq hp (k := j) (by linarith)] at hk
    have ht0 : 0 ≤ ramp (p j) := step_nonneg
    have ht1 : ramp (p j) ≤ 1 := step_le_one
    have hs : ∀ i, i ≠ j → -101 / 100 < p i ∧ p i < 101 / 100 := fun i hi =>
      ⟨hp.1 i, (hp.2 i j hi).resolve_right (by linarith)⟩
    fin_cases j <;> fin_cases k <;>
      first
        | exact h rfl
        | (simp [nodeTurn, armShear, show (0 : Fin 3) - 1 = 2 from rfl,
            show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl,
            show (2 : Fin 3) + 2 = 1 from rfl] at hk ht0 ht1
           first
             | nlinarith [hs 1 (by decide), hs 2 (by decide)]
             | nlinarith [hs 2 (by decide), hs 0 (by decide)]
             | nlinarith [hs 0 (by decide), hs 1 (by decide)])

end Clasper.ModelBridge
