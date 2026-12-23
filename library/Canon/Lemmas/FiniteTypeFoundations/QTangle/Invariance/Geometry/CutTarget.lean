import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.NodeThrough
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks
import Canon.Lemmas.Tangle.MarkMove

/-!
# The next point of a cut along a component

Let regular levels cut a tangle into windows that read the levels of a stack. At a parameter of a
component off the cuts, the next point of a cut in the direction of the component is found from the
window, the side of its node and the place. It does not change between two cuts; before a point of
a cut it is this point, and after it the successor of this point in the stack.

## Main definitions

* `FiniteTypeFoundations.DrawnTangle.IsCut`: levels that cut a tangle into the windows of a stack.
* `FiniteTypeFoundations.DrawnTangle.target`: the next point.

## Main results

* `FiniteTypeFoundations.DrawnTangle.IsCut.eventually_target`: no change off the cuts.
* `FiniteTypeFoundations.DrawnTangle.IsCut.eventually_target_cut`: the two sides of a cut.
-/

noncomputable section

namespace FiniteTypeFoundations.DrawnTangle

open Set Filter TangleB
open Kontsevich (Level)
open Kontsevich.CutWalk (slabRow)
open Diagram (Elementary simpleThrough simpleEnds)
open scoped Topology

variable {a c : ℕ}

/-- The picture of a level has the row of its slab, or vertical strands. -/
theorem row_eq_of_levelSlab (l : Level) :
    (∀ s, levelSlab l = some s → l.shape.row = slabRow s) ∧
      (levelSlab l = none →
        l.shape.row = List.replicate (Level.signList l.top).length .id) := by
  obtain ⟨⟨hT, hB⟩, -⟩ := orientedRow_through l.oriented
  rcases l with ⟨sh, top, bot, h₁, h₂, h₃⟩
  dsimp only at hT hB ⊢
  cases sh with
  | @crossing p t i hi =>
    refine ⟨fun s hs => ?_, fun hs => by simp [levelSlab] at hs⟩
    simp only [levelSlab, Option.some.injEq] at hs
    subst hs
    have hlen : (Level.signList top).length = i + 2 + (t.length - 1 - i) := by
      rw [hT]
      cases p <;> simp [Level.Shape.row, simpleEnds, Elementary.ends] <;> omega
    simp only [slabRow, Kontsevich.CutWalk.piece, Level.Shape.row, List.length_take,
      List.length_drop, List.length_map, hlen]
    rw [Nat.min_eq_left (by omega),
      show i + 2 + (t.length - 1 - i) - (i + 2) = t.length - 1 - i by omega]
  | @cap t i hi =>
    refine ⟨fun s hs => ?_, fun hs => by simp [levelSlab] at hs⟩
    simp only [levelSlab, Option.some.injEq] at hs
    subst hs
    have hlen : (Level.signList top).length = i + (t.length - 1 - i) := by
      rw [hT]
      simp [Level.Shape.row, simpleEnds, Elementary.ends]
    simp only [slabRow, Kontsevich.CutWalk.piece, Level.Shape.row, List.length_take,
      List.length_drop, List.length_map, hlen]
    rw [Nat.min_eq_left (by omega),
      show i + (t.length - 1 - i) - i = t.length - 1 - i by omega]
  | @cup t i hi =>
    refine ⟨fun s hs => ?_, fun hs => by simp [levelSlab] at hs⟩
    simp only [levelSlab, Option.some.injEq] at hs
    subst hs
    have hlen : (Level.signList bot).length = i + (t.length - 1 - i) := by
      rw [hB]
      simp [Level.Shape.row, simpleEnds, Elementary.ends]
    simp only [slabRow, Kontsevich.CutWalk.piece, Level.Shape.row, List.length_take,
      List.length_drop, List.length_map, hlen]
    rw [Nat.min_eq_left (by omega),
      show i + (t.length - 1 - i) - i = t.length - 1 - i by omega]
  | @move rev t i A B C hi =>
    refine ⟨fun s hs => by simp [levelSlab] at hs, fun _ => ?_⟩
    rw [hT]
    simp [Level.Shape.row, Kontsevich.CutWalk.simpleEnds_replicate_id]

/-- The levels `z j` cut the tangle into windows that read the levels `ls` between the top word `t`
and the bottom word `b`, with nothing above the first and below the last. -/
structure IsCut (T : TangleB a c) (t b : NonAssocWord Bool) (ls : List Level) (z : ℕ → ℝ) :
    Prop where
  /-- The levels form a stack. -/
  joins : ls.map Level.top ++ [b] = t :: ls.map Level.bottom
  /-- The cuts descend. -/
  lt : ∀ j < ls.length, z (j + 1) < z j
  /-- The last cut is inside the box. -/
  pos : 0 < z ls.length
  /-- The first cut is inside the box. -/
  lt_height : z 0 < T.height
  /-- Nothing is above the first cut. -/
  above : T.IsWordIn 0 T.width (z 0) T.height [] []
  /-- Nothing is below the last cut. -/
  below : T.IsWordIn 0 T.width 0 (z ls.length) [] []
  /-- The windows read the levels. -/
  window : ∀ j : Fin ls.length,
    T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (levelSlab ls[j]).toList
  /-- The cuts carry the directions. -/
  level : ∀ j ≤ ls.length, T.IsLevelWord 0 T.width (z j)
    (((QTangle.dirs t ls).getD j []).map not)

namespace IsCut

variable {T : TangleB a c} {t b : NonAssocWord Bool} {ls : List Level} {z : ℕ → ℝ}
  (hC : IsCut T t b ls z)

include hC

theorem anti {i j : ℕ} (hij : i < j) (hj : j ≤ ls.length) : z j < z i := by
  induction hij with
  | refl => exact hC.lt i (by omega)
  | step h ih => exact (hC.lt _ (by omega)).trans (ih (by omega))

theorem anti_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ls.length) : z j ≤ z i := by
  rcases hij.lt_or_eq with h | rfl
  · exact (hC.anti h hj).le
  · exact le_rfl

theorem mem_Ioo {j : ℕ} (hj : j ≤ ls.length) : 0 < z j ∧ z j < T.height :=
  ⟨hC.pos.trans_le (hC.anti_le hj le_rfl),
    (hC.anti_le (Nat.zero_le j) hj).trans_lt hC.lt_height⟩

/-- The node of a window, or a regular level with vertical strands. -/
theorem exists_node {j : ℕ} (hj : j < ls.length) : ∃ ζ, z (j + 1) < ζ ∧ ζ < z j ∧
    (∀ y ∈ Icc (z (j + 1)) (z j), y ≠ ζ → ∃ l, T.IsLevelWord 0 T.width y l) ∧
    ((∃ s, T.IsLayerAt 0 T.width ζ s ∧ (QTangle.rows ls).getD j [] = slabRow s) ∨
      ∃ l, T.IsLevelWord 0 T.width ζ l ∧
        (QTangle.rows ls).getD j [] = List.replicate l.length .id) := by
  have hw := hC.window ⟨j, hj⟩
  obtain ⟨hs, hn⟩ := row_eq_of_levelSlab ls[j]
  rw [QTangle.getD_rows hj]
  cases hl : levelSlab ls[j] with
  | some s =>
    simp only [Fin.getElem_fin, hl, Option.toList] at hw
    obtain ⟨ζ, h1, h2, h3, h4⟩ := hw.exists_layer_of_singleton
    exact ⟨ζ, h1, h2, h4, Or.inl ⟨s, h3, hs s hl⟩⟩
  | none =>
    simp only [Fin.getElem_fin, hl, Option.toList] at hw
    obtain ⟨ζ, hζ, hζ'⟩ := exists_between (hC.lt j hj)
    have hreg := hw.forall_isLevelWord_of_nil
    obtain ⟨l, hl'⟩ := hreg ζ ⟨hζ.le, hζ'.le⟩
    have hup : T.IsWordIn 0 T.width ζ (z j) [] [] :=
      isWordIn_nil fun y hy => ⟨hreg y ⟨hζ.le.trans hy.1, hy.2⟩, by simp⟩
    have he : l = ((QTangle.dirs t ls).getD j []).map not :=
      hup.isPath hζ'.le ((hC.mem_Ioo hj).1.le.trans hζ.le) (hC.mem_Ioo hj.le).2.le hl'
        (hC.level j hj.le)
    refine ⟨ζ, hζ, hζ', fun y hy _ => hreg y hy, Or.inr ⟨l, hl', ?_⟩⟩
    rw [hn hl, he, List.length_map, QTangle.getD_dirs_top hC.joins hj]

/-- The height of the node of a window. -/
def node (j : ℕ) : ℝ := if hj : j < ls.length then (hC.exists_node hj).choose else 0

theorem node_spec {j : ℕ} (hj : j < ls.length) :
    z (j + 1) < hC.node j ∧ hC.node j < z j ∧
    (∀ y ∈ Icc (z (j + 1)) (z j), y ≠ hC.node j → ∃ l, T.IsLevelWord 0 T.width y l) ∧
    ((∃ s, T.IsLayerAt 0 T.width (hC.node j) s ∧ (QTangle.rows ls).getD j [] = slabRow s) ∨
      ∃ l, T.IsLevelWord 0 T.width (hC.node j) l ∧
        (QTangle.rows ls).getD j [] = List.replicate l.length .id) := by
  simpa only [node, dif_pos hj] using (hC.exists_node hj).choose_spec

omit hC in
/-- The number of cuts above a height. -/
def cutsAbove (z : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℕ :=
  ((Finset.range (n + 1)).filter fun i => y < z i).card

theorem cutsAbove_window {j : ℕ} {y : ℝ} (hj : j < ls.length) (h1 : z (j + 1) < y)
    (h2 : y < z j) : cutsAbove z ls.length y = j + 1 := by
  rw [cutsAbove, show (Finset.range (ls.length + 1)).filter (fun i => y < z i) =
    Finset.range (j + 1) from ?_, Finset.card_range]
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hlt⟩ => ?_, fun hi => ⟨by omega, ?_⟩⟩
  · by_contra hge
    exact absurd hlt (not_lt.2 ((hC.anti_le (i := j + 1) (by omega) (by omega)).trans h1.le))
  · exact h2.trans_le (hC.anti_le (Nat.le_of_lt_succ hi) hj.le)

theorem cutsAbove_above {y : ℝ} (h : z 0 < y) : cutsAbove z ls.length y = 0 := by
  rw [cutsAbove, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i hi => not_lt.2 ((hC.anti_le (Nat.zero_le i)
    (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).trans h.le)

theorem cutsAbove_below {y : ℝ} (h : y < z ls.length) :
    cutsAbove z ls.length y = ls.length + 1 := by
  rw [cutsAbove, Finset.filter_true_of_mem, Finset.card_range]
  exact fun i hi => h.trans_le (hC.anti_le (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) le_rfl)

omit hC in
/-- A height off the cuts is above all, below all or in one window. -/
theorem exists_region {y : ℝ} (hy : ∀ i ≤ ls.length, y ≠ z i) :
    z 0 < y ∨ y < z ls.length ∨ ∃ j < ls.length, z (j + 1) < y ∧ y < z j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hn, hno⟩ := hcon
  have hall : ∀ i ≤ ls.length, y < z i := by
    intro i hi
    induction i with
    | zero => exact lt_of_le_of_ne h0 (hy 0 hi)
    | succ i ih =>
      by_contra hge
      exact (ih (by omega)).not_ge
        (hno i (by omega) (lt_of_le_of_ne (not_lt.1 hge) (hy (i + 1) hi).symm))
  exact (hall _ le_rfl).not_ge hn

/-- The next point of a cut in the direction of the component, for a parameter off the cuts. -/
def target (κ : Fin a ⊕ Fin c) (τ : ℝ) : ℕ × ℕ :=
  let m := cutsAbove z ls.length (T.comp κ τ).2.2
  if m = 0 then (0, place T κ τ)
  else if ls.length < m then (ls.length, place T κ τ)
  else
    let e := sideEnd T κ (hC.node (m - 1)) τ
    QTangle.exitPoint (m - 1) (if decide ((deriv (T.comp κ) τ).2.2 < 0) = e.1 then
      simpleThrough ((QTangle.rows ls).getD (m - 1) []) e else e)

theorem target_above {κ : Fin a ⊕ Fin c} {τ : ℝ} (h : z 0 < (T.comp κ τ).2.2) :
    hC.target κ τ = (0, place T κ τ) := by
  simp [target, hC.cutsAbove_above h]

theorem target_below {κ : Fin a ⊕ Fin c} {τ : ℝ} (h : (T.comp κ τ).2.2 < z ls.length) :
    hC.target κ τ = (ls.length, place T κ τ) := by
  simp [target, hC.cutsAbove_below h]

theorem target_window {κ : Fin a ⊕ Fin c} {τ : ℝ} {j : ℕ} (hj : j < ls.length)
    (h1 : z (j + 1) < (T.comp κ τ).2.2) (h2 : (T.comp κ τ).2.2 < z j) :
    hC.target κ τ = QTangle.exitPoint j
      (if decide ((deriv (T.comp κ) τ).2.2 < 0) = (sideEnd T κ (hC.node j) τ).1 then
        simpleThrough ((QTangle.rows ls).getD j []) (sideEnd T κ (hC.node j) τ)
      else sideEnd T κ (hC.node j) τ) := by
  simp [target, hC.cutsAbove_window hj h1 h2, show ¬ ls.length < j + 1 by omega]

omit hC in
/-- Near a parameter on a regular level the place and the direction are constant. -/
theorem eventually_state {κ : Fin a ⊕ Fin c} {τ₀ : ℝ} {l : List Bool}
    (hτ : τ₀ ∈ interior (familyDomain (a := a) (c := c) κ))
    (hl : T.IsLevelWord 0 T.width (T.comp κ τ₀).2.2 l) :
    ∀ᶠ τ in 𝓝 τ₀, place T κ τ = place T κ τ₀ ∧
      decide ((deriv (T.comp κ) τ).2.2 < 0) = decide ((deriv (T.comp κ) τ₀).2.2 < 0) := by
  obtain ⟨h1, -, -, hv⟩ := eventually_place hl hτ
  have hc := (continuous_vert T κ).continuousAt (x := τ₀)
  rcases lt_or_gt_of_ne hv with h | h
  · filter_upwards [h1, hc.eventually_lt continuousAt_const h] with τ e h' using
      ⟨e, by simp [h, h']⟩
  · filter_upwards [h1, continuousAt_const.eventually_lt hc h] with τ e h' using
      ⟨e, by simp [lt_asymm h, lt_asymm h']⟩

/-- **The next point does not change off the cuts.** -/
theorem eventually_target {κ : Fin a ⊕ Fin c} {τ₀ : ℝ}
    (hτ : τ₀ ∈ interior (familyDomain (a := a) (c := c) κ))
    (hy : ∀ i ≤ ls.length, (T.comp κ τ₀).2.2 ≠ z i) :
    ∃ u, ∀ᶠ τ in 𝓝[≠] τ₀, hC.target κ τ = u := by
  have hbox := height_mem_Ioo (T := T) hτ
  have hc := (T.contDiff_comp_height κ).continuous.continuousAt (x := τ₀)
  rcases exists_region (z := z) hy with h | h | ⟨j, hj, h1, h2⟩
  · obtain ⟨l, hl⟩ := hC.above.forall_isLevelWord_of_nil _ ⟨h.le, hbox.2.le⟩
    refine ⟨(0, place T κ τ₀), mem_nhdsWithin_of_mem_nhds ?_⟩
    filter_upwards [eventually_state hτ hl, continuousAt_const.eventually_lt hc h]
      with τ he h' using by rw [hC.target_above h', he.1]
  · obtain ⟨l, hl⟩ := hC.below.forall_isLevelWord_of_nil _ ⟨hbox.1.le, h.le⟩
    refine ⟨(ls.length, place T κ τ₀), mem_nhdsWithin_of_mem_nhds ?_⟩
    filter_upwards [eventually_state hτ hl, hc.eventually_lt continuousAt_const h]
      with τ he h' using by rw [hC.target_below h', he.1]
  · obtain ⟨n1, n2, hreg, hnode⟩ := hC.node_spec hj
    have hwin : ∀ᶠ τ in 𝓝 τ₀, z (j + 1) < (T.comp κ τ).2.2 ∧ (T.comp κ τ).2.2 < z j :=
      (continuousAt_const.eventually_lt hc h1).and (hc.eventually_lt continuousAt_const h2)
    rcases eq_or_ne (T.comp κ τ₀).2.2 (hC.node j) with hz | hz
    · rcases hnode with ⟨s, hlay, hrow⟩ | ⟨l, hl, hrow⟩
      · obtain ⟨e, hbef, haft⟩ := eventually_through hτ hz hlay
        refine ⟨QTangle.exitPoint j (simpleThrough (slabRow s) e), ?_⟩
        rw [← nhdsLT_sup_nhdsGT, eventually_sup]
        constructor
        · filter_upwards [hbef, hwin.filter_mono nhdsWithin_le_nhds] with τ ⟨he, hv⟩ hw
          rw [hC.target_window hj hw.1 hw.2, he, if_pos hv, hrow]
        · filter_upwards [haft, hwin.filter_mono nhdsWithin_le_nhds] with τ ⟨he, hv⟩ hw
          rw [hC.target_window hj hw.1 hw.2, he, if_neg (by rw [hv]; simp)]
      · rw [← hz] at hl
        obtain ⟨-, hlt, -, hv0⟩ := eventually_place hl hτ
        have hthru : ∀ side : Bool, simpleThrough (List.replicate l.length Elementary.id)
            (side, place T κ τ₀) = (!side, place T κ τ₀) := fun side => by
          rw [← List.append_nil (List.replicate l.length Elementary.id)]
          exact Diagram.simpleThrough_replicate_left _ [] _ _ hlt
        refine ⟨QTangle.exitPoint j
          (!decide ((deriv (T.comp κ) τ₀).2.2 < 0), place T κ τ₀), ?_⟩
        rw [eventually_nhdsWithin_iff]
        filter_upwards [eventually_state hτ hl, hwin] with τ he hw _
        rw [hC.target_window hj hw.1 hw.2]
        have hs : sideEnd T κ (hC.node j) τ =
            (decide (hC.node j < (T.comp κ τ).2.2), place T κ τ₀) := Prod.ext rfl he.1
        rw [hs, he.2, hrow, hthru]
        cases decide ((deriv (T.comp κ) τ₀).2.2 < 0) <;>
          cases decide (hC.node j < (T.comp κ τ).2.2) <;> rfl
    · obtain ⟨l, hl⟩ := hreg _ ⟨h1.le, h2.le⟩ hz
      refine ⟨hC.target κ τ₀, mem_nhdsWithin_of_mem_nhds ?_⟩
      have hside : ∀ᶠ τ in 𝓝 τ₀, decide (hC.node j < (T.comp κ τ).2.2) =
          decide (hC.node j < (T.comp κ τ₀).2.2) := by
        rcases lt_or_gt_of_ne hz with h | h
        · filter_upwards [hc.eventually_lt continuousAt_const h] with τ h' using by
            simp [lt_asymm h, lt_asymm h']
        · filter_upwards [continuousAt_const.eventually_lt hc h] with τ h' using by simp [h, h']
      filter_upwards [eventually_state hτ hl, hwin, hside] with τ he hw hs
      have e : sideEnd T κ (hC.node j) τ = sideEnd T κ (hC.node j) τ₀ := Prod.ext hs he.1
      rw [hC.target_window hj hw.1 hw.2, hC.target_window hj h1 h2, he.2, e]

/-- The direction at a point of a cut. -/
theorem isUp_cut {κ : Fin a ⊕ Fin c} {τ₀ : ℝ} {j : ℕ} (hj : j ≤ ls.length)
    (hτ : τ₀ ∈ interior (familyDomain (a := a) (c := c) κ)) (hz : (T.comp κ τ₀).2.2 = z j) :
    (j, place T κ τ₀) ∈ QTangle.points t ls ∧
      QTangle.isUp t ls (j, place T κ τ₀) = !decide ((deriv (T.comp κ) τ₀).2.2 < 0) := by
  obtain ⟨-, hlt, hd, -⟩ := eventually_place (hz.symm ▸ hC.level j hj) hτ
  rw [List.length_map] at hlt
  refine ⟨QTangle.mem_points.2 ⟨hj, hlt⟩, ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map] at hd
  rw [QTangle.isUp, List.getD_eq_getElem _ _ hlt, ← hd, Bool.not_not]

/-- **The two sides of a cut.** Before a point of a cut the next point is this point; after it,
the successor of this point, or the point again if it has none. -/
theorem eventually_target_cut {κ : Fin a ⊕ Fin c} {τ₀ : ℝ} {j : ℕ} (hj : j ≤ ls.length)
    (hτ : τ₀ ∈ interior (familyDomain (a := a) (c := c) κ)) (hz : (T.comp κ τ₀).2.2 = z j) :
    (∀ᶠ τ in 𝓝[<] τ₀, hC.target κ τ = (j, place T κ τ₀)) ∧
      ∀ᶠ τ in 𝓝[>] τ₀, hC.target κ τ =
        (QTangle.next? t ls (j, place T κ τ₀)).getD (j, place T κ τ₀) := by
  obtain ⟨-, hup⟩ := hC.isUp_cut hj hτ hz
  have hl := hz.symm ▸ hC.level j hj
  obtain ⟨-, -, -, hv⟩ := eventually_place hl hτ
  have hst := eventually_state hτ hl
  have hc := (T.contDiff_comp_height κ).continuous.continuousAt (x := τ₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hst
  have hvert : ∀ τ, |τ - τ₀| < δ → ((deriv (T.comp κ) τ).2.2 < 0 ↔
      (deriv (T.comp κ) τ₀).2.2 < 0) := fun τ h =>
    decide_eq_decide.1 (hball (y := τ) (by rwa [Real.dist_eq])).2
  -- the height moves in the direction of the velocity
  have hne : ∀ᶠ τ in 𝓝 τ₀, (deriv (T.comp κ) τ).2.2 ≠ 0 :=
    (continuous_vert T κ).continuousAt.eventually_ne hv
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.1 hne
  have hbefore : ∀ᶠ τ in 𝓝[<] τ₀, ((T.comp κ τ₀).2.2 < (T.comp κ τ).2.2 ↔
      (deriv (T.comp κ) τ₀).2.2 < 0) ∧ (T.comp κ τ).2.2 ≠ z j := by
    filter_upwards [Ioo_mem_nhdsLT (show τ₀ - min δ ρ < τ₀ by linarith [lt_min hδ hρ])]
      with τ ⟨hl', hr⟩
    have hd : τ₀ - τ < δ ∧ τ₀ - τ < ρ :=
      ⟨by linarith [min_le_left δ ρ], by linarith [min_le_right δ ρ]⟩
    have hmid : (τ + τ₀) / 2 ∈ Ioo τ τ₀ := ⟨by linarith, by linarith⟩
    have hv' : ∀ r ∈ Ioo τ τ₀, (deriv (T.comp κ) r).2.2 ≠ 0 := fun r hr' =>
      hρball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2])
    have h := (height_gt_iff hr hv' hmid).trans
      (hvert _ (by rw [abs_lt]; constructor <;> linarith [hmid.1, hmid.2]))
    refine ⟨h, fun e => ?_⟩
    obtain ⟨r, hr', hr0⟩ := exists_deriv_eq_zero hr
      (T.contDiff_comp_height κ).continuous.continuousOn (e.trans hz.symm)
    rw [T.deriv_comp_height] at hr0
    exact hv' r hr' hr0
  have hafter : ∀ᶠ τ in 𝓝[>] τ₀, ((T.comp κ τ).2.2 < (T.comp κ τ₀).2.2 ↔
      (deriv (T.comp κ) τ₀).2.2 < 0) ∧ (T.comp κ τ).2.2 ≠ z j := by
    filter_upwards [Ioo_mem_nhdsGT (show τ₀ < τ₀ + min δ ρ by linarith [lt_min hδ hρ])]
      with τ ⟨hr, hl'⟩
    have hd : τ - τ₀ < δ ∧ τ - τ₀ < ρ :=
      ⟨by linarith [min_le_left δ ρ], by linarith [min_le_right δ ρ]⟩
    have hmid : (τ₀ + τ) / 2 ∈ Ioo τ₀ τ := ⟨by linarith, by linarith⟩
    have hv' : ∀ r ∈ Ioo τ₀ τ, (deriv (T.comp κ) r).2.2 ≠ 0 := fun r hr' =>
      hρball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2])
    have h := (height_gt_iff hr hv' hmid).trans
      (hvert _ (by rw [abs_lt]; constructor <;> linarith [hmid.1, hmid.2]))
    refine ⟨h, fun e => ?_⟩
    obtain ⟨r, hr', hr0⟩ := exists_deriv_eq_zero hr
      (T.contDiff_comp_height κ).continuous.continuousOn (hz.trans e.symm)
    rw [T.deriv_comp_height] at hr0
    exact hv' r hr' hr0
  -- the levels beside the cut
  have hbelow : j < ls.length → ∀ᶠ τ in 𝓝 τ₀, z (j + 1) < (T.comp κ τ).2.2 ∧
      hC.node j < (T.comp κ τ).2.2 := fun h =>
    (continuousAt_const.eventually_lt hc (hz ▸ hC.lt j h)).and
      (continuousAt_const.eventually_lt hc (hz ▸ (hC.node_spec h).2.1))
  have habove : ∀ k, k + 1 = j → ∀ᶠ τ in 𝓝 τ₀, (T.comp κ τ).2.2 < z k ∧
      (T.comp κ τ).2.2 < hC.node k := fun k h =>
    (hc.eventually_lt continuousAt_const (by subst h; rw [hz]; exact hC.lt k (by omega))).and
      (hc.eventually_lt continuousAt_const
        (by subst h; rw [hz]; exact (hC.node_spec (by omega)).1))
  by_cases hdown : (deriv (T.comp κ) τ₀).2.2 < 0
  · have hup' : QTangle.isUp t ls (j, place T κ τ₀) = false := by simp [hup, hdown]
    constructor
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · filter_upwards [hbefore, hst.filter_mono nhdsWithin_le_nhds] with τ hb he
        rw [hC.target_above (hz ▸ hb.1.2 hdown), he.1]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hj0
        filter_upwards [hbefore, hst.filter_mono nhdsWithin_le_nhds,
          (habove k rfl).filter_mono nhdsWithin_le_nhds] with τ hb he hk
        rw [hC.target_window (j := k) (by omega) (hz ▸ hb.1.2 hdown) hk.1,
          show sideEnd T κ (hC.node k) τ = (false, place T κ τ₀) from
            Prod.ext (decide_eq_false (lt_asymm hk.2)) he.1, he.2, decide_eq_true hdown]
        simp [QTangle.exitPoint]
    · rcases hj.lt_or_eq with hlt | rfl
      · filter_upwards [hafter, hst.filter_mono nhdsWithin_le_nhds,
          (hbelow hlt).filter_mono nhdsWithin_le_nhds] with τ hb he hk
        rw [hC.target_window hlt hk.1 (hz ▸ hb.1.2 hdown),
          show sideEnd T κ (hC.node j) τ = (true, place T κ τ₀) from
            Prod.ext (decide_eq_true hk.2) he.1, he.2, decide_eq_true hdown, if_pos rfl]
        simp [QTangle.next?, hup', hlt]
      · filter_upwards [hafter, hst.filter_mono nhdsWithin_le_nhds] with τ hb he
        rw [hC.target_below (hz ▸ hb.1.2 hdown), he.1]
        simp [QTangle.next?, hup']
  · have hup' : QTangle.isUp t ls (j, place T κ τ₀) = true := by simp [hup, hdown]
    constructor
    · rcases hj.lt_or_eq with hlt | rfl
      · filter_upwards [hbefore, hst.filter_mono nhdsWithin_le_nhds,
          (hbelow hlt).filter_mono nhdsWithin_le_nhds] with τ hb he hk
        have hlt' : (T.comp κ τ).2.2 < z j := lt_of_le_of_ne
          (not_lt.1 fun h => hdown (hb.1.1 (hz.symm ▸ h))) hb.2
        rw [hC.target_window hlt hk.1 hlt',
          show sideEnd T κ (hC.node j) τ = (true, place T κ τ₀) from
            Prod.ext (decide_eq_true hk.2) he.1, he.2, decide_eq_false hdown]
        simp [QTangle.exitPoint]
      · filter_upwards [hbefore, hst.filter_mono nhdsWithin_le_nhds] with τ hb he
        have hlt' : (T.comp κ τ).2.2 < z ls.length := lt_of_le_of_ne
          (not_lt.1 fun h => hdown (hb.1.1 (hz.symm ▸ h))) hb.2
        rw [hC.target_below hlt', he.1]
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · filter_upwards [hafter, hst.filter_mono nhdsWithin_le_nhds] with τ hb he
        have hgt : z 0 < (T.comp κ τ).2.2 := lt_of_le_of_ne
          (not_lt.1 fun h => hdown (hb.1.1 (hz.symm ▸ h))) hb.2.symm
        rw [hC.target_above hgt, he.1]
        simp [QTangle.next?, hup']
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hj0
        filter_upwards [hafter, hst.filter_mono nhdsWithin_le_nhds,
          (habove k rfl).filter_mono nhdsWithin_le_nhds] with τ hb he hk
        have hgt : z (k + 1) < (T.comp κ τ).2.2 := lt_of_le_of_ne
          (not_lt.1 fun h => hdown (hb.1.1 (hz.symm ▸ h))) hb.2.symm
        rw [hC.target_window (j := k) (by omega) hgt hk.1,
          show sideEnd T κ (hC.node k) τ = (false, place T κ τ₀) from
            Prod.ext (decide_eq_false (lt_asymm hk.2)) he.1, he.2, decide_eq_false hdown,
          if_pos rfl]
        simp [QTangle.next?, hup']

end IsCut

end FiniteTypeFoundations.DrawnTangle
