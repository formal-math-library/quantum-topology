/-
The rim of a pushed fine pattern along the top of its band.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlace
import Canon.Lemmas.Combinatorics.FinePattern.Band.Chart
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Edge
import Mathlib.Topology.Order.IntermediateValue

/-!
# The pushed rim in the chart of the band

An edge of the rim runs along the bottom of one square of the band, with a time that increases
along it.  So a face on the rim is at the top of the band above its time, the times of consecutive
faces increase up to the change of square, and the pushed rim is the top line of the band.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.subTime`: where an edge of the fine pattern starts
  and ends on its edge of the triangulation.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.rimTime`: the time of a point of an edge.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.point_faceBoundary`: **faces on the rim are on top**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.height_next`: **their times increase**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.rim_drawing`: **the pushed rim is the top line**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace LiftedSurface

variable {τ : c.Triangulation st.placeMarks} (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces τ.K) b next)

/-- A lifted edge of the rim is the drawn edge. -/
theorem cell_rimArc (hp : Canon.IsUniversalCover p) (y : G × Pos) :
    (S.drawing hp).cell {(y.1, b y.2), ((liftNext hb S.isCocycle y).1,
      b (liftNext hb S.isCocycle y).2)} = S.rimArc hb y := by
  obtain ⟨g, a⟩ := y
  have hσ : S.IsLift ({(g, b a), (g * S.shift (b a) (b (next a)), b (next a))} :
      Finset (G × τ.Vertex)) fun z : closedFace ({b a, b (next a)} : Finset τ.Vertex) =>
        st.deck g • S.edgeLift hb a z :=
    ⟨by simp [Finset.image_insert], (hb.edge_mem a).1,
      (st.deck g).1.continuous.comp (S.continuous_edgeLift hb a),
      fun z => ((st.deck g).2 _).trans (S.proj_edgeLift hb a z),
      fun v hv hv' => by
        rw [S.edgeLift_corner hb a hv', pointAt, pointAt, ← mul_smul, ← map_mul]
        rcases Finset.mem_insert.1 hv with rfl | hv
        · rw [S.shift_self, mul_one]
        · rw [Finset.mem_singleton.1 hv]⟩
  refine (LiftedSurface.cell_eq_range hp hσ).trans ?_
  exact range_comp (st.deck g • ·) (S.edgeLift hb a)

end LiftedSurface

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)

/-- The chart of the band along the line of a corner. -/
abbrev chart (x : P.Corner) : ℝ × ℝ → W := P.base.bandChart P.collar x

/-- A square ends at the most at time one. -/
theorem stop_le_one (y : G × Pos) : P.stop y ≤ 1 := by
  rcases (P.next_cases y).2 with ⟨-, e⟩ | ⟨e, -, -⟩
  · exact e ▸ (P.time_mem _).2.le
  · exact e.le

/-- An edge takes time. -/
theorem time_lt_stop (y : G × Pos) : P.time y < P.stop y := (P.next_cases y).1

/-- The times of an edge are in a square. -/
theorem Icc_time_subset (y : G × Pos) : Icc (P.time y) (P.stop y) ⊆ Icc (0 : ℝ) 1 := fun _ h =>
  ⟨(P.time_mem y).1.trans h.1, h.2.trans (P.stop_le_one y)⟩

/-- The end of an edge. -/
theorem rimPoint_next (y : G × Pos) :
    S.rimPoint b (liftNext hb S.isCocycle y) = P.chart (P.foot y) (P.stop y, 0) := by
  rw [P.rimPoint_eq]
  rcases (P.next_cases y).2 with ⟨e, e'⟩ | ⟨e, e', e''⟩
  · rw [e, e']
  · rw [e, e', e'']
    simpa [chart] using P.base.bandChart_shift P.collar (P.foot y) 1 0 0

/-- The chart is one to one on the times of an edge at one level. -/
theorem injOn_chart (y : G × Pos) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (fun r => P.chart (P.foot y) (r, s)) (Icc (P.time y) (P.stop y)) := fun _ hr _ hr' h =>
  congrArg Prod.fst (P.base.bandChart_injOn P.collar (P.foot y)
    ⟨P.Icc_time_subset y hr, hs⟩ ⟨P.Icc_time_subset y hr', hs⟩ h)

/-- The time of a point of an edge. -/
def rimTime (y : G × Pos) (s : ℝ) : ℝ :=
  Function.invFunOn (fun r => P.chart (P.foot y) (r, 0)) (Icc (P.time y) (P.stop y))
    ((S.drawing hp).edgePoint (fun y : G × Pos => (y.1, b y.2)) (liftNext hb S.isCocycle) y s)

theorem edgePoint_mem_image (y : G × Pos) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ r ∈ Icc (P.time y) (P.stop y), P.chart (P.foot y) (r, 0) =
      (S.drawing hp).edgePoint (fun y : G × Pos => (y.1, b y.2)) (liftNext hb S.isCocycle) y s := by
  have h := mem_image_of_mem
    ((S.drawing hp).edgePoint (fun y : G × Pos => (y.1, b y.2)) (liftNext hb S.isCocycle) y) hs
  rw [(S.drawing hp).image_edgePoint (isBoundary_lift hb S.isCocycle), S.cell_rimArc hb hp,
    P.rimArc_eq] at h
  obtain ⟨⟨r, z⟩, ⟨hr, rfl⟩, e⟩ := h
  exact ⟨r, hr, e⟩

/-- It is a time of the edge. -/
theorem rimTime_mem (y : G × Pos) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.rimTime y s ∈ Icc (P.time y) (P.stop y) :=
  Function.invFunOn_mem (P.edgePoint_mem_image y hs)

/-- The point is there on the bottom. -/
theorem chart_rimTime (y : G × Pos) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.chart (P.foot y) (P.rimTime y s, 0) =
      (S.drawing hp).edgePoint (fun y : G × Pos => (y.1, b y.2)) (liftNext hb S.isCocycle) y s :=
  Function.invFunOn_eq (f := fun r => P.chart (P.foot y) (r, 0)) (P.edgePoint_mem_image y hs)

/-- An edge starts at its time. -/
theorem rimTime_zero (y : G × Pos) : P.rimTime y 0 = P.time y := by
  refine P.injOn_chart y ⟨le_rfl, zero_le_one⟩ (P.rimTime_mem y ⟨le_rfl, zero_le_one⟩)
    (left_mem_Icc.2 (P.time_lt_stop y).le) ?_
  show P.chart (P.foot y) (_, 0) = P.chart (P.foot y) (_, 0)
  rw [P.chart_rimTime y ⟨le_rfl, zero_le_one⟩, Drawing.edgePoint_zero,
    LiftedSurface.drawing_point, chart, ← P.rimPoint_eq]
  rfl

/-- It ends at its stop. -/
theorem rimTime_one (y : G × Pos) : P.rimTime y 1 = P.stop y := by
  refine P.injOn_chart y ⟨le_rfl, zero_le_one⟩ (P.rimTime_mem y ⟨zero_le_one, le_rfl⟩)
    (right_mem_Icc.2 (P.time_lt_stop y).le) ?_
  show P.chart (P.foot y) (_, 0) = P.chart (P.foot y) (_, 0)
  rw [P.chart_rimTime y ⟨zero_le_one, le_rfl⟩, Drawing.edgePoint_one,
    LiftedSurface.drawing_point, ← P.rimPoint_next]
  rfl

section

variable [T2Space W]

/-- The time is continuous along the edge. -/
theorem continuousOn_rimTime (y : G × Pos) : ContinuousOn (P.rimTime y) (Icc 0 1) := by
  have hc : ContinuousOn (fun r => P.chart (P.foot y) (r, 0)) (Icc (P.time y) (P.stop y)) :=
    (P.base.continuousOn_bandChart P.collar (P.foot y)).comp
      (Continuous.continuousOn (by fun_prop)) fun r _ => ⟨mem_univ _, le_rfl, zero_le_one⟩
  refine (continuousOn_image_of_comp
    (g := Function.invFunOn (fun r => P.chart (P.foot y) (r, 0)) (Icc (P.time y) (P.stop y)))
    isCompact_Icc hc ?_).comp
    ((S.drawing hp).continuousOn_edgePoint (isBoundary_lift hb S.isCocycle) y) fun s hs =>
      P.edgePoint_mem_image y hs
  exact continuousOn_id.congr fun r hr =>
    (P.injOn_chart y ⟨le_rfl, zero_le_one⟩).leftInvOn_invFunOn hr

/-- **The time increases along an edge.** -/
theorem strictMonoOn_rimTime (y : G × Pos) : StrictMonoOn (P.rimTime y) (Icc 0 1) := by
  refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ (P.continuousOn_rimTime y)
    fun s hs t ht e => ?_
  · rw [P.rimTime_zero, P.rimTime_one]
    exact (P.time_lt_stop y).le
  · refine (S.drawing hp).injOn_edgePoint (isBoundary_lift hb S.isCocycle) y hs ht ?_
    rw [← P.chart_rimTime y hs, ← P.chart_rimTime y ht, e]

end

/-- Where an edge of the fine pattern runs on its edge of the triangulation. -/
def subTime (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) (s : ℝ) : ℝ :=
  (cond x.1.1.2 1 0 + (cond x.1.2 1 0 + (cond x.2 1 0 + s) / 2) / 2) / 2

theorem subTime_mem (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : subTime x s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨⟨y, i⟩, j⟩, k⟩ := x
  obtain ⟨h₀, h₁⟩ := hs
  unfold subTime
  cases i <;> cases j <;> cases k <;> simp only [cond_true, cond_false] <;>
    constructor <;> linarith

/-- An edge of the fine pattern is a part of its edge of the triangulation. -/
theorem edgePoint_fineDrawing (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (fineDrawing τ S hb hp).edgePoint (liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next) x s =
      (S.drawing hp).edgePoint (fun y : G × Pos => (y.1, b y.2)) (liftNext hb S.isCocycle) (coarse x)
        (subTime x s) := by
  obtain ⟨⟨⟨y, i⟩, j⟩, k⟩ := x
  have hhalf : ∀ (q : Bool) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      ((cond q 1 0 + r) / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun q r hr => by
    obtain ⟨h₀, h₁⟩ := hr
    cases q <;> simp only [cond_true, cond_false] <;> constructor <;> linarith
  unfold fineDrawing subTime coarse
  exact ((Drawing.edgePoint_subdivide (S.drawing hp).subdivide.subdivide
      (liftedRegion τ S hb).subdivide.subdivide.isBoundary ((y, i), j) k hs).trans
    (Drawing.edgePoint_subdivide (S.drawing hp).subdivide (liftedRegion τ S hb).subdivide.isBoundary
      (y, i) j (hhalf k hs))).trans
    (Drawing.edgePoint_subdivide (S.drawing hp) (liftedRegion τ S hb).isBoundary y i
      (hhalf j (hhalf k hs)))

variable [T2Space W]

/-- The time of the next face, read in the square of the coarse edge. -/
def rise (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : ℝ :=
  P.rimTime (coarse x) (subTime x 1)

omit [T2Space W] in
/-- The pushed point of a fine edge. -/
theorem pushMap_edgePoint (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    P.base.pushMap P.collar ((fineDrawing τ S hb hp).edgePoint (liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next) x s) =
      P.chart (P.foot (coarse x)) (P.rimTime (coarse x) (subTime x s), 1) := by
  rw [edgePoint_fineDrawing x hs, ← P.chart_rimTime _ (subTime_mem x hs),
    Drawing.pushMap_bandChart]

/-- The height of a face is the time of its edge. -/
theorem height_eq (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.height x = P.rimTime (coarse x) (subTime x 0) := by
  have h : P.drawing.point ((liftedRegion τ S hb).faceBoundary x) =
      P.chart (P.foot (coarse x)) (P.rimTime (coarse x) (subTime x 0), 1) := by
    rw [← P.pushMap_edgePoint x ⟨le_rfl, zero_le_one⟩, Drawing.edgePoint_zero]
    rfl
  rw [height, h]
  exact (P.injOn_chart _ ⟨zero_le_one, le_rfl⟩).leftInvOn_invFunOn
    (P.rimTime_mem _ (subTime_mem x ⟨le_rfl, zero_le_one⟩))

/-- It is a time of the coarse edge. -/
theorem height_mem (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.height x ∈ Icc (P.time (coarse x)) (P.stop (coarse x)) :=
  P.height_eq x ▸ P.rimTime_mem _ (subTime_mem x ⟨le_rfl, zero_le_one⟩)

/-- **A face on the rim is on top of the band above its time.** -/
theorem point_faceBoundary (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.drawing.point ((liftedRegion τ S hb).faceBoundary x) =
      P.chart (P.foot (coarse x)) (P.height x, 1) := by
  rw [P.height_eq, ← P.pushMap_edgePoint x ⟨le_rfl, zero_le_one⟩, Drawing.edgePoint_zero]
  rfl

/-- The next face is above the rise. -/
theorem point_faceBoundary_next (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.drawing.point ((liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next x)) =
      P.chart (P.foot (coarse x)) (P.rise x, 1) := by
  rw [rise, ← P.pushMap_edgePoint x ⟨zero_le_one, le_rfl⟩, Drawing.edgePoint_one]
  rfl

theorem height_lt_rise (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.height x < P.rise x := by
  rw [P.height_eq]
  refine P.strictMonoOn_rimTime _ (subTime_mem x ⟨le_rfl, zero_le_one⟩)
    (subTime_mem x ⟨zero_le_one, le_rfl⟩) ?_
  unfold subTime
  linarith

omit [T2Space W] in
theorem rise_le_stop (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.rise x ≤ P.stop (coarse x) :=
  (P.rimTime_mem _ (subTime_mem x ⟨zero_le_one, le_rfl⟩)).2

/-- On one coarse edge the order of times is that of parts. -/
theorem height_lt_iff {x x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : coarse x = coarse x') : P.height x < P.height x' ↔ subTime x 0 < subTime x' 0 := by
  rw [P.height_eq, P.height_eq, h]
  exact (P.strictMonoOn_rimTime _).lt_iff_lt (subTime_mem x ⟨le_rfl, zero_le_one⟩)
    (subTime_mem x' ⟨le_rfl, zero_le_one⟩)

omit [T2Space W] in
/-- The next edge of the fine pattern is on the same coarse edge or starts the next one. -/
theorem subTime_next (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    (coarse (doublePerm (liftedRegion τ S hb).fineRegion.next x) = coarse x ∧
        subTime (doublePerm (liftedRegion τ S hb).fineRegion.next x) 0 = subTime x 1) ∨
      (coarse (doublePerm (liftedRegion τ S hb).fineRegion.next x) =
          liftNext hb S.isCocycle (coarse x) ∧ x.1.1.2 = true ∧ subTime x 1 = 1 ∧
        subTime (doublePerm (liftedRegion τ S hb).fineRegion.next x) 0 = 0) := by
  set N := doublePerm (liftedRegion τ S hb).fineRegion.next with hN
  have inner : ∀ x', N x = x' → coarse x' = coarse x → subTime x' 0 = subTime x 1 →
      coarse (N x) = coarse x ∧ subTime (N x) 0 = subTime x 1 := fun x' e hy ht => by
    subst e
    exact ⟨hy, ht⟩
  obtain ⟨⟨⟨y, i⟩, j⟩, k⟩ := x
  cases k
  · exact .inl (inner (((y, i), j), true) rfl rfl (by norm_num [subTime]))
  cases j
  · exact .inl (inner (((y, i), true), false) rfl rfl (by norm_num [subTime]))
  cases i
  · exact .inl (inner (((y, true), false), false) rfl rfl (by norm_num [subTime]))
  have hlast : N (((y, true), true), true) =
      (((liftNext hb S.isCocycle y, false), false), false) := rfl
  rw [hlast]
  exact .inr ⟨rfl, rfl, by norm_num [subTime], by norm_num [subTime]⟩

/-- **Times of consecutive faces increase**, up to the change of square. -/
theorem height_next (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.height x < P.rise x ∧
      ((P.foot (coarse (doublePerm (liftedRegion τ S hb).fineRegion.next x)) = P.foot (coarse x) ∧
          P.height (doublePerm (liftedRegion τ S hb).fineRegion.next x) = P.rise x) ∨
        (P.rise x = 1 ∧ P.foot (coarse (doublePerm (liftedRegion τ S hb).fineRegion.next x)) =
            P.succ (P.foot (coarse x)) ∧
          P.height (doublePerm (liftedRegion τ S hb).fineRegion.next x) = 0)) := by
  refine ⟨P.height_lt_rise x, ?_⟩
  rw [P.height_eq (doublePerm _ x), rise]
  rcases subTime_next x with ⟨e, e'⟩ | ⟨e, -, e₁, e₀⟩
  · exact .inl ⟨by rw [e], by rw [e, e']⟩
  rw [e, e₀, e₁, P.rimTime_zero, P.rimTime_one]
  rcases (P.next_cases (coarse x)).2 with ⟨h, h'⟩ | ⟨h, h', h''⟩
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h, h', h''⟩

/-- **The pushed edge is on top of the band.** -/
theorem cell_faceBoundary (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.drawing.cell {(liftedRegion τ S hb).faceBoundary x, (liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next x)} =
      P.chart (P.foot (coarse x)) '' (Icc (P.height x) (P.rise x) ×ˢ {1}) := by
  have hmono := (P.strictMonoOn_rimTime (coarse x)).monotoneOn
  have hsub : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      subTime x s ∈ Icc (subTime x 0) (subTime x 1) := fun hs => by
    obtain ⟨h₀, h₁⟩ := hs
    unfold subTime
    constructor <;> linarith
  have hcell : (fineDrawing τ S hb hp).cell {(liftedRegion τ S hb).faceBoundary x,
      (liftedRegion τ S hb).faceBoundary (doublePerm (liftedRegion τ S hb).fineRegion.next x)} =
      (fineDrawing τ S hb hp).edgePoint (liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next) x '' Icc 0 1 :=
    ((fineDrawing τ S hb hp).image_edgePoint
      (liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary x).symm
  rw [drawing, Drawing.cell_pushed, hcell, image_image]
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(P.rimTime (coarse x) (subTime x s), 1), ⟨⟨?_, ?_⟩, rfl⟩,
      (P.pushMap_edgePoint x hs).symm⟩
    · rw [P.height_eq]
      exact hmono (subTime_mem x ⟨le_rfl, zero_le_one⟩) (subTime_mem x hs) (hsub hs).1
    · exact hmono (subTime_mem x hs) (subTime_mem x ⟨zero_le_one, le_rfl⟩) (hsub hs).2
  · rintro ⟨⟨r, t⟩, ⟨hr, rfl⟩, rfl⟩
    have hc : ContinuousOn (fun s => P.rimTime (coarse x) (subTime x s)) (Icc 0 1) :=
      (P.continuousOn_rimTime _).comp (Continuous.continuousOn (by unfold subTime; fun_prop))
        fun s hs => subTime_mem x hs
    rw [P.height_eq] at hr
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hc hr
    exact ⟨s, hs, P.pushMap_edgePoint x hs⟩

/-- A face is below the stop of its coarse edge. -/
theorem height_lt_stop (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.height x < P.stop (coarse x) :=
  (P.height_lt_rise x).trans_le (P.rise_le_stop x)

omit [T2Space W] in
/-- Two edges of the rim do not share a time of a square. -/
theorem eq_of_time_mem {y y' : G × Pos} (hf : P.foot y = P.foot y') {r : ℝ}
    (h : r ∈ Ico (P.time y) (P.stop y)) (h' : r ∈ Ico (P.time y') (P.stop y')) : y = y' := by
  have key : ∀ {a d : G × Pos}, P.foot a = P.foot d → P.time a ∈ Ico (P.time d) (P.stop d) →
      a = d := fun {a d} hf ha => by
    have hm : S.rimPoint b a ∈ S.rimArc hb d :=
      P.rimArc_eq d ▸ ⟨(P.time a, 0), ⟨Ico_subset_Icc_self ha, rfl⟩, by rw [P.rimPoint_eq, hf]⟩
    rcases S.eq_or_eq_of_rimPoint_mem hb hp hm with e | e
    · exact e
    subst e
    rcases (P.next_cases d).2 with ⟨-, e⟩ | ⟨-, e, -⟩
    · linarith [ha.2]
    · exact absurd (e.symm.trans hf) (P.collar.induced.apply_ne _)
  rcases le_total (P.time y) (P.time y') with hle | hle
  · exact (key hf.symm ⟨hle, h'.1.trans_lt h.2⟩).symm
  · exact key hf ⟨hle, h.1.trans_lt h'.2⟩

/-- Faces at one time are one face. -/
theorem eq_of_height_eq {x x' : (liftedRegion τ S hb).fineRegion.Pos × Bool} {n : ℤ}
    (hf : (P.succ ^ n) (P.foot (coarse x)) = P.foot (coarse x'))
    (he : P.height x = P.height x' + n) : x = x' ∧ n = 0 := by
  have hpt : P.drawing.point ((liftedRegion τ S hb).faceBoundary x) =
      P.drawing.point ((liftedRegion τ S hb).faceBoundary x') := by
    rw [P.point_faceBoundary, P.point_faceBoundary]
    exact (P.base.bandChart_eq_iff P.collar (z := (P.height x, (1 : ℝ)))
      (z' := (P.height x', (1 : ℝ))) ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩).2
        ⟨n, hf, he, rfl⟩
  obtain rfl : x = x' := fineBoundary_injective (liftedRegion τ S hb).fineRegion.isBoundary <| by
    have := P.drawing.injOn (weights_subset_body (.inr (Finset.card_singleton _))
      (single_mem_weights (Finset.mem_singleton_self _)))
      (weights_subset_body (.inr (Finset.card_singleton _))
        (single_mem_weights (Finset.mem_singleton_self _))) hpt
    by_contra hne
    simpa [Pi.single_apply, hne] using congrFun this
      ((liftedRegion τ S hb).faceBoundary x)
  exact ⟨rfl, Int.cast_eq_zero.1 (show (n : ℝ) = 0 by linarith)⟩

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W]

include hrim hrv hbd

/-- A point of the rim is on the bottom. -/
theorem exists_rimArc {z : W} (hz : p z ∈ c.C.surface ∩ boundary 3 X) :
    ∃ y, ∃ r ∈ Icc (P.time y) (P.stop y), P.chart (P.foot y) (r, 0) = z := by
  obtain ⟨y, hy⟩ := mem_iUnion.1 ((τ.liftedRim S hb hrim hrv hp hbd).cover hz)
  have hy' : z ∈ S.rimArc hb y := hy
  rw [P.rimArc_eq] at hy'
  obtain ⟨⟨r, t⟩, ⟨hr, rfl⟩, e⟩ := hy'
  exact ⟨y, r, hr, e⟩

/-- Above the bottom there is no point of the rim. -/
theorem level_eq_zero {x : P.Corner} {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1)
    (h : p (P.chart x z) ∈ boundary 3 X) : z.2 = 0 := by
  have hS : P.chart x z ∈ p ⁻¹' c.C.surface :=
    P.support_base ▸ P.base.band_subset_support P.collar
      (P.base.bandChart_mem_band P.collar x hz)
  obtain ⟨y, r, -, e⟩ := P.exists_rimArc hrim hrv hbd ⟨hS, h⟩
  obtain ⟨n, -, -, h₂⟩ :=
    (P.base.bandChart_eq_iff P.collar (z' := (r, (0 : ℝ))) hz ⟨le_rfl, zero_le_one⟩).1 e.symm
  exact h₂

/-- **The bottom is the rim.** -/
theorem bottom_mem_rim (x : P.Corner) (r : ℝ) :
    p (P.chart x (r, 0)) ∈ c.C.surface ∩ boundary 3 X := by
  suffices h : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, p (P.chart x (r, 0)) ∈ boundary 3 X by
    refine ⟨?_, ?_⟩
    · exact (P.support_base ▸ P.base.band_subset_support P.collar
        (P.base.bandChart_mem_band P.collar x (z := (r, 0)) ⟨le_rfl, zero_le_one⟩) :
          P.chart x (r, 0) ∈ p ⁻¹' c.C.surface)
    · have := h ((P.succ ^ ⌊r⌋) x) (r - ⌊r⌋)
        ⟨by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩
      rwa [chart, Drawing.bandChart_shift, sub_add_cancel] at this
  intro x
  have harc : ∀ y, ∀ r ∈ Icc (P.time y) (P.stop y),
      p (P.chart (P.foot y) (r, 0)) ∈ boundary 3 X := fun y r hr => by
    have h : P.chart (P.foot y) (r, 0) ∈ S.rimArc hb y :=
      P.rimArc_eq y ▸ ⟨(r, 0), ⟨hr, rfl⟩, rfl⟩
    exact ((τ.liftedRim S hb hrim hrv hp hbd).arc_subset y h).2
  set A := {r : ℝ | p (P.chart x (r, 0)) ∈ boundary 3 X}
  have hc : Continuous fun r : ℝ => P.chart x (r, 0) :=
    continuousOn_univ.1 ((P.base.continuousOn_bandChart P.collar x).comp
      (Continuous.continuousOn (by fun_prop)) fun r _ => ⟨mem_univ _, le_rfl, zero_le_one⟩)
  have hA : IsClosed A := hbd.preimage (hp.isCoveringMap.continuous.comp hc)
  obtain ⟨y₀, rfl, hy₀⟩ := P.exists_seat x
  refine (hA.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    (show (0 : ℝ) ∈ A from harc y₀ 0 ⟨hy₀.le, hy₀ ▸ (P.time_lt_stop y₀).le⟩) ?_
  rintro r ⟨hrA, hr⟩
  obtain ⟨y, r', hr', e⟩ := P.exists_rimArc hrim hrv hbd ⟨(P.support_base ▸
    P.base.band_subset_support P.collar (P.base.bandChart_mem_band P.collar (P.foot y₀)
      (z := (r, 0)) ⟨le_rfl, zero_le_one⟩) : P.chart (P.foot y₀) (r, 0) ∈ p ⁻¹' c.C.surface), hrA⟩
  obtain ⟨n, hn, h₁, -⟩ := (P.base.bandChart_eq_iff P.collar (z := (r', (0 : ℝ)))
    (z' := (r, (0 : ℝ))) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩).1 e
  suffices ∃ y', P.foot y' = P.foot y₀ ∧ P.time y' ≤ r ∧ r < P.stop y' by
    obtain ⟨y', e', h₂, h₃⟩ := this
    refine Filter.mem_of_superset (Icc_mem_nhdsGT h₃) fun t ht => ?_
    show p (P.chart (P.foot y₀) (t, 0)) ∈ boundary 3 X
    exact e' ▸ harc y' t ⟨h₂.trans ht.1, ht.2⟩
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · exact ⟨y₀, rfl, h0 ▸ hy₀.le, h0 ▸ hy₀ ▸ P.time_lt_stop y₀⟩
  have hr1 := P.Icc_time_subset y hr'
  dsimp only at h₁
  obtain rfl : n = 0 := by
    have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hr1.2])
    have hn0 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hr1.1, hr.2])
    omega
  simp only [zpow_zero, Equiv.Perm.one_apply] at hn
  simp only [Int.cast_zero, add_zero] at h₁
  subst h₁
  rcases lt_or_eq_of_le hr'.2 with h | h
  · exact ⟨y, hn, hr'.1, h⟩
  rcases (P.next_cases y).2 with ⟨e₁, e₂⟩ | ⟨e₁, -, -⟩
  · exact ⟨liftNext hb S.isCocycle y, e₁.trans hn, (e₂.trans h.symm).le,
      h ▸ e₂ ▸ P.time_lt_stop _⟩
  · linarith [hr.2]

/-- **The pushed rim is the top line of the band.** -/
theorem rim_drawing :
    P.drawing.rim (liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next) =
      ⋃ x, P.chart x '' (Icc 0 1 ×ˢ {1}) := by
  refine Subset.antisymm (iUnion_subset fun x => ?_) (iUnion_subset fun x => ?_)
  · rw [P.cell_faceBoundary]
    exact (image_mono (prod_mono_left ((Icc_subset_Icc (P.height_mem x).1
      (P.rise_le_stop x)).trans (P.Icc_time_subset _)))).trans
        (subset_iUnion (fun x => P.chart x '' (Icc 0 1 ×ˢ {1})) _)
  rintro _ ⟨⟨r, t⟩, ⟨hr, rfl⟩, rfl⟩
  obtain ⟨y, r', hr', e⟩ := P.exists_rimArc hrim hrv hbd (P.bottom_mem_rim hrim hrv hbd x r)
  have e1 := congrArg (P.base.pushMap P.collar) e
  simp only [chart, Drawing.pushMap_bandChart] at e1
  have hz : P.chart (P.foot y) (r', 0) ∈
      (S.drawing hp).rim (fun y : G × Pos => (y.1, b y.2)) (liftNext hb S.isCocycle) := by
    refine mem_iUnion.2 ⟨y, ?_⟩
    rw [S.cell_rimArc hb hp, P.rimArc_eq]
    exact ⟨(r', 0), ⟨hr', rfl⟩, rfl⟩
  obtain ⟨x', hx'⟩ := mem_iUnion.1 (Drawing.rim_subset_rim_subdivide
    (S.drawing hp).subdivide.subdivide (liftedRegion τ S hb).subdivide.subdivide.isBoundary
      (Drawing.rim_subset_rim_subdivide (S.drawing hp).subdivide
        (liftedRegion τ S hb).subdivide.isBoundary
        (Drawing.rim_subset_rim_subdivide (S.drawing hp) (isBoundary_lift hb S.isCocycle) hz)))
  refine mem_iUnion.2 ⟨x', ?_⟩
  rw [drawing, Drawing.cell_pushed]
  exact ⟨_, hx', (P.base.pushMap_bandChart P.collar (P.foot y) r').trans e1⟩

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
