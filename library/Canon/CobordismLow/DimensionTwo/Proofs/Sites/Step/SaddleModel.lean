import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.LabelledPatch
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddlePart

/-!
# Moving saddles of one slot

One placed patch with times `(X, μ X + Y ^ 2)`, `μ` strictly concave with its critical point in
the domain, gives families of saddles as soon as the label at that point is a cone label, and
they lie at the slots of its times among the intervals.  In the standard positions it is enough
that the critical times have the slots and that `μ` stays under the box over the intervals of the
first time, so these models deform linearly.

## Main definitions

* `CobordismLow.Sites.HasSlots D θ t`: times with given slots in a moving grid.
* `CobordismLow.Sites.IsSaddlePatch`, `IsSaddlePatch.chart`: a patch of saddles and its chart.
* `CobordismLow.Sites.IsSaddleGrid`: intervals around a moving saddle.

## Main results

* `CobordismLow.Sites.FoldChart.isSaddleAt`: families of saddles from a chart.
* `CobordismLow.Sites.IsSaddlePatch.isSaddleAt`, `IsSaddleGrid.isFoldModel`,
  `IsSaddleGrid.isSaddleAt`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {m : ℕ} {a : SimplexCategory}

/-- Moving times whose slots among moving intervals are given. -/
def HasSlots (D : MovingGrid P k) (θ : ∀ i, Fin (k i + 1) →o Fin 2) (t : P → Fin 2 → ℝ) : Prop :=
  ∀ p i j, if θ i j = 1 then t p i < D.lo i j p else D.hi i j p < t p i

namespace HasSlots

variable {D : MovingGrid P k} {θ : ∀ i, Fin (k i + 1) →o Fin 2} {t : P → Fin 2 → ℝ}
  (h : HasSlots D θ t)
include h

/-- Such times lie in no interval. -/
theorem notMem (p : P) (i : Fin 2) (j : Fin (k i + 1)) :
    t p i ∉ Icc (D.lo i j p) (D.hi i j p) := fun ht ↦ by
  have := h p i j
  split_ifs at this
  · exact this.not_ge ht.1
  · exact this.not_ge ht.2

/-- With slots from zero to one they lie in the box. -/
theorem mem_span (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) (p : P) : t p ∈ D.span p := fun i ↦ by
  have h₀ := h p i 0
  have h₁ := h p i (Fin.last _)
  rw [(hθ i).1, if_neg (by decide)] at h₀
  rw [(hθ i).2, if_pos rfl] at h₁
  exact ⟨(D.lo_lt_hi i 0 p).trans h₀, h₁.trans (D.lo_lt_hi i _ p)⟩

/-- Their slots in the grid along a map of parameters. -/
theorem slot_grid (g : C(Canon.TopologicalSimplex a.len, P)) (i : Fin 2)
    (s : Canon.TopologicalSimplex a.len) : slot ((D.grid g) i) (t (g s) i) s = θ i := by
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  change (if t (g s) i < D.lo i j (g s) then (1 : Fin 2) else 0) = θ i j
  have hj := h (g s) i j
  rcases Fin.exists_fin_two.1 ⟨_, (rfl : θ i j = _)⟩ with e | e
  · rw [e, if_neg (by decide)] at hj
    rw [e, if_neg (not_lt.2 ((D.lo_lt_hi i j (g s)).trans hj).le)]
  · rw [e, if_pos rfl] at hj
    rw [e, if_pos hj]

end HasSlots

/-- A family with a chart, cone labels at the centres, and centres of one part and slot is a
family of saddles of that part and slot. -/
theorem FoldChart.isSaddleAt {σ : StructuredFamily (fieldStructure labelType) m k a}
    (C : FoldChart σ) {β : Fin m} {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (hl : ∀ s, IsConeLabel (C.curvature s) (C.centreFrame s) (C.centreLabel s))
    (hpart : ∀ s, C.centrePoint s ∈ σ.family.part β)
    (hslot : ∀ s i, slot (σ.family.intervals i) ((C.centrePoint s).1.2 i) s = θ i) :
    IsSaddleAt β θ σ where
  form := ⟨C.size, C.dom, C.map, C.profile, C.isPatch, C.smooth, C.concave, fun q hq ↦
    ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩⟩
  hasCritical s := ⟨(C.centrePoint s).1, by
    have h := C.centrePoint_mem s
    have e : C.centrePoint s = ((C.centrePoint s).1, s) :=
      Prod.ext rfl (C.centrePoint_snd s)
    rw [e] at h
    exact h⟩
  data := C.hasCriticalPointsIn_iff.2 hl
  mem_part p hp := by
    rw [C.eq_centrePoint hp]
    exact hpart p.2
  slot_eq p hp i := by
    rw [show p.1 = (C.centrePoint p.2).1 from congrArg Prod.fst (C.eq_centrePoint hp)]
    exact hslot p.2 i

/-- One patch of saddles: times `(X, μ X + Y ^ 2)` with `μ` strictly concave and its critical
point in the domain. -/
structure IsSaddlePatch (A : Patches P 2 m) (i₀ : Fin A.num) (μ : ℝ × P → ℝ) (c : P → ℝ) :
    Prop where
  /-- There is one patch. -/
  eq : ∀ i, i = i₀
  /-- The critical values are smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- They are strictly concave. -/
  concave : ∀ p, IsConcave fun x ↦ μ (x, p)
  /-- The times. -/
  time_eq : ∀ q ∈ A.dom i₀, A.time i₀ q = foldTimes 1 μ q
  /-- The critical point of the critical values. -/
  deriv_centre : ∀ p, deriv (fun x ↦ μ (x, p)) (c p) = 0
  /-- Its point is in the domain. -/
  centre_mem : ∀ p, (![c p, 0], p) ∈ A.dom i₀

namespace IsSaddlePatch

variable [T2Space P] {A : Patches P 2 m} {i₀ : Fin A.num} {μ : ℝ × P → ℝ} {c : P → ℝ}
  (h : IsSaddlePatch A i₀ μ c) {D : MovingGrid P k} (hA : A.IsPlaced D)
  {tag : Fin A.num → (Fin 2 → ℝ) × P → ℝ × ℝ} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  (g : C(Canon.TopologicalSimplex a.len, P))

include h hA in
/-- The patch parametrises the labelled family. -/
theorem isPatchOf : IsPatchOf (hA.labelled ha g).family.total univ
    {q | (q.1, g q.2) ∈ A.dom i₀} (fun q ↦ A.param i₀ (q.1, g q.2)) :=
  hA.isPatchOf_labelled ha g i₀ h.eq

/-- The chart of the labelled family. -/
def chart : FoldChart (hA.labelled ha g) where
  size := A.coords
  dom := {q | (q.1, g q.2) ∈ A.dom i₀}
  map q := A.param i₀ (q.1, g q.2)
  profile q := μ (q.1, g q.2)
  centre s := c (g s)
  isPatch := h.isPatchOf hA ha g
  smooth := (h.smooth.pullback g.continuous).mono fun _ _ ↦ trivial
  concave s := h.concave (g s)
  times q hq := by
    have e := h.time_eq _ hq
    exact ⟨by simpa [Patches.time, foldTimes] using congrFun e 0,
      by simpa [Patches.time, foldTimes] using congrFun e 1⟩
  deriv_centre s := h.deriv_centre (g s)
  centre_mem s := h.centre_mem (g s)

/-- The value at a point of the chart. -/
theorem value_chart {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ (h.chart hA ha g).dom) :
    value (hA.labelled ha g) ⟨_, (h.chart hA ha g).point_mem hq⟩ =
      ((fun j ↦ inclLinear 2 A.coords (A.deriv i₀ (q.1, g q.2) (A.frame i₀ (q.1, g q.2) j))),
        tag i₀ (q.1, g q.2)) := by
  have hs := (h.chart hA ha g).point_snd q
  refine (hA.value_labelled ha g ⟨_, (h.chart hA ha g).point_mem hq⟩ (i := i₀) (u := q.1)
    ?_ ?_).trans ?_
  · show (q.1, g ((h.chart hA ha g).point q).2) ∈ A.dom i₀
    rw [hs]
    exact hq
  · show A.point i₀ (q.1, g ((h.chart hA ha g).point q).2) = ((h.chart hA ha g).point q).1
    rw [hs, FoldChart.point, inclPoint_eq]
    rfl
  · rw [show (((⟨_, (h.chart hA ha g).point_mem hq⟩ : (hA.labelled ha g).family.total) :
      Point 2 a.len)).2 = q.2 from hs]

/-- The coordinates of the frame in the chart are the frame of the patch. -/
theorem frameCoord_chart {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ (h.chart hA ha g).dom) :
    (h.chart hA ha g).frameCoord q = A.frame i₀ (q.1, g q.2) := by
  refine funext fun j ↦ (h.chart hA ha g).push_injective hq ?_
  rw [(h.chart hA ha g).frameCoord_spec hq, h.value_chart hA ha g hq]
  rfl

/-- The label in the chart is that of the patch. -/
theorem labelCoord_chart {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ (h.chart hA ha g).dom) :
    (h.chart hA ha g).labelCoord q = tag i₀ (q.1, g q.2) := by
  rw [(h.chart hA ha g).labelCoord_spec hq, h.value_chart hA ha g hq]

include h in
/-- A patch of saddles with cone labels gives families of saddles at the slots of its centre. -/
theorem isSaddleAt {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (hl : ∀ p, IsConeLabel (iteratedDeriv 2 (fun x ↦ μ (x, p)) (c p))
      (A.frame i₀ (![c p, 0], p)) (tag i₀ (![c p, 0], p)))
    (hs : HasSlots D θ fun p ↦ ![c p, μ (c p, p)]) :
    IsSaddleAt (A.label i₀) θ (hA.labelled ha g) := by
  refine (h.chart hA ha g).isSaddleAt (fun s ↦ ?_) (fun s ↦ ?_) fun s i ↦ ?_
  · have hq := (h.chart hA ha g).centre_mem s
    show IsConeLabel _ ((h.chart hA ha g).frameCoord _) ((h.chart hA ha g).labelCoord _)
    rw [h.frameCoord_chart hA ha g hq, h.labelCoord_chart hA ha g hq]
    exact hl (g s)
  · have hp : (h.chart hA ha g).centrePoint s = (A.point i₀ (![c (g s), 0], g s), s) := by
      rw [FoldChart.centrePoint, FoldChart.point, inclPoint_eq]
      rfl
    rw [hp]
    exact (A.mem_piece_iff g (fun i ↦ A.label i = A.label i₀) _).2
      ⟨i₀, ![c (g s), 0], rfl, h.centre_mem (g s), rfl⟩
  · obtain ⟨h₀, h₁⟩ := (h.chart hA ha g).time_centrePoint s
    have e : ((h.chart hA ha g).centrePoint s).1.2 i =
        (![c (g s), μ (c (g s), g s)] : Fin 2 → ℝ) i := by
      fin_cases i
      · exact h₀
      · exact h₁
    rw [e]
    exact hs.slot_grid g i s

end IsSaddlePatch

/-- Intervals around a moving saddle: the critical times have the slots, and over the intervals
of the first time the critical values lie under the box. -/
structure IsSaddleGrid (D : MovingGrid P k) (μ : ℝ × P → ℝ) (c : P → ℝ)
    (θ : ∀ i, Fin (k i + 1) →o Fin 2) : Prop where
  /-- The critical values are smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- They are strictly concave. -/
  concave : ∀ p, IsConcave fun x ↦ μ (x, p)
  /-- Their critical point. -/
  deriv_centre : ∀ p, deriv (fun x ↦ μ (x, p)) (c p) = 0
  /-- The slots of the critical times. -/
  slots : HasSlots D θ fun p ↦ ![c p, μ (c p, p)]
  /-- The slots go from zero to one. -/
  ends : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1
  /-- Over the intervals of the first time the values lie under the box. -/
  le : ∀ p j X, X ∈ Icc (D.lo 0 j p) (D.hi 0 j p) → μ (X, p) ≤ D.lo 1 0 p

namespace IsSaddleGrid

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {c : P → ℝ} {θ : ∀ i, Fin (k i + 1) →o Fin 2}
  (h : IsSaddleGrid D μ c θ) {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ}
  (hF : ContinuousOn F {q | foldTimes 1 μ q ∈ D.span q.2})
  (hind : ∀ q, foldTimes 1 μ q ∈ D.span q.2 → LinearIndependent ℝ (F q)) (β : Fin m)
include h

/-- The critical point is in the region of the model. -/
theorem centre_mem (p : P) : foldTimes 1 μ (![c p, 0], p) ∈ D.span p := by
  have := h.slots.mem_span h.ends p
  simpa [foldTimes] using this

include hF hind in
/-- Such intervals carry the model of a fold. -/
theorem isFoldModel : IsFoldModel D μ 1 F (some β) where
  ne_zero := one_ne_zero
  smooth := h.smooth
  continuousOn_frame := hF
  frame_indep := hind
  first _ p X j ht hX := (h.le p j X hX).not_gt (ht 1).1
  last _ p X j _ hd := by
    rw [eq_of_fold_critical (h.concave p) hd (h.deriv_centre p)]
    exact h.slots.notMem p 1 j

/-- The model is a patch of saddles. -/
theorem isSaddlePatch :
    IsSaddlePatch (foldPatches D μ 1 F (some β)) ⟨0, Nat.zero_lt_one⟩ μ c where
  eq _ := (subsingleton_toList (some β)).elim _ _
  smooth := h.smooth
  concave := h.concave
  time_eq _ _ := rfl
  deriv_centre := h.deriv_centre
  centre_mem := h.centre_mem

variable [T2Space P] {tag : (Fin 2 → ℝ) × P → ℝ × ℝ}
  (ha : ContinuousOn tag {q | foldTimes 1 μ q ∈ D.span q.2})
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- The model with a cone label at the critical point gives families of saddles. -/
theorem isSaddleAt (hl : ∀ p, IsConeLabel (iteratedDeriv 2 (fun x ↦ μ (x, p)) (c p))
      (F (![c p, 0], p)) (tag (![c p, 0], p))) :
    IsSaddleAt β θ ((h.isFoldModel hF hind β).labelled ha g) :=
  (h.isSaddlePatch β).isSaddleAt (h.isFoldModel hF hind β).isPlaced (fun _ ↦ ha) g hl h.slots

end IsSaddleGrid

end CobordismLow.Sites
