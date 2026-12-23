import Canon.CobordismGeneral.Generation.Proofs.Legs.StarFreeCritical

/-!
# Marked factors of a star family

A factor is marked at a parameter when for some radius the rows of the axis keep more than it from
their intervals over the span, the free critical points with rows up to it exist in the domain at
all scales, and those with rows on it have scaled values below the window, also when added to the
value at any other point of the axis over the span.  This refers to points of the domain only.  A
marked factor is a large one, as the values fall along the rays of the rows; the marked factors
are upward closed, exist at each parameter and form an open set.

## Main definitions

* `CobordismGeneral.Generation.IsStarFactor`: marked factors.

## Main results

* `CobordismGeneral.Generation.IsStarFactor.pair_lt`, `IsStarFactor.isScaleFactor`: they are
  large, also over pairs of points of the span.
* `CobordismGeneral.Generation.IsStarFactor.mono`: they are upward closed.
* `CobordismGeneral.Generation.IsAxisPatch.exists_isStarFactor`,
  `CobordismGeneral.Generation.IsAxisPatch.isOpen_isStarFactor`: a margin.
-/

open Set Filter Function Metric Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}
  {B D : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  {T : Coord (j + 2) × P → Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}

variable (p D dom T F) in
/-- A marked factor at a parameter: positive, and for some radius the rows of the axis over the
span keep more than it from their intervals, free critical points with rows up to it exist in the
domain, and those with rows on it have scaled values below the window over every point of the
span. -/
def IsStarFactor (c : ℝ) (s : P) : Prop :=
  0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s),
    (∀ r : Fin (j + 2), (r : ℕ) < j → j ≤ (r : ℕ) + p → ∀ i,
      δ < max (D.lo r i s - T (Pi.single p X, s) r) (T (Pi.single p X, s) r - D.hi r i s)) ∧
    ∀ e : Coord (j + 2), ‖e‖ ≤ δ → ∀ l ∈ Icc (0 : ℝ) 1, ∃ u, u p = X ∧
      rowPart p u = rowPart p e ∧ IsFreeCritical p F u s l ∧ (axisScale p l u, s) ∈ dom ∧
        (‖rowPart p e‖ = δ → ∀ Y ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
            (D.hi (Fin.last j).castSucc (Fin.last _) s),
          F (Pi.single p Y, s) + c * axisZoom p F (u, s, l) < D.lo (Fin.last (j + 1)) 0 s)

/-- Rows are those of a vector which is no longer. -/
theorem exists_rowPart_eq_of_norm_le (u : Coord (j + 2)) :
    ∃ e, rowPart p e = rowPart p u ∧ ‖e‖ ≤ ‖rowPart p u‖ := by
  refine ⟨fun i ↦ if i < p ∧ (p : ℕ) ≤ (i : ℕ) + j then u i else 0,
    rowPart_eq_iff.2 fun i hi hi' ↦ if_pos ⟨hi, hi'⟩, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  split_ifs with hi
  · have hp := p.isLt
    have hlt := Fin.lt_def.1 hi.1
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (rowPart p u) ⟨(i : ℕ) + j - p, by omega⟩)
    rw [rowPart_apply p (show (i : ℕ) + j - p < j by omega)
      (show j ≤ (i : ℕ) + j - p + p by omega)]
    exact congrArg (fun i ↦ ‖u i‖) (Fin.ext (show (i : ℕ) = (i : ℕ) + j - p + p - j by omega))
  · simp

/-- **Below the window over pairs.** At a free critical point over the intervals of a row the
scaled values are below the window when added to the value at any point of the axis over the
span. -/
theorem IsStarFactor.pair_lt (hF : IsSmoothAlongFibres F univ)
    (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p) {c : ℝ} {s : P}
    (h : IsStarFactor p D dom T F c s) {u : Coord (j + 2)} {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hu : IsFreeCritical p F u s l) (hX : u p ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s))
    {Y : ℝ} (hY : Y ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s))
    {r : Fin (j + 2)} (hr : (r : ℕ) < j) (hr' : j ≤ (r : ℕ) + p) {i : Fin (k r + 1)}
    (hi : rowPart p u r + T (Pi.single p (u p), s) r ∈ Icc (D.lo r i s) (D.hi r i s)) :
    F (Pi.single p Y, s) + c * axisZoom p F (u, s, l) < D.lo (Fin.last (j + 1)) 0 s := by
  obtain ⟨hc, δ, hδ, hstar⟩ := h
  obtain ⟨hgap, hpt⟩ := hstar (u p) hX
  set n := ‖rowPart p u‖
  have hδn : δ < n := by
    refine (hgap r hr hr' i).trans_le (le_trans ?_ (norm_le_pi_norm (rowPart p u) r))
    rw [Real.norm_eq_abs]
    refine max_le ((le_abs_self _).trans' ?_) ((neg_le_abs _).trans' ?_)
    · linarith [hi.1]
    · linarith [hi.2]
  have hn : 0 < n := hδ.trans hδn
  have hθ : 0 ≤ δ / n := div_nonneg hδ.le hn.le
  obtain ⟨e, he, hen⟩ := exists_rowPart_eq_of_norm_le (p := p) u
  obtain ⟨u', hp', hrow', hu', -, hval⟩ := hpt ((δ / n) • e) (by
    rw [norm_smul, Real.norm_of_nonneg hθ]
    exact (mul_le_mul_of_nonneg_left hen hθ).trans (div_mul_cancel₀ δ hn.ne').le) l hl
  have hrow : rowPart p u' = (δ / n) • rowPart p u := by rw [hrow', map_smul, he]
  refine lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
    (hu.le_of_rowPart_eq_smul hF hA hu' hθ ((div_le_one hn).2 hδn.le) hp'.symm hrow) hc.le) _)
    (hval ?_ Y hY)
  rw [map_smul, he, norm_smul, Real.norm_of_nonneg hθ]
  exact div_mul_cancel₀ δ hn.ne'

/-- **A marked factor is large.** -/
theorem IsStarFactor.isScaleFactor (hF : IsSmoothAlongFibres F univ)
    (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p) {c : ℝ} {s : P}
    (h : IsStarFactor p D dom T F c s) : IsScaleFactor p D T F c s :=
  ⟨h.1, fun _ _ hl hu hX _ hr hr' _ hi ↦ h.pair_lt hF hA hl hu hX hX hr hr' hi⟩

/-- A factor above a marked one is marked. -/
theorem IsStarFactor.mono (hF : IsSmoothAlongFibres F univ)
    (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p) {c c' : ℝ} {s : P}
    (h : IsStarFactor p D dom T F c s) (hle : c ≤ c') : IsStarFactor p D dom T F c' s := by
  obtain ⟨hc, δ, hδ, hstar⟩ := h
  refine ⟨hc.trans_le hle, δ, hδ, fun X hX ↦ ⟨(hstar X hX).1, fun e he l hl ↦ ?_⟩⟩
  obtain ⟨u, hp, hrow, hu, hdom, hval⟩ := (hstar X hX).2 e he l hl
  exact ⟨u, hp, hrow, hu, hdom, fun hn Y hY ↦ lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonpos_right hle (hu.nonpos hF hA)) _) (hval hn Y hY)⟩

/-- The point of the span before the last at a position in the unit interval. -/
def spanPoint (D : MovingGrid P k) (t : ℝ) (s : P) : ℝ :=
  (1 - t) * D.lo (Fin.last j).castSucc 0 s + t * D.hi (Fin.last j).castSucc (Fin.last _) s

/-- It depends continuously on the position and the parameter. -/
theorem continuous_spanPoint : Continuous fun z : ℝ × P ↦ spanPoint D z.1 z.2 :=
  ((continuous_const.sub continuous_fst).mul ((D.lo _ 0).continuous.comp continuous_snd)).add
    (continuous_fst.mul ((D.hi _ (Fin.last _)).continuous.comp continuous_snd))

/-- It lies in the span. -/
theorem spanPoint_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : P) : spanPoint D t s ∈
    Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) :=
  convex_Icc (𝕜 := ℝ) _ _
    ⟨le_rfl, (D.lo_lt_hi _ 0 s).le.trans (D.monotone_hi _ s (Fin.le_last 0))⟩
    ⟨(D.lo_lt_hi _ 0 s).le.trans (D.monotone_hi _ s (Fin.le_last 0)), le_rfl⟩
    (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- Each point of the span is one of these. -/
theorem exists_spanPoint_eq {s : P} {X : ℝ} (hX : X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
    (D.hi (Fin.last j).castSucc (Fin.last _) s)) : ∃ t ∈ Icc (0 : ℝ) 1, spanPoint D t s = X := by
  rw [← segment_eq_Icc (hX.1.trans hX.2), segment_eq_image] at hX
  exact hX

namespace IsAxisPatch

variable (h : IsAxisPatch p B dom T F) (hD : IsAxisSqueeze p B D dom F)
include h hD

/-- The value of a lower time on the axis over the span is off the intervals. -/
theorem notMem_Icc_squeeze {s : P} {X : ℝ} (hX : X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
    (D.hi (Fin.last j).castSucc (Fin.last _) s)) {r : Fin (j + 2)} (hr : (r : ℕ) < j)
    (i : Fin (k r + 1)) : T (Pi.single p X, s) r ∉ Icc (D.lo r i s) (D.hi r i s) := by
  obtain ⟨e, e'⟩ := hD.lower r hr i s
  rw [e, e']
  exact h.notMem_Icc_axis (hD.axis_mem s X hX) (Fin.le_def.2 (by simp; omega)) i

/-- The rows of the axis keep their distance near a parameter. -/
theorem eventually_gap {s₀ : P} {δ₀ : ℝ} (hgap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin (j + 2),
      (r : ℕ) < j → j ≤ (r : ℕ) + p → ∀ i,
      δ₀ < max (D.lo r i s₀ - T (Pi.single p (spanPoint D t s₀), s₀) r)
        (T (Pi.single p (spanPoint D t s₀), s₀) r - D.hi r i s₀)) :
    ∀ᶠ z : P × ℝ in 𝓝 (s₀, δ₀), ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin (j + 2), ∀ i, (r : ℕ) < j →
      j ≤ (r : ℕ) + p → z.2 < max (D.lo r i z.1 - T (Pi.single p (spanPoint D t z.1), z.1) r)
        (T (Pi.single p (spanPoint D t z.1), z.1) r - D.hi r i z.1) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦
    eventually_all.2 fun r ↦ eventually_all.2 fun i ↦ ?_
  by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
  swap
  · exact .of_forall fun _ e e' ↦ absurd ⟨e, e'⟩ hr
  have hax : Continuous fun z : (P × ℝ) × ℝ ↦
      ((Pi.single p (spanPoint D z.2 z.1.1) : Coord (j + 2)), z.1.1) :=
    ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp (continuous_spanPoint.comp
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_fst.comp continuous_fst)
  have hT : ContinuousAt (fun z : (P × ℝ) × ℝ ↦
      T (Pi.single p (spanPoint D z.2 z.1.1), z.1.1) r) ((s₀, δ₀), t) :=
    (continuous_apply r).continuousAt.comp ((h.smooth.continuousOn.continuousAt
      (h.isOpen.mem_nhds (hD.axis_mem s₀ _ (spanPoint_mem ht s₀)))).comp_of_eq
        hax.continuousAt rfl)
  have hlo : Continuous fun z : (P × ℝ) × ℝ ↦ D.lo r i z.1.1 :=
    (D.lo r i).continuous.comp (continuous_fst.comp continuous_fst)
  have hhi : Continuous fun z : (P × ℝ) × ℝ ↦ D.hi r i z.1.1 :=
    (D.hi r i).continuous.comp (continuous_fst.comp continuous_fst)
  filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually_lt
    ((hlo.continuousAt.sub hT).max (hT.sub hhi.continuousAt)) (hgap t ht r hr.1 hr.2 i)]
    with z hz _ _
  exact hz

omit hD in
/-- The free critical points in the domain persist. -/
theorem eventually_exists_mem_dom {u : Coord (j + 2)} {s : P} {l : ℝ}
    (hu : IsFreeCritical p F u s l) (hdom : (axisScale p l u, s) ∈ dom) {e : Coord (j + 2)}
    (he : rowPart p u = rowPart p e) {O : Set (Coord (j + 2) × P × ℝ)} (hO : O ∈ 𝓝 (u, s, l))
    {t : ℝ} (ht : spanPoint D t s = u p) :
    ∀ᶠ z : ℝ × Coord (j + 2) × P × ℝ in 𝓝 (t, e, s, l), ∃ x, (x, z.2.2.1, z.2.2.2) ∈ O ∧
      (axisScale p z.2.2.2 x, z.2.2.1) ∈ dom ∧ x p = spanPoint D z.1 z.2.2.1 ∧
        rowPart p x = rowPart p z.2.1 ∧ IsFreeCritical p F x z.2.2.1 z.2.2.2 := by
  have hdomO : {q : Coord (j + 2) × P × ℝ | (axisScale p q.2.2 q.1, q.2.1) ∈ dom} ∈
      𝓝 (u, s, l) := by
    refine (h.isOpen.preimage ?_).mem_nhds hdom
    refine Continuous.prodMk ?_ (continuous_fst.comp continuous_snd)
    change Continuous fun q : Coord (j + 2) × P × ℝ ↦ axisPart p q.1 + q.2.2 • axisCross p q.1
    fun_prop
  have hg : Continuous fun z : ℝ × Coord (j + 2) × P × ℝ ↦
      (spanPoint D z.1 z.2.2.1, z.2) :=
    (continuous_spanPoint.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk continuous_snd
  have hev := hu.eventually_exists h.smooth_func h.isAxisFunction he (inter_mem hO hdomO)
  rw [← ht] at hev
  exact ((hg.continuousAt (x := (t, e, s, l))).eventually hev).mono
    fun z ⟨x, ⟨hxO, hxd⟩, hx⟩ ↦ ⟨x, hxO, hxd, hx⟩

/-- Near zero every row part is met in the domain by free critical points over the span at all
factors. -/
theorem eventually_forall_exists_isFreeCritical (s : P) :
    ∀ᶠ e in 𝓝 (0 : Coord (j + 2)), ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ x,
      (axisScale p w.2 x, s) ∈ dom ∧ x p = spanPoint D w.1 s ∧ rowPart p x = rowPart p e ∧
        IsFreeCritical p F x s w.2 := by
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    fun w hw ↦ ?_
  have hev := h.eventually_exists_mem_dom
    (isFreeCritical_single h.smooth_func h.isAxisFunction (spanPoint D w.1 s) s w.2)
    (by rw [axisScale_single]; exact hD.axis_mem s _ (spanPoint_mem hw.1 s)) (e := 0)
    (by rw [map_zero]; exact rowPart_eq_zero_of_after fun i hi ↦ Pi.single_eq_of_ne hi.ne _)
    univ_mem (t := w.1) (Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p _).symm
  have hg : Continuous fun z : Coord (j + 2) × ℝ × ℝ ↦ (z.2.1, z.1, s, z.2.2) := by fun_prop
  exact ((hg.continuousAt (x := ((0 : Coord (j + 2)), w))).eventually hev).mono
    fun z ⟨x, _, hx⟩ ↦ ⟨x, hx⟩

/-- **Marked factors exist.** -/
theorem exists_isStarFactor (s : P) : ∃ c, IsStarFactor p D dom T F c s := by
  -- the radius
  have hgap := h.eventually_gap hD (s₀ := s) (δ₀ := 0) fun t ht r hr _ i ↦ by
    have := h.notMem_Icc_squeeze hD (spanPoint_mem ht s) hr i
    rw [mem_Icc, not_and_or, not_le, not_le] at this
    exact lt_max_iff.2 (this.imp sub_pos.2 sub_pos.2)
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.1 (h.eventually_forall_exists_isFreeCritical hD s)
  obtain ⟨δ, ⟨hgapδ, hδr⟩, hδ : 0 < δ⟩ :=
    ((((Continuous.prodMk_right s).continuousAt.eventually hgap).and
      (eventually_lt_nhds hr)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hpt : ∀ e : Coord (j + 2), ‖e‖ ≤ δ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∃ x,
      (axisScale p l x, s) ∈ dom ∧ x p = spanPoint D t s ∧ rowPart p x = rowPart p e ∧
        IsFreeCritical p F x s l := fun e he t ht l hl ↦
    hball (by rw [dist_zero_right]; exact he.trans_lt hδr) (t, l) ⟨ht, hl⟩
  -- the factor
  have hZ : Continuous (axisZoom p F) :=
    continuousOn_univ.1 (isSmoothAlongFibres_axisZoom p h.smooth_func).continuousOn
  have hax : Continuous fun q : (ℝ × ℝ) × Coord (j + 2) × P × ℝ ↦
      ((Pi.single p q.1.2 : Coord (j + 2)), q.2.2.1) :=
    ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp
      (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hg : Continuous fun q : (ℝ × ℝ) × Coord (j + 2) × P × ℝ ↦
      q.1.1 * (F (Pi.single p q.1.2, q.2.2.1) - D.lo (Fin.last (j + 1)) 0 q.2.2.1) +
        axisZoom p F q.2 :=
    ((continuous_fst.comp continuous_fst).mul
      (((continuousOn_univ.1 h.smooth_func.continuousOn).comp hax).sub
        ((D.lo _ 0).continuous.comp (by fun_prop)))).add (hZ.comp continuous_snd)
  have hκ : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ w ∈ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
      closedBall (0 : Coord (j + 2)) δ) ×ˢ Icc (0 : ℝ) 1, ‖rowPart p w.1.2‖ = δ → ∀ x,
      x p = spanPoint D w.1.1.1 s → rowPart p x = rowPart p w.1.2 →
        IsFreeCritical p F x s w.1.1.2 →
          κ * (F (Pi.single p (spanPoint D w.2 s), s) - D.lo (Fin.last (j + 1)) 0 s) +
            axisZoom p F (x, s, w.1.1.2) < 0 := by
    refine (((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).prod
      isCompact_Icc).eventually_forall_of_forall_eventually fun ⟨⟨⟨t, l⟩, e⟩, t'⟩ ⟨hw, _⟩ ↦ ?_
    by_cases hn : ‖rowPart p e‖ = δ
    swap
    · have hc : Continuous fun z : ℝ × ((ℝ × ℝ) × Coord (j + 2)) × ℝ ↦
          ‖rowPart p z.2.1.2‖ := by
        fun_prop
      filter_upwards [(hc.continuousAt (x := ((0 : ℝ), ((t, l), e), t'))).eventually_ne hn]
        with z hz h'
      exact absurd h' hz
    obtain ⟨x, hxd, hxp, hxr, hx⟩ :=
      hpt e (mem_closedBall_zero_iff.1 hw.2) t hw.1.1 l hw.1.2
    have hneg : (0 : ℝ) * (F (Pi.single p (spanPoint D t' s), s) -
        D.lo (Fin.last (j + 1)) 0 s) +
        axisZoom p F (x, s, l) < 0 := by
      rw [zero_mul, zero_add]
      refine hx.neg h.smooth_func h.isAxisFunction fun e₀ ↦ hδ.ne' ?_
      rw [← hn, ← hxr, e₀, norm_zero]
    have hnhds : ∀ᶠ q in 𝓝 (((0 : ℝ), spanPoint D t' s), x, s, l),
        q.1.1 * (F (Pi.single p q.1.2, q.2.2.1) - D.lo (Fin.last (j + 1)) 0 q.2.2.1) +
          axisZoom p F q.2 < 0 :=
      hg.continuousAt.eventually_lt continuousAt_const hneg
    rw [nhds_prod_eq, eventually_prod_iff] at hnhds
    obtain ⟨pK, hpK, pO, hpO, hval⟩ := hnhds
    have hev := h.eventually_exists_mem_dom hx hxd hxr hpO (t := t) hxp.symm
    have hmap : Continuous fun z : ℝ × ((ℝ × ℝ) × Coord (j + 2)) × ℝ ↦
        (z.2.1.1.1, z.2.1.2, s, z.2.1.1.2) := by fun_prop
    have hY : Continuous fun z : ℝ × ((ℝ × ℝ) × Coord (j + 2)) × ℝ ↦
        (z.1, spanPoint D z.2.2 s) :=
      continuous_fst.prodMk (continuous_spanPoint.comp
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    filter_upwards [(hmap.continuousAt (x := ((0 : ℝ), ((t, l), e), t'))).eventually hev,
      (hY.continuousAt (x := ((0 : ℝ), ((t, l), e), t'))).eventually hpK]
      with z ⟨x', hx'O, _, hx'p, hx'r, hx'⟩ hzK _ y hyp hyr hy
    obtain rfl : y = x' := hy.eq h.smooth_func h.isAxisFunction hx' (hyp.trans hx'p.symm)
      (hyr.trans hx'r.symm)
    exact hval hzK hx'O
  obtain ⟨κ, hκ, hκ₀ : 0 < κ⟩ :=
    ((hκ.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨κ⁻¹, inv_pos.2 hκ₀, δ, hδ, fun X hX ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_spanPoint_eq hX
  refine ⟨fun r hr hr' i ↦ hgapδ t ht r i hr hr', fun e he l hl ↦ ?_⟩
  obtain ⟨x, hxd, hxp, hxr, hx⟩ := hpt e he t ht l hl
  refine ⟨x, hxp, hxr, hx, hxd, fun hn Y hY ↦ ?_⟩
  obtain ⟨t', ht', rfl⟩ := exists_spanPoint_eq hY
  have hval := hκ (((t, l), e), t') ⟨⟨⟨ht, hl⟩, mem_closedBall_zero_iff.2 he⟩, ht'⟩ hn x hxp hxr hx
  have h₁ := mul_lt_mul_of_pos_left hval (inv_pos.2 hκ₀)
  rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hκ₀.ne', one_mul] at h₁
  linarith

/-- **The marked factors form an open set.** -/
theorem isOpen_isStarFactor : IsOpen {z : P × ℝ | IsStarFactor p D dom T F z.2 z.1} := by
  refine isOpen_iff_eventually.2 fun ⟨s₀, c₀⟩ hz₀ ↦ ?_
  obtain ⟨hc₀ : 0 < c₀, δ, hδ, hstar⟩ := hz₀
  have hgap : ∀ᶠ z : P × ℝ in 𝓝 (s₀, c₀), ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin (j + 2), ∀ i,
      (r : ℕ) < j → j ≤ (r : ℕ) + p → δ < max (D.lo r i z.1 - T (Pi.single p (spanPoint D t z.1),
        z.1) r) (T (Pi.single p (spanPoint D t z.1), z.1) r - D.hi r i z.1) := by
    have hev := h.eventually_gap hD (s₀ := s₀) (δ₀ := δ) fun t ht r hr hr' i ↦
      (hstar _ (spanPoint_mem ht s₀)).1 r hr hr' i
    have hg : Continuous fun z : P × ℝ ↦ (z.1, δ) := by fun_prop
    exact (hg.continuousAt (x := (s₀, c₀))).eventually hev
  have hpt : ∀ᶠ z : P × ℝ in 𝓝 (s₀, c₀), ∀ w ∈ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
      closedBall (0 : Coord (j + 2)) δ) ×ˢ Icc (0 : ℝ) 1, ∃ x,
      x p = spanPoint D w.1.1.1 z.1 ∧
      rowPart p x = rowPart p w.1.2 ∧ IsFreeCritical p F x z.1 w.1.1.2 ∧
      (axisScale p w.1.1.2 x, z.1) ∈ dom ∧ (‖rowPart p w.1.2‖ = δ →
        F (Pi.single p (spanPoint D w.2 z.1), z.1) + z.2 * axisZoom p F (x, z.1, w.1.1.2) <
          D.lo (Fin.last (j + 1)) 0 z.1) := by
    refine (((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).prod
      isCompact_Icc).eventually_forall_of_forall_eventually
        fun ⟨⟨⟨t, l⟩, e⟩, t'⟩ ⟨hw, ht'⟩ ↦ ?_
    obtain ⟨x, hxp, hxr, hx, hxd, hval⟩ :=
      (hstar _ (spanPoint_mem hw.1.1 s₀)).2 e (mem_closedBall_zero_iff.1 hw.2) l hw.1.2
    have hmap : Continuous fun z : (P × ℝ) × ((ℝ × ℝ) × Coord (j + 2)) × ℝ ↦
        (z.2.1.1.1, z.2.1.2, z.1.1, z.2.1.1.2) := by fun_prop
    by_cases hn : ‖rowPart p e‖ = δ
    · have hax : Continuous fun q : (ℝ × ℝ) × Coord (j + 2) × P × ℝ ↦
          ((Pi.single p q.1.2 : Coord (j + 2)), q.2.2.1) :=
        ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp
          (continuous_snd.comp continuous_fst)).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hg : Continuous fun q : (ℝ × ℝ) × Coord (j + 2) × P × ℝ ↦
          F (Pi.single p q.1.2, q.2.2.1) + q.1.1 * axisZoom p F q.2 -
            D.lo (Fin.last (j + 1)) 0 q.2.2.1 :=
        (((continuousOn_univ.1 h.smooth_func.continuousOn).comp hax).add
          ((continuous_fst.comp continuous_fst).mul ((continuousOn_univ.1
            (isSmoothAlongFibres_axisZoom p h.smooth_func).continuousOn).comp
              continuous_snd))).sub ((D.lo _ 0).continuous.comp (by fun_prop))
      have hnhds : ∀ᶠ q in 𝓝 ((c₀, spanPoint D t' s₀), x, s₀, l),
          F (Pi.single p q.1.2, q.2.2.1) + q.1.1 * axisZoom p F q.2 -
            D.lo (Fin.last (j + 1)) 0 q.2.2.1 < 0 :=
        hg.continuousAt.eventually_lt continuousAt_const
          (sub_neg.2 (hval hn _ (spanPoint_mem ht' s₀)))
      rw [nhds_prod_eq, eventually_prod_iff] at hnhds
      obtain ⟨pK, hpK, pO, hpO, hneg⟩ := hnhds
      have hY : Continuous fun z : (P × ℝ) × ((ℝ × ℝ) × Coord (j + 2)) × ℝ ↦
          (z.1.2, spanPoint D z.2.2 z.1.1) :=
        (continuous_snd.comp continuous_fst).prodMk (continuous_spanPoint.comp
          ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)))
      filter_upwards [(hmap.continuousAt (x := ((s₀, c₀), ((t, l), e), t'))).eventually
          (h.eventually_exists_mem_dom hx hxd hxr hpO (t := t) hxp.symm),
        (hY.continuousAt (x := ((s₀, c₀), ((t, l), e), t'))).eventually hpK]
        with z ⟨x', hx'O, hx'd, hx'p, hx'r, hx'⟩ hzK
      exact ⟨x', hx'p, hx'r, hx', hx'd, fun _ ↦ sub_neg.1 (hneg hzK hx'O)⟩
    · have hc : Continuous fun z : (P × ℝ) × ((ℝ × ℝ) × Coord (j + 2)) × ℝ ↦
          ‖rowPart p z.2.1.2‖ := by
        fun_prop
      filter_upwards [(hmap.continuousAt (x := ((s₀, c₀), ((t, l), e), t'))).eventually
          (h.eventually_exists_mem_dom hx hxd hxr univ_mem (t := t) hxp.symm),
        (hc.continuousAt (x := ((s₀, c₀), ((t, l), e), t'))).eventually_ne hn]
        with z ⟨x', _, hx'd, hx'p, hx'r, hx'⟩ hz
      exact ⟨x', hx'p, hx'r, hx', hx'd, fun h' ↦ absurd h' hz⟩
  filter_upwards [hgap, hpt, continuous_snd.continuousAt.eventually_const_lt hc₀]
    with z hzg hzp hzc
  refine ⟨hzc, δ, hδ, fun X hX ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_spanPoint_eq hX
  refine ⟨fun r hr hr' i ↦ hzg t ht r i hr hr', fun e he l hl ↦ ?_⟩
  obtain ⟨x, hxp, hxr, hx, hxd, -⟩ := hzp (((t, l), e), 0)
    ⟨⟨⟨ht, hl⟩, mem_closedBall_zero_iff.2 he⟩, left_mem_Icc.2 zero_le_one⟩
  refine ⟨x, hxp, hxr, hx, hxd, fun hn Y hY ↦ ?_⟩
  obtain ⟨t', ht', rfl⟩ := exists_spanPoint_eq hY
  obtain ⟨y, hyp, hyr, hy, -, hval⟩ := hzp (((t, l), e), t')
    ⟨⟨⟨ht, hl⟩, mem_closedBall_zero_iff.2 he⟩, ht'⟩
  obtain rfl : y = x := hy.eq h.smooth_func h.isAxisFunction hx (hyp.trans hxp.symm)
    (hyr.trans hxr.symm)
  exact hval hn

end IsAxisPatch

end CobordismGeneral.Generation
