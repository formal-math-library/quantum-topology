/-
The rule of a broken surface diagram along its double curves implies the rule at triple points.
-/
import Canon.Lemmas.SurfaceKnot.GermRules
import Canon.Lemmas.SurfaceKnot.OfKnotRegular

/-!
# The rule along double curves

The colours of a broken surface diagram follow a rule along the curves in which two sheets meet.
At a triple point the top and the middle sheet meet in a curve that goes on beyond the triple point
on both sides, so the rule at the other points of this curve implies the rule there.

## Main results

* `obeysRules_of_double`: the rule at the points of exactly two sheets suffices.
-/

open scoped RealInnerProductSpace
open Set Filter Topology Metric Quandles

namespace Checks.SurfaceKnotRegions

open SurfaceKnot SurfaceKnot.Family

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M} {e : Family A}
  {t : ℝ} {X : Type*} {c : M → X}

omit [T2Space M] in
/-- Colours that are constant on connected pieces with nothing above are constant near an immersed
point with nothing above. -/
theorem eventually_eq_of_nil (h : e.IsRegularAt t)
    (sheet : ∀ S : Set M, IsPreconnected S → (∀ p ∈ S, e.sheetsAbove t (e.toFun t p) = []) →
      ∀ p ∈ S, ∀ q ∈ S, c p = c q) {a : M} (ha : e.IsImmersedAt t a)
    (hl : e.sheetsAbove t (e.toFun t a) = []) : ∀ᶠ p in 𝓝 a, c p = c a := by
  have hN := eventually_sheetsAbove_shadow h ha
  simp only [hl, List.filter_nil, List.map_nil] at hN
  set x₀ := A.chart a a
  have hx : x₀ ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  have hsymm : Tendsto (A.chart a).symm (𝓝 x₀) (𝓝 a) :=
    (A.chart a).tendsto_symm (A.mem_source a)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((A.chart a).open_target.eventually_mem hx).and (hsymm.eventually hN))
  have hS : IsPreconnected ((A.chart a).symm '' ball x₀ r) :=
    (convex_ball x₀ r).isPreconnected.image _
      ((A.chart a).symm.continuousOn.mono fun x hx => (hball x hx).1)
  filter_upwards [(A.chart a).open_source.mem_nhds (A.mem_source a),
    ((A.chart a).continuousAt (A.mem_source a)).eventually (ball_mem_nhds x₀ hr)] with p hp hpb
  refine sheet _ hS ?_ p ⟨_, hpb, (A.chart a).left_inv hp⟩ a
    ⟨x₀, mem_ball_self hr, (A.chart a).left_inv (A.mem_source a)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hball x hx).2

/-- Colours that are constant on connected pieces with nothing above, that give an under point the
colour of nearby points on the negative sides, and that follow the rule where exactly two sheets
meet, follow it at triple points too. -/
theorem obeysRules_of_double [Quandle X] (h : e.IsRegularAt t)
    (sheet : ∀ S : Set M, IsPreconnected S → (∀ p ∈ S, e.sheetsAbove t (e.toFun t p) = []) →
      ∀ p ∈ S, ∀ q ∈ S, c p = c q)
    (negative : ∀ a, e.sheetsAbove t (e.toFun t a) ≠ [] → ∀ N ∈ 𝓝 a, ∃ p ∈ N,
      (∀ d ∈ e.sheetsAbove t (e.toFun t a), e.sideAt t d (e.shadow t p) < 0) ∧ c p = c a)
    (double : ∀ a b, e.sheetsAbove t (e.toFun t a) = [b] →
      (∀ d, e.shadow t d = e.shadow t a → d = a ∨ d = b) → ∀ N ∈ 𝓝 a, ∃ p ∈ N,
        0 < e.sideAt t b (e.shadow t p) ∧ c p = c b ◃ c a) : e.ObeysRules t c where
  sheet := sheet
  negative := negative
  positive a b hl N hN := by
    obtain ⟨hb1, hb2⟩ := h.mem_sheetsAbove.1 (show b ∈ e.sheetsAbove t (e.toFun t a) by simp [hl])
    have hb1' : e.shadow t b = e.shadow t a := hb1
    have hb : e.IsImmersedAt t b :=
      h.isImmersedAt_of_mem (show b ∈ e.sheetsAbove t (e.toFun t a) by simp [hl])
    have hab : a ≠ b := fun h0 => lt_irrefl _ (h0 ▸ hb2 : e.level t b < e.level t b)
    have ha : e.IsImmersedAt t a := by
      by_contra ha
      exact hab (h.branch_alone a b ha hb1').symm
    -- coordinates of the sheet in which the curve under `b` is a line
    obtain ⟨k, hk, hside⟩ := hasStrictFDerivAt_sideAt (e := e) (t := t) hb
    rw [hb1'] at hside
    set m := cross₃ (e.normal t b) (e.normal t a) with hm
    set f : E3 → ℝ × ℝ := fun x => (e.sideAt t b x, ⟪m, x - e.shadow t a⟫) with hf
    have hfd : HasStrictFDerivAt f ((k • innerSL ℝ (e.normal t b)).prod (innerSL ℝ m))
        (e.shadow t a) := by
      refine hside.prodMk ?_
      exact ((innerSL ℝ m).hasStrictFDerivAt.comp (e.shadow t a)
        ((hasStrictFDerivAt_id _).sub_const (e.shadow t a))).congr_fderiv (by ext; simp)
    have hf0 : f (e.shadow t a) = 0 := by
      simp [hf, ← hb1', sideAt_self hb]
    have hker : ∀ η, ⟪e.normal t a, η⟫ = 0 →
        ((k • innerSL ℝ (e.normal t b)).prod (innerSL ℝ m)) η = 0 → η = 0 := by
      intro η h0 hη
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, smul_apply, smul_eq_mul,
        innerSL_apply_apply, mul_eq_zero] at hη
      refine eq_zero_of_inner_eq_zero ?_ h0 (hη.1.resolve_left hk.ne') hη.2
      exact h.det₃_double_ne_zero hab hb1'
    -- what holds near `a`
    have hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t b)) := by
      rw [hb1']
      exact (proj.continuous.comp (e.continuous_toFun t)).tendsto a
    have hcb : ∀ᶠ p in 𝓝 a, c (e.pointAt t b (e.shadow t p)) = c b :=
      ((tendsto_pointAt hb).comp hsh).eventually (eventually_eq_of_nil h sheet hb
        (h.sheetsAbove_of_eq_append (l₁ := []) hl))
    have hnear : ∀ᶠ p in 𝓝 a, (e.sheetsAbove t (e.toFun t p) =
        ([b].filter fun d => decide (e.sideAt t d (e.shadow t p) = 0)).map
          fun d => e.pointAt t d (e.shadow t p)) ∧
        (e.sideAt t b (e.shadow t p) = 0 →
          ∀ᶠ x in 𝓝 (e.shadow t p), (e.positiveSide t (e.pointAt t b (e.shadow t p)) x = true ↔
            0 < e.sideAt t b x)) ∧ c (e.pointAt t b (e.shadow t p)) = c b ∧ p ∈ N :=
      (hl ▸ eventually_sheetsAbove_shadow h ha).and
        ((eventually_positiveSide_pointAt hb hb1').and (hcb.and hN))
    obtain ⟨r, hr, ι, hι0, hιc, hι, hU⟩ := e.exists_sheetCoords ha hfd hker hnear
    rw [hf0] at hι0 hιc hι hU
    have hside' : ∀ x ∈ ball (0 : ℝ × ℝ) r, e.sideAt t b (e.shadow t (ι x)) = x.1 := fun x hx =>
      congrArg Prod.fst (hι x hx).2
    -- the half on the negative side has one colour
    have hneg : ∀ x ∈ ball (0 : ℝ × ℝ) r, ∀ y ∈ ball (0 : ℝ × ℝ) r, x.1 < 0 → y.1 < 0 →
        c (ι x) = c (ι y) := by
      intro x hx y hy hx0 hy0
      have hsub : segment ℝ x y ⊆ ball 0 r := (convex_ball _ _).segment_subset hx hy
      refine sheet _ ((convex_segment x y).isPreconnected.image ι (hιc.mono hsub)) ?_ _
        ⟨x, left_mem_segment ℝ x y, rfl⟩ _ ⟨y, right_mem_segment ℝ x y, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : z.1 < 0 := by
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
        exact (convex_Iio (0 : ℝ)) hx0 hy0 hu hv huv
      rw [(hι z (hsub hz)).1.1, List.filter_cons_of_neg (by simp [hside' z (hsub hz), hz0.ne])]
      rfl
    -- a point of the curve at which only two sheets meet
    obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, ∀ x ∈ ball (0 : ℝ × ℝ) ρ, ι '' ball 0 r ∈ 𝓝 (ι x) :=
      Metric.eventually_nhds_iff_ball.1 ((hιc.continuousAt (ball_mem_nhds 0 hr)).eventually
        (by rw [hι0]; exact eventually_eventually_nhds.2 hU))
    have hmem : ∀ y ∈ Ioo 0 (min ρ r),
        ((0 : ℝ), y) ∈ ball (0 : ℝ × ℝ) ρ ∧ ((0 : ℝ), y) ∈ ball (0 : ℝ × ℝ) r := by
      intro y hy
      simp only [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hy.1,
        max_eq_right hy.1.le]
      exact ⟨hy.2.trans_le (min_le_left _ _), hy.2.trans_le (min_le_right _ _)⟩
    obtain ⟨y, hy, hyT⟩ : ∃ y ∈ Ioo 0 (min ρ r), ∀ τ ∈ e.triples t, τ 1 ≠ ι (0, y) := by
      by_contra hcon
      push Not at hcon
      have hinj : InjOn (fun y : ℝ => ι (0, y)) (Ioo 0 (min ρ r)) := by
        intro y hy y' hy' hyy
        have := congrArg (fun q => (f (e.shadow t q)).2) hyy
        simp only [(hι _ (hmem y hy).2).2, (hι _ (hmem y' hy').2).2] at this
        exact this
      refine Ioo_infinite (lt_min hρ hr) (Finite.of_finite_image
        ((h.finite_triples.image fun τ => τ 1).subset ?_) hinj)
      rintro _ ⟨y, hy, rfl⟩
      exact hcon y hy
    obtain ⟨-, hyr⟩ := hmem y hy
    have hpU := hρU _ (hmem y hy).1
    have hp0 := hside' _ hyr
    obtain ⟨hlist, hequiv, hcp, -⟩ := (hι _ hyr).1
    generalize ι (0, y) = p at hyT hpU hp0 hlist hequiv hcp
    rw [List.filter_cons_of_pos (by simp [hp0]), List.filter_nil, List.map_singleton] at hlist
    have hequiv' := hequiv hp0
    generalize e.pointAt t b (e.shadow t p) = b' at hlist hequiv' hcp
    obtain ⟨hbs, hbl⟩ := h.mem_sheetsAbove.1
      (show b' ∈ e.sheetsAbove t (e.toFun t p) by simp [hlist])
    have hbs' : e.shadow t b' = e.shadow t p := hbs
    have hbl' : e.level t p < e.level t b' := hbl
    have hexact : ∀ d, e.shadow t d = e.shadow t p → d = p ∨ d = b' := by
      intro d hd
      by_contra hne
      obtain ⟨hdp, hdb⟩ := not_or.1 hne
      have hlt : e.level t d < e.level t p := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => hdb ?_) (e.level_ne hdp hd)
        have hd' : d ∈ e.sheetsAbove t (e.toFun t p) := h.mem_sheetsAbove.2 ⟨hd, hlt⟩
        rwa [hlist, List.mem_singleton] at hd'
      refine hyT ![d, p, b'] ⟨⟨?_, fun i j => ?_⟩, hlt, hbl'⟩ rfl
      · refine Function.Injective.of_comp (f := e.level t) (StrictMono.injective
          (Fin.strictMono_iff_lt_succ.2 fun i => ?_))
        fin_cases i
        exacts [hlt, hbl']
      · fin_cases i <;> fin_cases j <;> simp [hd, hbs']
    have hp : e.IsImmersedAt t p := by
      by_contra hp
      exact hbl'.ne' (congrArg (e.level t) (h.branch_alone p b' hp hbs'))
    -- the colours on both sides of the curve there
    have hshp : Tendsto (e.shadow t) (𝓝 p) (𝓝 (e.shadow t p)) :=
      (proj.continuous.comp (e.continuous_toFun t)).tendsto p
    have hNp := inter_mem hpU ((hshp.eventually hequiv').and (eventually_sheetsAbove_shadow h hp))
    obtain ⟨_, ⟨⟨x₁, hx₁, rfl⟩, he₁, hL₁⟩, hs₁, hc₁⟩ := negative p (by simp [hlist]) _ hNp
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hs₂, hc₂⟩ := negative a (by simp [hl]) _ hU
    obtain ⟨_, ⟨⟨x₃, hx₃, rfl⟩, he₃, -⟩, hs₃, hc₃⟩ := double p b' hlist hexact _ hNp
    have hs₁' := hs₁ b' (by simp [hlist])
    have hs₂' := hs₂ b (by simp [hl])
    rw [hside' x₂ hx₂] at hs₂'
    have hx₁0 : x₁.1 < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) fun h0 => ?_
      · have h1 := he₁.2 ((hside' x₁ hx₁).symm ▸ hpos)
        exact hs₁'.not_gt (of_decide_eq_true h1)
      · rw [hlist, List.filter_cons_of_neg (by simp [hs₁'.ne]), (hι x₁ hx₁).1.1,
          List.filter_cons_of_pos (by simp [hside' x₁ hx₁, h0])] at hL₁
        simp at hL₁
    refine ⟨ι x₃, (hι x₃ hx₃).1.2.2.2, he₃.1 (decide_eq_true hs₃), ?_⟩
    rw [hc₃, hcp, ← hc₁, ← hc₂, hneg x₁ hx₁ x₂ hx₂ hx₁0 hs₂']

end Checks.SurfaceKnotRegions
