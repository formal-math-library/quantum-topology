/-
The oriented smoothing of all crossings of a plane diagram inside small discs.
-/
import Canon.Diagram.SeifertSmoothing
import Canon.Diagram.ClosedBraidDiagram
import Canon.Lemmas.Diagram.SmoothingCurves
import Canon.Lemmas.Diagram.SmoothingFrameMerge
import Canon.Lemmas.Diagram.SmoothingFrameSelf
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Seifert smoothings exist

About each crossing a small disc meets the diagram in two arcs, one through each branch, along
which the distance from the crossing first falls and then rises.  A frame with corners narrow
against the disc smooths the crossing inside the disc; the smoothed diagram meets this disc and
the other discs again in two arcs, so the crossings can be smoothed one after the other.

## Main definitions

* `Diagram.PlaneDiagram.TwoArcs`: a disc meets a diagram in two arcs given by a point on each.

## Main results

* `Diagram.PlaneDiagram.exists_isSeifertSmoothing`: every diagram has a smoothing inside discs as
  small as desired.
* `Diagram.PlaneDiagram.exists_isSeifertSmoothing_notMem`: a closed braid diagram about `O` has
  one inside discs that miss `O`.
-/

open Set Filter Metric

open scoped Topology ContDiff RealInnerProductSpace

namespace Diagram

namespace PlaneDiagram

variable {k : ℕ} {D : PlaneDiagram k} {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {ρ : ℝ} {x : Bool → Fin k × ℝ} {α β : Bool → ℝ}

/-- The disc with centre `c` and radius `r` contains of `D` just the two arcs of the parameters
within `[-α a, β a]` of the points `x a`, only their ends on the boundary circle, and these
parameters are different points of the circles. -/
structure TwoArcs (D : PlaneDiagram k) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : Bool → Fin k × ℝ) (α β : Bool → ℝ) : Prop where
  left_pos : ∀ a, 0 < α a
  right_pos : ∀ a, 0 < β a
  eq_of_sameParam : ∀ a a' t t', t ∈ Icc (-α a) (β a) → t' ∈ Icc (-α a') (β a') →
    SameParam (x a).1 (x a').1 ((x a).2 + t) ((x a').2 + t') → a = a' ∧ t = t'
  mem_closedBall_iff : ∀ l σ, D l σ ∈ closedBall c r ↔
    ∃ a, ∃ t ∈ Icc (-α a) (β a), SameParam l (x a).1 σ ((x a).2 + t)
  mem_ball_iff : ∀ l σ, D l σ ∈ ball c r ↔
    ∃ a, ∃ t ∈ Ioo (-α a) (β a), SameParam l (x a).1 σ ((x a).2 + t)

/-- Two arcs may be based at the same points of the circles with other parameters. -/
theorem TwoArcs.congr (h : D.TwoArcs c r x α β) {y : Bool → Fin k × ℝ}
    (hy : ∀ a, SameParam (y a).1 (x a).1 (y a).2 (x a).2) : D.TwoArcs c r y α β := by
  have hyt : ∀ a t, SameParam (y a).1 (x a).1 ((y a).2 + t) ((x a).2 + t) := fun a t =>
    SmoothingFrame.sameParam_add_right (hy a) t
  refine ⟨h.left_pos, h.right_pos, fun a a' t t' ht ht' hs => h.eq_of_sameParam a a' t t' ht ht'
    (((hyt a t).symm.trans hs).trans (hyt a' t')), fun l σ => ?_, fun l σ => ?_⟩
  · rw [h.mem_closedBall_iff]
    exact exists_congr fun a => exists_congr fun t => and_congr_right fun _ =>
      ⟨fun hs => hs.trans (hyt a t).symm, fun hs => hs.trans (hyt a t)⟩
  · rw [h.mem_ball_iff]
    exact exists_congr fun a => exists_congr fun t => and_congr_right fun _ =>
      ⟨fun hs => hs.trans (hyt a t).symm, fun hs => hs.trans (hyt a t)⟩

/-- The two arcs in the form of the moves. -/
theorem TwoArcs.meetsInTwoArcs (h : D.TwoArcs c r x α β) :
    D.MeetsInTwoArcs c r (x false).1 (x true).1 ((x false).2 - α false) ((x false).2 + β false)
      ((x true).2 - α true) ((x true).2 + β true) := by
  have hwidth : ∀ a, (x a).2 + β a < (x a).2 - α a + 2 * Real.pi := by
    intro a
    by_contra hw
    have hpi := Real.two_pi_pos
    have := (h.eq_of_sameParam a a (-α a) (-α a + 2 * Real.pi)
      ⟨le_rfl, by linarith [h.left_pos a, h.right_pos a]⟩ ⟨by linarith, by linarith⟩
      ⟨rfl, -1, by push_cast; ring⟩).2
    linarith
  have hOn : ∀ a l σ, OnArc (x a).1 ((x a).2 - α a) ((x a).2 + β a) l σ ↔
      ∃ t ∈ Icc (-α a) (β a), SameParam l (x a).1 σ ((x a).2 + t) := by
    intro a l σ
    constructor
    · rintro ⟨hl, q, h1, h2⟩
      exact ⟨σ + q * (2 * Real.pi) - (x a).2, ⟨by linarith, by linarith⟩, hl, -q,
        by push_cast; ring⟩
    · rintro ⟨t, ⟨h1, h2⟩, hl, q, hq⟩
      exact ⟨hl, -q, by push_cast; linarith, by push_cast; linarith⟩
  have hIn : ∀ a l σ, InArc (x a).1 ((x a).2 - α a) ((x a).2 + β a) l σ ↔
      ∃ t ∈ Ioo (-α a) (β a), SameParam l (x a).1 σ ((x a).2 + t) := by
    intro a l σ
    constructor
    · rintro ⟨hl, q, h1, h2⟩
      exact ⟨σ + q * (2 * Real.pi) - (x a).2, ⟨by linarith, by linarith⟩, hl, -q,
        by push_cast; ring⟩
    · rintro ⟨t, ⟨h1, h2⟩, hl, q, hq⟩
      exact ⟨hl, -q, by push_cast; linarith, by push_cast; linarith⟩
  refine ⟨by linarith [h.left_pos false, h.right_pos false], hwidth false,
    by linarith [h.left_pos true, h.right_pos true], hwidth true, fun l σ h1 h2 => ?_,
    fun l σ => ?_, fun l σ => ?_⟩
  · obtain ⟨t, ht, hs⟩ := (hOn false l σ).1 h1
    obtain ⟨t', ht', hs'⟩ := (hOn true l σ).1 h2
    exact Bool.false_ne_true (h.eq_of_sameParam false true t t' ht ht' (hs.symm.trans hs')).1
  · simp only [h.mem_closedBall_iff, hOn, Bool.exists_bool]
  · simp only [h.mem_ball_iff, hIn, Bool.exists_bool]

/-- Along a curve leaving a point with non-zero velocity the distance from the point first falls
and then rises. -/
theorem exists_strictMonoOn_dist {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ)
    (h0 : deriv γ 0 ≠ 0) :
    ∃ η > 0, StrictAntiOn (fun t => dist (γ t) (γ 0)) (Icc (-η) 0) ∧
      StrictMonoOn (fun t => dist (γ t) (γ 0)) (Icc 0 η) := by
  have hd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t => (hγ.differentiable (by simp) t).hasDerivAt
  have hslope : Tendsto (slope γ 0) (𝓝[≠] 0) (𝓝 (deriv γ 0)) :=
    hasDerivAt_iff_tendsto_slope.1 (hd 0)
  have hder : Tendsto (deriv γ) (𝓝[≠] 0) (𝓝 (deriv γ 0)) :=
    ((hγ.continuous_deriv (by simp)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : (0 : ℝ) < ⟪deriv γ 0, deriv γ 0⟫ := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hslope.inner hder).eventually (lt_mem_nhds hpos)))
  set f : ℝ → ℝ := fun t => ‖γ t - γ 0‖ ^ 2
  have hf : ∀ t, HasDerivAt f (2 * ⟪γ t - γ 0, deriv γ t⟫) t := fun t =>
    ((hd t).sub_const (γ 0)).norm_sq
  have hkey : ∀ t, |t| < η → t ≠ 0 → 0 < t⁻¹ * ⟪γ t - γ 0, deriv γ t⟫ := fun t ht ht0 => by
    have := hball (by simpa using ht) ht0
    simpa [slope_def_module, real_inner_smul_left] using this
  have hmono : ∀ {s : Set ℝ}, StrictMonoOn f s →
      StrictMonoOn (fun t => dist (γ t) (γ 0)) s := fun hs a ha b hb hab => by
    have := hs ha hb hab
    simpa [dist_eq_norm] using lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  have hanti : ∀ {s : Set ℝ}, StrictAntiOn f s →
      StrictAntiOn (fun t => dist (γ t) (γ 0)) s := fun hs a ha b hb hab => by
    have := hs ha hb hab
    simpa [dist_eq_norm] using lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  refine ⟨η, hη, hanti (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).continuousOn
    (fun t _ => (hf t).hasDerivWithinAt) fun t ht => ?_),
    hmono (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).continuousOn
      (fun t _ => (hf t).hasDerivWithinAt) fun t ht => ?_)⟩
  · rw [interior_Icc] at ht
    have := hkey t (abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩) ht.2.ne
    nlinarith [inv_lt_zero.2 ht.2]
  · rw [interior_Icc] at ht
    have := hkey t (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩) ht.1.ne'
    nlinarith [inv_pos.2 ht.1]

/-- A small disc about a crossing meets the diagram in two arcs through the two branches. -/
theorem exists_twoArcs (hp : p ∈ D.crossings) :
    ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, ∃ x α β, D.TwoArcs p r x α β ∧ ∀ a, D (x a).1 (x a).2 = p := by
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := hp
  set x : Bool → Fin k × ℝ := fun a => cond a (j, t) (i, s)
  have hx : ∀ a, D (x a).1 (x a).2 = p := fun a => by cases a <;> assumption
  have hb : ∀ a, D.branch (x a) 0 = p := fun a => (D.branch_zero _).trans (hx a)
  obtain ⟨ε₀, hε₀, hchart, -, -⟩ :=
    D.exists_chart_sep (x₀ := (i, s)) (x₁ := (j, t)) (hs.trans ht.symm) hne
  have hmono : ∀ a, ∃ η > 0, StrictAntiOn (fun u => dist (D.branch (x a) u) p) (Icc (-η) 0) ∧
      StrictMonoOn (fun u => dist (D.branch (x a) u) p) (Icc 0 η) := fun a => by
    simpa [hb a] using exists_strictMonoOn_dist (D.contDiff_branch (x a))
      (by rw [D.deriv_branch]; exact D.deriv_ne_zero _ _)
  choose η' hη' hanti' hmono' using hmono
  set η := min (min (η' false) (η' true)) (min ε₀ (Real.pi / 2))
  have hη : 0 < η := lt_min (lt_min (hη' _) (hη' _)) (lt_min hε₀ (by positivity))
  have hηa : ∀ a, η ≤ η' a := fun a => by
    cases a
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηpi : η ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set g : Bool → ℝ → ℝ := fun a u => dist (D.branch (x a) u) p
  have hanti : ∀ a, StrictAntiOn (g a) (Icc (-η) 0) := fun a =>
    (hanti' a).mono (Icc_subset_Icc (by linarith [hηa a]) le_rfl)
  have hmono : ∀ a, StrictMonoOn (g a) (Icc 0 η) := fun a =>
    (hmono' a).mono (Icc_subset_Icc le_rfl (hηa a))
  have hg0 : ∀ a, g a 0 = 0 := fun a => by simp [g, hb a]
  have hgneg : ∀ a, 0 < g a (-η) := fun a => hg0 a ▸
    hanti a ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hgpos : ∀ a, 0 < g a η := fun a => hg0 a ▸
    hmono a ⟨le_rfl, hη.le⟩ ⟨hη.le, le_rfl⟩ hη
  obtain ⟨r₁, hr₁, hnear⟩ := D.exists_dist_lt_imp_sameParam (hs.trans ht.symm) hne hη
  set δ := min r₁ (min (min (g false (-η)) (g false η)) (min (g true (-η)) (g true η)))
  have hδ : 0 < δ :=
    lt_min hr₁ (lt_min (lt_min (hgneg _) (hgpos _)) (lt_min (hgneg _) (hgpos _)))
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hgc : ∀ a, Continuous (g a) := fun a =>
    (D.contDiff_branch (x a)).continuous.dist continuous_const
  have hrg : ∀ a, r < g a (-η) ∧ r < g a η := fun a => by
    have h1 := hr.2
    simp only [δ, lt_min_iff] at h1
    cases a
    exacts [h1.2.1, h1.2.2]
  have hβ : ∀ a, ∃ b ∈ Ioo 0 η, g a b = r := fun a =>
    intermediate_value_Ioo hη.le (hgc a).continuousOn ⟨(hg0 a).symm ▸ hr.1, (hrg a).2⟩
  have hα : ∀ a, ∃ b ∈ Ioo (-η) 0, g a b = r := fun a =>
    intermediate_value_Ioo' (by linarith) (hgc a).continuousOn ⟨(hg0 a).symm ▸ hr.1, (hrg a).1⟩
  choose bb hbb hgb using hβ
  choose aa haa hga using hα
  refine ⟨x, fun a => -aa a, bb, ?_, hx⟩
  have hle : ∀ a u, |u| ≤ η → (g a u ≤ r ↔ u ∈ Icc (aa a) (bb a)) ∧
      (g a u < r ↔ u ∈ Ioo (aa a) (bb a)) := by
    intro a u hu
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    rcases le_total u 0 with h | h
    · have ha' : aa a ∈ Icc (-η) 0 := Ioo_subset_Icc_self (haa a)
      constructor
      · rw [← hga a, (hanti a).le_iff_ge ⟨hu1, h⟩ ha', mem_Icc]
        exact ⟨fun h' => ⟨h', h.trans (hbb a).1.le⟩, And.left⟩
      · rw [← hga a, (hanti a).lt_iff_gt ⟨hu1, h⟩ ha', mem_Ioo]
        exact ⟨fun h' => ⟨h', h.trans_lt (hbb a).1⟩, And.left⟩
    · have hb' : bb a ∈ Icc 0 η := Ioo_subset_Icc_self (hbb a)
      constructor
      · rw [← hgb a, (hmono a).le_iff_le ⟨h, hu2⟩ hb', mem_Icc]
        exact ⟨fun h' => ⟨(haa a).2.le.trans h, h'⟩, And.right⟩
      · rw [← hgb a, (hmono a).lt_iff_lt ⟨h, hu2⟩ hb', mem_Ioo]
        exact ⟨fun h' => ⟨(haa a).2.trans_le h, h'⟩, And.right⟩
  have hsub : ∀ a u, u ∈ Icc (- -aa a) (bb a) → |u| ≤ η := fun a u hu => by
    rw [neg_neg] at hu
    exact abs_le.2 ⟨by linarith [hu.1, (haa a).1], by linarith [hu.2, (hbb a).2]⟩
  have hdist : ∀ l σ a u, SameParam l (x a).1 σ ((x a).2 + u) → dist (D l σ) p = g a u :=
    fun l σ a u h => by rw [D.apply_eq_of_sameParam h]; rfl
  have hfind : ∀ l σ, dist (D l σ) p < r₁ →
      ∃ a u, |u| < η ∧ SameParam l (x a).1 σ ((x a).2 + u) := fun l σ h => by
    rcases hnear l σ (by rwa [hs]) with ⟨u, hu, h'⟩ | ⟨u, hu, h'⟩
    exacts [⟨false, u, hu, h'⟩, ⟨true, u, hu, h'⟩]
  have hrr : r < r₁ := hr.2.trans_le (min_le_left _ _)
  refine ⟨fun a => neg_pos.2 (haa a).2, fun a => (hbb a).1, ?_, fun l σ => ?_, fun l σ => ?_⟩
  · intro a a' u u' hu hu' h
    have hu0 := hsub a u hu
    have hu0' := hsub a' u' hu'
    by_cases haa' : a = a'
    · subst haa'
      refine ⟨rfl, ?_⟩
      obtain ⟨-, q, hq⟩ := h
      obtain ⟨h1, h2⟩ := abs_le.1 hu0
      obtain ⟨h3, h4⟩ := abs_le.1 hu0'
      have hpi := Real.pi_pos
      have e1 : (q : ℝ) < 1 := by nlinarith
      have e2 : (-1 : ℝ) < q := by nlinarith
      norm_cast at e1 e2
      obtain rfl : q = 0 := by omega
      simpa [sub_eq_zero] using hq
    · exfalso
      have he : D.branch (x a) u = D.branch (x a') u' := D.apply_eq_of_sameParam h
      have key : u = 0 ∧ u' = 0 := by
        have hz : |(0 : ℝ)| ≤ ε₀ := by simpa using hε₀.le
        have hst : D.branch (i, s) 0 = D.branch (j, t) 0 := (hb false).trans (hb true).symm
        cases a <;> cases a' <;> first | exact absurd rfl haa' | skip
        · obtain ⟨e1, e2⟩ := hchart u 0 0 u' (hu0.trans hηε) hz hz (hu0'.trans hηε)
            (by change D.branch (i, s) u = D.branch (j, t) u' at he; rw [he, hst, add_comm])
          exact ⟨e1, e2.symm⟩
        · obtain ⟨e1, e2⟩ := hchart u' 0 0 u (hu0'.trans hηε) hz hz (hu0.trans hηε)
            (by change D.branch (j, t) u = D.branch (i, s) u' at he; rw [← he, hst, add_comm])
          exact ⟨e2.symm, e1⟩
      rw [key.1, key.2, add_zero, add_zero] at h
      cases a <;> cases a' <;> first | exact absurd rfl haa' | skip
      exacts [hne h, hne h.symm]
  · rw [mem_closedBall]
    constructor
    · intro h
      obtain ⟨a, u, hu, h'⟩ := hfind l σ (h.trans_lt hrr)
      rw [hdist l σ a u h', (hle a u hu.le).1] at h
      exact ⟨a, u, by rwa [neg_neg], h'⟩
    · rintro ⟨a, u, hu, h'⟩
      rw [hdist l σ a u h', (hle a u (hsub a u hu)).1]
      rwa [neg_neg] at hu
  · rw [mem_ball]
    constructor
    · intro h
      obtain ⟨a, u, hu, h'⟩ := hfind l σ (h.trans hrr)
      rw [hdist l σ a u h', (hle a u hu.le).2] at h
      exact ⟨a, u, by rwa [neg_neg], h'⟩
    · rintro ⟨a, u, hu, h'⟩
      rw [hdist l σ a u h', (hle a u (hsub a u (Ioo_subset_Icc_self hu))).2]
      rwa [neg_neg] at hu

namespace SmoothingFrame

variable {Q : Type} (F : D.SmoothingFrame Q) {m : ℕ} (e : Fin m ≃ F.Index)

/-- The corners, and the points of `D` next to the cuts, lie in the disc. -/
def CornersInside (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∀ a t, |t| < F.ε → F.win a t ∈ ball p r ∧ D (F.cut a).1 ((F.cut a).2 + t) ∈ ball p r

variable {F}

/-- A point of the smoothed diagram off the disc comes from the old one. -/
theorem CornersInside.exists_org (hF : F.CornersInside p r) {j : F.Index} {θ : ℝ}
    (h : F.newCurve j θ ∉ ball p r) : ∃ y, F.Org y j θ := by
  rcases F.exists_org_or_corner j θ with hy | ⟨a, t, q, rfl, ht, rfl⟩
  · exact hy
  · rw [F.newCurve_corner a ht q] at h
    exact absurd (hF a t ht).1 h

/-- A point of the old diagram off the disc is outside the corners. -/
theorem CornersInside.offZone (hF : F.CornersInside p r) {y : Fin k × ℝ}
    (h : D y.1 y.2 ∉ ball p r) : F.OffZone y := fun a t ht hs =>
  h (by rw [D.apply_eq_of_sameParam hs]; exact (hF a t ht).2)

/-- An interval of parameters outside the corners goes to one new curve by a translation and a
positive factor. -/
theorem exists_lift_interval (F : D.SmoothingFrame Q) (y : Fin k × ℝ) {α β : ℝ} (hαβ : -α ≤ β)
    (hoff : ∀ t ∈ Icc (-α) β, F.OffZone (y.1, y.2 + t)) :
    ∃ (j : F.Index) (c d : ℝ), 0 < c ∧
      ∀ t ∈ Icc (-α) β, F.Org (y.1, y.2 + t) j (c * t + d) := by
  by_cases hk : y.1 = (F.cut false).1 ∨ y.1 = (F.cut true).1
  · obtain ⟨a, τ, hτ1, hτ2, hτ⟩ :=
      F.exists_arc_of_offZone (hoff (-α) (left_mem_Icc.2 hαβ)) hk
    have hshift : ∀ t, SameParam y.1 (F.cut (!a)).1 (y.2 + t)
        ((F.cut (!a)).2 + (τ + (t + α))) := fun t => by
      have := sameParam_add_right hτ (t + α)
      simpa [add_assoc] using this
    refine ⟨.inr (F.comp a), F.speed a, F.dev a (τ + α), F.speed_pos a, fun t ht => ?_⟩
    have hle : τ + (t + α) ≤ F.len a - F.ε := by
      by_contra hgt
      set u := min (τ + (t + α)) (F.len a)
      have hu1 : F.len a - F.ε < u := lt_min (not_le.1 hgt) (by linarith [F.eps_pos])
      have hu2 : u ≤ F.len a := min_le_right _ _
      have hu3 : u ≤ τ + (t + α) := min_le_left _ _
      have hmem : u - τ - α ∈ Icc (-α) β :=
        ⟨by linarith, by linarith [ht.2]⟩
      refine hoff _ hmem (F.nx a) (u - F.len a) (by rw [abs_lt]; constructor <;>
        linarith [F.eps_pos]) ?_
      have h1 := hshift (u - τ - α)
      rw [show τ + (u - τ - α + α) = u by ring] at h1
      exact h1.trans (F.sameParam_arc a u)
    exact ⟨a, τ + (t + α), 0, rfl, by linarith [ht.1], hle, by simp [dev]; ring, hshift t⟩
  · push Not at hk
    exact ⟨.inl ⟨y.1, hk⟩, 1, y.2, one_pos, fun t _ => ⟨rfl, 0, by simp; ring⟩⟩

/-- A disc away from the smoothed crossing meets the smoothed diagram in two arcs, as it meets
the old one. -/
theorem CornersInside.exists_twoArcs (hF : F.CornersInside p r) (h : D.TwoArcs c ρ x α β)
    (hd : Disjoint (closedBall p r) (closedBall c ρ)) :
    ∃ x' α' β', (F.diagram e).TwoArcs c ρ x' α' β' ∧
      ∀ a, F.diagram e (x' a).1 (x' a).2 = D (x a).1 (x a).2 := by
  have hout : ∀ {z}, z ∈ closedBall c ρ → z ∉ ball p r := fun hz hz' =>
    Set.disjoint_left.1 hd (ball_subset_closedBall hz') hz
  have hlift : ∀ a, ∃ (j : F.Index) (c' d : ℝ), 0 < c' ∧
      ∀ t ∈ Icc (-α a) (β a), F.Org ((x a).1, (x a).2 + t) j (c' * t + d) := fun a =>
    F.exists_lift_interval (x a) (by linarith [h.left_pos a, h.right_pos a]) fun t ht =>
      hF.offZone (hout ((h.mem_closedBall_iff _ _).2 ⟨a, t, ht, SameParam.refl _ _⟩))
  choose j c' d hc' horg using hlift
  refine ⟨fun a => (e.symm (j a), d a), fun a => c' a * α a, fun a => c' a * β a, ?_, fun a => ?_⟩
  swap
  · have := (horg a 0 ⟨by linarith [h.left_pos a], (h.right_pos a).le⟩).apply_eq
    simpa [diagram_apply] using this
  have hI : ∀ a (t : ℝ), t ∈ Icc (-(c' a * α a)) (c' a * β a) ↔
      t / c' a ∈ Icc (-α a) (β a) := fun a t => by
    rw [mem_Icc, mem_Icc, le_div_iff₀ (hc' a), div_le_iff₀ (hc' a), neg_mul, mul_comm (α a),
      mul_comm (β a)]
  have hO : ∀ a (t : ℝ), t ∈ Ioo (-(c' a * α a)) (c' a * β a) ↔
      t / c' a ∈ Ioo (-α a) (β a) := fun a t => by
    rw [mem_Ioo, mem_Ioo, lt_div_iff₀ (hc' a), div_lt_iff₀ (hc' a), neg_mul, mul_comm (α a),
      mul_comm (β a)]
  have hθ : ∀ a t, t / c' a ∈ Icc (-α a) (β a) →
      F.Org ((x a).1, (x a).2 + t / c' a) (j a) (d a + t) := fun a t ht => by
    have := horg a _ ht
    rwa [mul_div_cancel₀ _ (hc' a).ne', add_comm t] at this
  -- a point of the new curves over the disc
  have hpt : ∀ l θ a u, u ∈ Icc (-α a) (β a) → ∀ y, F.Org y (e l) θ →
      SameParam y.1 (x a).1 y.2 ((x a).2 + u) →
        SameParam l (e.symm (j a)) θ (d a + c' a * u) := fun l θ a u hu y hy hs => by
    obtain ⟨hj, q, hq⟩ := (hy.congr_left hs).unique (horg a u hu)
    exact ⟨e.eq_symm_apply.2 hj, q, by linarith⟩
  have hback : ∀ l θ a t, SameParam l (e.symm (j a)) θ (d a + t) → t / c' a ∈ Icc (-α a) (β a) →
      F.diagram e l θ = D (x a).1 ((x a).2 + t / c' a) := fun l θ a t hs ht => by
    rw [(F.diagram e).apply_eq_of_sameParam hs, diagram_apply, e.apply_symm_apply,
      (hθ a t ht).apply_eq]
  refine ⟨fun a => mul_pos (hc' a) (h.left_pos a), fun a => mul_pos (hc' a) (h.right_pos a),
    ?_, fun l θ => ?_, fun l θ => ?_⟩
  · intro a a' t t' ht ht' hs
    obtain ⟨hj, q, hq⟩ := hs
    have hj' : j a = j a' := e.symm.injective hj
    have h1 := hθ a t ((hI a t).1 ht)
    rw [hj'] at h1
    have h2 := (hθ a' t' ((hI a' t').1 ht')).congr_right (θ' := d a + t) q (by
      simp only at hq; linarith)
    obtain ⟨rfl, he⟩ := h.eq_of_sameParam a a' _ _ ((hI a t).1 ht) ((hI a' t').1 ht')
      (h1.sameParam h2)
    exact ⟨rfl, (div_left_inj' (hc' a).ne').1 he⟩
  · constructor
    · intro hz
      obtain ⟨y, hy⟩ := hF.exists_org (hout hz)
      rw [diagram_apply, hy.apply_eq] at hz
      obtain ⟨a, u, hu, hs⟩ := (h.mem_closedBall_iff _ _).1 hz
      refine ⟨a, c' a * u, (hI a _).2 ?_, hpt l θ a u hu y hy hs⟩
      rwa [mul_div_cancel_left₀ _ (hc' a).ne']
    · rintro ⟨a, t, ht, hs⟩
      rw [hback l θ a t hs ((hI a t).1 ht), h.mem_closedBall_iff]
      exact ⟨a, _, (hI a t).1 ht, SameParam.refl _ _⟩
  · constructor
    · intro hz
      obtain ⟨y, hy⟩ := hF.exists_org (hout (ball_subset_closedBall hz))
      rw [diagram_apply, hy.apply_eq] at hz
      obtain ⟨a, u, hu, hs⟩ := (h.mem_ball_iff _ _).1 hz
      refine ⟨a, c' a * u, (hO a _).2 ?_, hpt l θ a u (Ioo_subset_Icc_self hu) y hy hs⟩
      rwa [mul_div_cancel_left₀ _ (hc' a).ne']
    · rintro ⟨a, t, ht, hs⟩
      rw [hback l θ a t hs (Ioo_subset_Icc_self ((hO a t).1 ht)), h.mem_ball_iff]
      exact ⟨a, _, (hO a t).1 ht, SameParam.refl _ _⟩

/-- The disc about the smoothed crossing meets the smoothed diagram in the windows of the two
junctions. -/
theorem CornersInside.twoArcs_self (hF : F.CornersInside p r) (h : D.TwoArcs p r F.cut α β)
    (hεα : ∀ a, F.ε < α a) (hεβ : ∀ a, F.ε < β a) :
    (F.diagram e).TwoArcs p r (fun a => (e.symm (.inr (F.comp a)), F.dev a 0))
      (fun a => F.speed a * α a) (fun a => F.speed a * β (!a)) := by
  have hε := F.eps_pos
  -- the arcs in the disc stay away from the next cut
  have hβlen : ∀ a, β (!a) ≤ F.len a - F.ε := by
    intro a
    by_contra hgt
    set u := min (β (!a)) (F.len a)
    have hu1 : F.len a - F.ε < u := lt_min (not_le.1 hgt) (by linarith)
    have hu2 : u ≤ F.len a := min_le_right _ _
    have h2 := F.two_eps_lt_len a
    obtain ⟨-, he⟩ := h.eq_of_sameParam (!a) (F.nx a) u (u - F.len a)
      ⟨by linarith [h.left_pos (!a)], min_le_left _ _⟩
      ⟨by linarith [hεα (F.nx a)], by linarith [hεβ (F.nx a)]⟩ (F.sameParam_arc a u)
    linarith
  have hαlen : ∀ a, α a ≤ F.len (F.nx a) - F.ε := by
    intro a
    by_contra hgt
    set u := min (α a) (F.len (F.nx a))
    have hu1 : F.len (F.nx a) - F.ε < u := lt_min (not_le.1 hgt) (by linarith)
    have hu2 : u ≤ F.len (F.nx a) := min_le_right _ _
    have h2 := F.two_eps_lt_len (F.nx a)
    have hs := F.sameParam_arc (F.nx a) (F.len (F.nx a) - u)
    rw [F.nx_nx, sub_sub_cancel_left] at hs
    obtain ⟨-, he⟩ := h.eq_of_sameParam (!F.nx a) a (F.len (F.nx a) - u) (-u)
      ⟨by linarith [h.left_pos (!F.nx a)], by linarith [hεβ (!F.nx a)]⟩
      ⟨by linarith [min_le_left (α a) (F.len (F.nx a))], by linarith [h.right_pos a]⟩ hs
    linarith
  -- the origins of the windows
  have hge : ∀ a t, F.ε ≤ t → t ≤ β (!a) → ∀ q : ℤ,
      F.Org ((F.cut (!a)).1, (F.cut (!a)).2 + t) (.inr (F.comp a))
        (F.dev a t + q * (2 * Real.pi)) := fun a t h1 h2 q =>
    F.org_of_ge a h1 (h2.trans (hβlen a)) q
  have hle : ∀ a t, t ≤ -F.ε → -α a ≤ t → ∀ q : ℤ,
      F.Org ((F.cut a).1, (F.cut a).2 + t) (.inr (F.comp a))
        (F.dev a t + q * (2 * Real.pi)) := fun a t h1 h2 q =>
    F.org_of_le a (by linarith [hαlen a]) h1 q
  have hwin : ∀ a t, -α a ≤ t → t ≤ β (!a) → ∀ q : ℤ,
      F.newCurve (.inr (F.comp a)) (F.dev a t + q * (2 * Real.pi)) = F.win a t :=
    fun a t h1 h2 q => F.curve_dev a (by linarith [hαlen a]) (h2.trans (hβlen a)) q
  have hdev : ∀ a t, F.dev a 0 + t = F.dev a (t / F.speed a) := fun a t => by
    rw [dev, dev, mul_div_cancel₀ _ (F.speed_pos a).ne', mul_zero, add_zero]
  have hI : ∀ a (t : ℝ), t ∈ Icc (-(F.speed a * α a)) (F.speed a * β (!a)) ↔
      t / F.speed a ∈ Icc (-α a) (β (!a)) := fun a t => by
    rw [mem_Icc, mem_Icc, le_div_iff₀ (F.speed_pos a), div_le_iff₀ (F.speed_pos a), neg_mul,
      mul_comm (α a), mul_comm (β (!a))]
  have hO : ∀ a (t : ℝ), t ∈ Ioo (-(F.speed a * α a)) (F.speed a * β (!a)) ↔
      t / F.speed a ∈ Ioo (-α a) (β (!a)) := fun a t => by
    rw [mem_Ioo, mem_Ioo, lt_div_iff₀ (F.speed_pos a), div_lt_iff₀ (F.speed_pos a), neg_mul,
      mul_comm (α a), mul_comm (β (!a))]
  have hback : ∀ l θ a t, SameParam l (e.symm (.inr (F.comp a))) θ (F.dev a 0 + t) →
      t / F.speed a ∈ Icc (-α a) (β (!a)) →
        F.diagram e l θ = F.win a (t / F.speed a) := fun l θ a t hs ht => by
    rw [(F.diagram e).apply_eq_of_sameParam hs, diagram_apply, e.apply_symm_apply, hdev]
    have := hwin a _ ht.1 ht.2 0
    simpa using this
  have hfwd : ∀ l θ a u, e l = .inr (F.comp a) →
      (∃ q : ℤ, θ = F.dev a u + q * (2 * Real.pi)) →
        SameParam l (e.symm (.inr (F.comp a))) θ (F.dev a 0 + F.speed a * u) := by
    rintro l θ a u hl ⟨q, rfl⟩
    exact ⟨e.eq_symm_apply.2 hl, q, by simp [dev]⟩
  -- a new point with origin in an arc of the disc lies in a window
  have horg : ∀ l θ y a u, F.Org y (e l) θ → u ∈ Icc (-α a) (β a) →
      SameParam y.1 (F.cut a).1 y.2 ((F.cut a).2 + u) →
        (F.ε ≤ u ∧ SameParam l (e.symm (.inr (F.comp (!a)))) θ (F.dev (!a) 0 + F.speed (!a) * u)) ∨
        (u ≤ -F.ε ∧ SameParam l (e.symm (.inr (F.comp a))) θ (F.dev a 0 + F.speed a * u)) := by
    intro l θ y a u hy hu hs
    have habs : ¬ |u| < F.ε := fun hlt => hy.offZone a u hlt hs
    rcases le_or_gt F.ε u with h1 | h1
    · have h' := hge (!a) u h1 (by rw [Bool.not_not]; exact hu.2) 0
      rw [Bool.not_not] at h'
      obtain ⟨hj, q, hq⟩ := (hy.congr_left hs).unique h'
      exact .inl ⟨h1, hfwd l θ (!a) u hj ⟨q, by simp at hq; linarith⟩⟩
    · have h2 : u ≤ -F.ε := le_of_not_gt fun h2 => habs (abs_lt.2 ⟨h2, h1⟩)
      obtain ⟨hj, q, hq⟩ := (hy.congr_left hs).unique (hle a u h2 hu.1 0)
      exact .inr ⟨h2, hfwd l θ a u hj ⟨q, by simp at hq; linarith⟩⟩
  have hmem : ∀ a u, u ∈ Icc (-α a) (β (!a)) → F.win a u ∈ closedBall p r ∧
      (u ∈ Ioo (-α a) (β (!a)) → F.win a u ∈ ball p r) := by
    intro a u hu
    rcases le_or_gt F.ε u with h1 | h1
    · rw [F.win_of_ge a h1]
      exact ⟨(h.mem_closedBall_iff _ _).2 ⟨!a, u, ⟨by linarith [h.left_pos (!a)], hu.2⟩,
        SameParam.refl _ _⟩, fun hu' => (h.mem_ball_iff _ _).2
          ⟨!a, u, ⟨by linarith [h.left_pos (!a)], hu'.2⟩, SameParam.refl _ _⟩⟩
    rcases le_or_gt u (-F.ε) with h2 | h2
    · rw [F.win_of_le a h2]
      exact ⟨(h.mem_closedBall_iff _ _).2 ⟨a, u, ⟨hu.1, by linarith [h.right_pos a]⟩,
        SameParam.refl _ _⟩, fun hu' => (h.mem_ball_iff _ _).2
          ⟨a, u, ⟨hu'.1, by linarith [h.right_pos a]⟩, SameParam.refl _ _⟩⟩
    exact ⟨ball_subset_closedBall (hF a u (abs_lt.2 ⟨h2, h1⟩)).1,
      fun _ => (hF a u (abs_lt.2 ⟨h2, h1⟩)).1⟩
  refine ⟨fun a => mul_pos (F.speed_pos a) (h.left_pos a),
    fun a => mul_pos (F.speed_pos a) (h.right_pos _), ?_, fun l θ => ?_, fun l θ => ?_⟩
  · -- the windows do not overlap
    intro a a' t t' ht ht' hs
    obtain ⟨hj, q, hq⟩ := hs
    have hcomp : F.comp a = F.comp a' := Sum.inr_injective (e.symm.injective hj)
    simp only [hdev] at hq
    have hu : t / F.speed a ∈ Icc (-α a) (β (!a)) := (hI a t).1 ht
    have hu' : t' / F.speed a' ∈ Icc (-α a') (β (!a')) := (hI a' t').1 ht'
    set u := t / F.speed a
    set u' := t' / F.speed a'
    have hθ : F.dev a u + ((0 : ℤ) : ℝ) * (2 * Real.pi) =
        F.dev a' u' + (q : ℝ) * (2 * Real.pi) := by push_cast; linarith
    suffices hres : a = a' ∧ u = u' by
      obtain ⟨rfl, h2⟩ := hres
      exact ⟨rfl, (div_left_inj' (F.speed_pos a).ne').1 h2⟩
    have hval : F.win a u = F.win a' u' := by
      rw [← hwin a u hu.1 hu.2 0, ← hwin a' u' hu'.1 hu'.2 q, hθ, hcomp]
    have corner : ∀ b b' v v', |v| < F.ε → v' ∈ Icc (-α b') (β (!b')) →
        F.win b v = F.win b' v' → b = b' ∧ v = v' := by
      intro b b' v v' hv hv' hvv
      rcases le_or_gt F.ε v' with h1 | h1
      · rw [F.win_of_ge b' h1] at hvv
        exact absurd hvv (F.win_ne b hv _ _)
      rcases le_or_gt v' (-F.ε) with h2 | h2
      · rw [F.win_of_le b' h2] at hvv
        exact absurd hvv (F.win_ne b hv _ _)
      by_cases hb : b = b'
      · subst hb
        exact ⟨rfl, F.win_injective b hv.le (abs_le.2 ⟨h2.le, h1.le⟩) hvv⟩
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
        exact absurd hvv (F.win_ne_win b hv.le (abs_le.2 ⟨h2.le, h1.le⟩))
    by_cases hua : |u| < F.ε
    · exact corner a a' u u' hua hu' hval
    by_cases hua' : |u'| < F.ε
    · obtain ⟨e1, e2⟩ := corner a' a u' u hua' hu hval.symm
      exact ⟨e1.symm, e2.symm⟩
    rw [abs_lt, not_and_or, not_lt, not_lt] at hua hua'
    rcases hua with h1 | h1 <;> rcases hua' with h2 | h2
    · have o1 := hle a u h1 hu.1 0
      have o2 := hle a' u' h2 hu'.1 q
      rw [← hθ, ← hcomp] at o2
      exact h.eq_of_sameParam a a' u u' ⟨hu.1, by linarith [h.right_pos a]⟩
        ⟨hu'.1, by linarith [h.right_pos a']⟩ (o1.sameParam o2)
    · have o1 := hle a u h1 hu.1 0
      have o2 := hge a' u' h2 hu'.2 q
      rw [← hθ, ← hcomp] at o2
      have := (h.eq_of_sameParam a (!a') u u' ⟨hu.1, by linarith [h.right_pos a]⟩
        ⟨by linarith [h.left_pos (!a')], hu'.2⟩ (o1.sameParam o2)).2
      linarith
    · have o1 := hge a u h1 hu.2 0
      have o2 := hle a' u' h2 hu'.1 q
      rw [← hθ, ← hcomp] at o2
      have := (h.eq_of_sameParam (!a) a' u u' ⟨by linarith [h.left_pos (!a)], hu.2⟩
        ⟨hu'.1, by linarith [h.right_pos a']⟩ (o1.sameParam o2)).2
      linarith
    · have o1 := hge a u h1 hu.2 0
      have o2 := hge a' u' h2 hu'.2 q
      rw [← hθ, ← hcomp] at o2
      obtain ⟨e1, e2⟩ := h.eq_of_sameParam (!a) (!a') u u' ⟨by linarith [h.left_pos (!a)], hu.2⟩
        ⟨by linarith [h.left_pos (!a')], hu'.2⟩ (o1.sameParam o2)
      exact ⟨by simpa using e1, e2⟩
  · constructor
    · intro hz
      rw [diagram_apply] at hz
      rcases F.exists_org_or_corner (e l) θ with ⟨y, hy⟩ | ⟨a, u, q, hl, hu, hθ⟩
      · rw [hy.apply_eq] at hz
        obtain ⟨a, u, hu, hs⟩ := (h.mem_closedBall_iff _ _).1 hz
        rcases horg l θ y a u hy hu hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨!a, _, (hI _ _).2 ?_, h2⟩
          rw [mul_div_cancel_left₀ _ (F.speed_pos _).ne', Bool.not_not]
          exact ⟨by linarith [h.left_pos (!a)], hu.2⟩
        · refine ⟨a, _, (hI _ _).2 ?_, h2⟩
          rw [mul_div_cancel_left₀ _ (F.speed_pos _).ne']
          exact ⟨hu.1, by linarith [h.right_pos (!a)]⟩
      · obtain ⟨h1, h2⟩ := abs_lt.1 hu
        refine ⟨a, _, (hI _ _).2 ?_, hfwd l θ a u hl ⟨q, hθ⟩⟩
        rw [mul_div_cancel_left₀ _ (F.speed_pos _).ne']
        exact ⟨by linarith [hεα a], by linarith [hεβ (!a)]⟩
    · rintro ⟨a, t, ht, hs⟩
      rw [hback l θ a t hs ((hI a t).1 ht)]
      exact (hmem a _ ((hI a t).1 ht)).1
  · constructor
    · intro hz
      rw [diagram_apply] at hz
      rcases F.exists_org_or_corner (e l) θ with ⟨y, hy⟩ | ⟨a, u, q, hl, hu, hθ⟩
      · rw [hy.apply_eq] at hz
        obtain ⟨a, u, hu, hs⟩ := (h.mem_ball_iff _ _).1 hz
        rcases horg l θ y a u hy (Ioo_subset_Icc_self hu) hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨!a, _, (hO _ _).2 ?_, h2⟩
          rw [mul_div_cancel_left₀ _ (F.speed_pos _).ne', Bool.not_not]
          exact ⟨by linarith [h.left_pos (!a)], hu.2⟩
        · refine ⟨a, _, (hO _ _).2 ?_, h2⟩
          rw [mul_div_cancel_left₀ _ (F.speed_pos _).ne']
          exact ⟨hu.1, by linarith [h.right_pos (!a)]⟩
      · obtain ⟨h1, h2⟩ := abs_lt.1 hu
        refine ⟨a, _, (hO _ _).2 ?_, hfwd l θ a u hl ⟨q, hθ⟩⟩
        rw [mul_div_cancel_left₀ _ (F.speed_pos _).ne']
        exact ⟨by linarith [hεα a], by linarith [hεβ (!a)]⟩
    · rintro ⟨a, t, ht, hs⟩
      rw [hback l θ a t hs (Ioo_subset_Icc_self ((hO a t).1 ht))]
      exact (hmem a _ (Ioo_subset_Icc_self ((hO a t).1 ht))).2 ((hO a t).1 ht)

end SmoothingFrame

/-- A frame at a crossing with corners inside a disc about it. -/
theorem TwoArcs.exists_frame (h : D.TwoArcs p r x α β) (hr : 0 < r)
    (hx : ∀ a, D (x a).1 (x a).2 = p) :
    ∃ (Q : Type) (_ : Fintype Q) (F : D.SmoothingFrame Q), D.TwoArcs p r F.cut α β ∧
      (∀ a, F.ε < α a) ∧ (∀ a, F.ε < β a) ∧ F.CornersInside p r ∧
      D (F.cut false).1 (F.cut false).2 = p := by
  have hne : ¬ SameParam (x false).1 (x true).1 (x false).2 (x true).2 := fun hs =>
    Bool.false_ne_true (h.eq_of_sameParam false true 0 0
      ⟨by linarith [h.left_pos false], (h.right_pos false).le⟩
      ⟨by linarith [h.left_pos true], (h.right_pos true).le⟩ (by simpa using hs)).1
  have hev : ∀ᶠ uv : ℝ × ℝ in 𝓝 (0, 0), ∀ a,
      D.branch (x a) uv.1 + D.branch (x (!a)) uv.2 - p ∈ ball p r := by
    refine eventually_all.2 fun a => ?_
    have hc : Continuous fun uv : ℝ × ℝ =>
        D.branch (x a) uv.1 + D.branch (x (!a)) uv.2 - p :=
      (((D.contDiff_branch (x a)).continuous.comp continuous_fst).add
        ((D.contDiff_branch (x (!a))).continuous.comp continuous_snd)).sub continuous_const
    exact hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by
      simp [branch_zero, hx, hr]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set B := min (δ / 4) (min (min (α false) (α true)) (min (β false) (β true)) / 2)
  have hB : 0 < B := lt_min (by positivity) (half_pos
    (lt_min (lt_min (h.left_pos _) (h.left_pos _)) (lt_min (h.right_pos _) (h.right_pos _))))
  suffices key : ∀ {Q : Type} (F : D.SmoothingFrame Q),
      (∀ a, SameParam (F.cut a).1 (x a).1 (F.cut a).2 (x a).2) → F.ε ≤ B →
      D.TwoArcs p r F.cut α β ∧ (∀ a, F.ε < α a) ∧ (∀ a, F.ε < β a) ∧ F.CornersInside p r ∧
        D (F.cut false).1 (F.cut false).2 = p by
    by_cases hij : (x false).1 = (x true).1
    · obtain ⟨F, h1, h2, h3⟩ := D.exists_smoothingFrame_self (i := (x false).1) (a := (x false).2)
        (b := (x true).2) (by rw [hx, hij, hx]) (fun hs => hne ⟨hij, hs.2⟩) hB
      exact ⟨Bool, inferInstance, F, key F (fun a => by
        cases a
        exacts [h1, h2.trans ⟨hij, 0, by simp⟩]) h3⟩
    · obtain ⟨F, h1, h2, h3⟩ := D.exists_smoothingFrame_merge hij
        (a := (x false).2) (b := (x true).2) (by rw [hx, hx]) hB
      exact ⟨Unit, inferInstance, F, key F (fun a => by
        cases a
        · rw [h1]; exact SameParam.refl _ _
        · rw [h2]; exact SameParam.refl _ _) h3⟩
  intro Q F hF hεB
  have h' := h.congr hF
  have hB' := hB
  simp only [B, lt_min_iff] at hB'
  have hεB' : F.ε ≤ δ / 4 := hεB.trans (min_le_left _ _)
  have hεm := hεB.trans (min_le_right _ _)
  have hεpos := F.eps_pos
  have hα : ∀ a, F.ε < α a := fun a => by
    have h1 := min_le_left (min (α false) (α true)) (min (β false) (β true))
    cases a <;> linarith [min_le_left (α false) (α true), min_le_right (α false) (α true)]
  have hβ : ∀ a, F.ε < β a := fun a => by
    have h1 := min_le_right (min (α false) (α true)) (min (β false) (β true))
    cases a <;> linarith [min_le_left (β false) (β true), min_le_right (β false) (β true)]
  refine ⟨h', hα, hβ, fun a t ht => ⟨?_, (h'.mem_ball_iff _ _).2
    ⟨a, t, ⟨by linarith [hα a, (abs_lt.1 ht).1], by linarith [hβ a, (abs_lt.1 ht).2]⟩,
      SameParam.refl _ _⟩⟩, by rw [D.apply_eq_of_sameParam (hF false), hx]⟩
  have hbr : ∀ b u, D.branch (F.cut b) u = D.branch (x b) u := fun b u =>
    D.apply_eq_of_sameParam (SmoothingFrame.sameParam_add_right (hF b) u)
  obtain ⟨h1, h2⟩ := PlaneCurve.abs_softPos_le hεpos le_rfl (t := t) (ε₀ := 3 * F.ε)
    (by linarith)
  have := hball (y := (t - Real.softPos F.ε t, Real.softPos F.ε t)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)) a
  show PlaneCurve.corner F.ε (D.branch (F.cut a)) (D.branch (F.cut (!a))) t ∈ ball p r
  rw [PlaneCurve.corner, hbr, hbr, hbr, D.branch_zero (x a), hx]
  exact this

/-- Discs that meet a diagram in two arcs through the crossings carry a Seifert smoothing, and
every other disc meets the smoothing as it meets the diagram. -/
theorem exists_smoothing_of_twoArcs (N : ℕ) :
    ∀ {k : ℕ} (D : PlaneDiagram k) (r : EuclideanSpace ℝ (Fin 2) → ℝ),
      D.crossingNumber = N → (∀ p ∈ D.crossings, 0 < r p) →
      D.crossings.Pairwise (fun p q => Disjoint (closedBall p (r p)) (closedBall q (r q))) →
      (∀ p ∈ D.crossings, ∃ x α β, D.TwoArcs p (r p) x α β ∧ ∀ a, D (x a).1 (x a).2 = p) →
      ∃ (m : ℕ) (S : PlaneDiagram m), D.IsSeifertSmoothing r S ∧
        ∀ c ρ, (∀ p ∈ D.crossings, Disjoint (closedBall p (r p)) (closedBall c ρ)) →
          (∃ x α β, D.TwoArcs c ρ x α β) → ∃ x α β, S.TwoArcs c ρ x α β := by
  induction N with
  | zero =>
    intro k D r hN _ _ _
    have he : D.crossings = ∅ := (ncard_eq_zero D.finite_crossings).1 hN
    exact ⟨k, D, ⟨he, by simp [he], by simp [he], by simp [he], by simp [he],
      fun i t _ => ⟨i, t, 1, one_pos, rfl, (one_smul ℝ _).symm⟩, fun j u _ => ⟨j, u, rfl⟩⟩,
      fun _ _ _ h => h⟩
  | succ N ih =>
    intro k D r hN hpos hpw harcs
    obtain ⟨p, hp⟩ : D.crossings.Nonempty :=
      nonempty_of_ncard_ne_zero (by rw [← crossingNumber, hN]; omega)
    obtain ⟨x, α, β, hx, hxp⟩ := harcs p hp
    obtain ⟨Q, _, F, hcut, hεα, hεβ, hF, hcp⟩ := hx.exists_frame (hpos p hp) hxp
    set e : Fin (Nat.card F.Index) ≃ F.Index := (Finite.equivFin F.Index).symm
    set D' := F.diagram e
    have hcr : D'.crossings = D.crossings \ {p} := by
      rw [F.crossings_diagram, hcp]
    have hsub : ∀ q ∈ D'.crossings, q ∈ D.crossings ∧ q ≠ p := fun q hq => by
      rw [hcr] at hq
      exact hq
    have hdisj : ∀ q ∈ D'.crossings, Disjoint (closedBall p (r p)) (closedBall q (r q)) :=
      fun q hq => hpw hp (hsub q hq).1 (hsub q hq).2.symm
    have harcs' : ∀ q ∈ D'.crossings, ∃ x α β, D'.TwoArcs q (r q) x α β ∧
        ∀ a, D' (x a).1 (x a).2 = q := fun q hq => by
      obtain ⟨x₁, α₁, β₁, h₁, hq₁⟩ := harcs q (hsub q hq).1
      obtain ⟨x₂, α₂, β₂, h₂, hq₂⟩ := hF.exists_twoArcs e h₁ (hdisj q hq)
      exact ⟨x₂, α₂, β₂, h₂, fun a => (hq₂ a).trans (hq₁ a)⟩
    obtain ⟨m, S, ⟨hS, -, -, -, hSarcs, hSD, hDS⟩, htrans⟩ := ih D' r
      (by rw [crossingNumber, hcr, ncard_sdiff_singleton_of_mem hp, ← crossingNumber, hN]; omega)
      (fun q hq => hpos q (hsub q hq).1) (hpw.mono fun q hq => (hsub q hq).1) harcs'
    obtain ⟨xS, αS, βS, hSp⟩ := htrans p (r p) (fun q hq => (hdisj q hq).symm)
      ⟨_, _, _, hF.twoArcs_self e hcut hεα hεβ⟩
    refine ⟨m, S, ⟨hS, hpos, hpw, fun q hq => ?_, fun q hq => ?_, fun i t ht => ?_,
      fun j u hu => ?_⟩, fun c ρ hd hc => ?_⟩
    · obtain ⟨x₁, α₁, β₁, h₁, hq₁⟩ := harcs q hq
      exact ⟨_, _, _, _, _, _, h₁.meetsInTwoArcs,
        ⟨(x₁ false).2, ⟨by linarith [h₁.left_pos false], by linarith [h₁.right_pos false]⟩,
          hq₁ false⟩,
        ⟨(x₁ true).2, ⟨by linarith [h₁.left_pos true], by linarith [h₁.right_pos true]⟩,
          hq₁ true⟩⟩
    · by_cases hqp : q = p
      · subst hqp
        exact ⟨_, _, _, _, _, _, hSp.meetsInTwoArcs⟩
      · exact hSarcs q (by rw [hcr]; exact ⟨hq, hqp⟩)
    · obtain ⟨l, θ, c₁, hc₁, h1, h2⟩ := hSD i t fun q hq => ht q (hsub q hq).1
      have hl : F.newCurve (e l) θ ∉ ball p (r p) := by
        rw [← F.diagram_apply e, h1]
        exact ht p hp
      obtain ⟨y, hy⟩ := hF.exists_org hl
      obtain ⟨c₂, hc₂, hd⟩ := hy.exists_deriv_eq
      refine ⟨y.1, y.2, c₁ / c₂, div_pos hc₁ hc₂, hy.apply_eq.symm.trans h1, ?_⟩
      have e1 : deriv (D' l) θ = c₂ • deriv (D y.1) y.2 := hd
      rw [h2] at e1
      rw [← inv_smul_smul₀ hc₂.ne' (deriv (D y.1) y.2), ← e1, smul_smul, div_eq_inv_mul]
    · obtain ⟨jj, θ, hy⟩ := F.exists_org (hF.offZone (y := (j, u)) (hu p hp))
      have hval : D' (e.symm jj) θ = D j u := by
        rw [F.diagram_apply, e.apply_symm_apply, hy.apply_eq]
      obtain ⟨i, t, hit⟩ := hDS (e.symm jj) θ fun q hq => by
        rw [hval]
        exact hu q (hsub q hq).1
      exact ⟨i, t, hit.trans hval⟩
    · obtain ⟨x₁, α₁, β₁, h₁⟩ := hc
      obtain ⟨x₂, α₂, β₂, h₂, -⟩ := hF.exists_twoArcs e h₁ (hd p hp)
      exact htrans c ρ (fun q hq => hd q (hsub q hq).1) ⟨x₂, α₂, β₂, h₂⟩

/-- Every diagram has a Seifert smoothing inside discs below any positive bounds. -/
theorem exists_isSeifertSmoothing (D : PlaneDiagram k) (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hb : ∀ p ∈ D.crossings, 0 < b p) :
    ∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (S : PlaneDiagram m),
      D.IsSeifertSmoothing r S ∧ ∀ p ∈ D.crossings, r p < b p := by
  have hd : ∀ p : D.crossings, ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, ∃ x α β,
      D.TwoArcs p r x α β ∧ ∀ a, D (x a).1 (x a).2 = p := fun p => exists_twoArcs p.2
  choose δ hδ harcs using hd
  have hfin := D.finite_crossings
  have : Finite D.crossings := hfin
  -- a radius for each crossing
  have hr : ∀ p : D.crossings, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (δ p) ∧ t < b p ∧
      ∀ q : D.crossings, q ≠ p → t < dist (p : EuclideanSpace ℝ (Fin 2)) q / 2 := by
    intro p
    refine (eventually_mem_set.2 (Ioo_mem_nhdsGT (hδ p))).and ((?_ : ∀ᶠ t in _, _).and
      (eventually_all.2 fun q => ?_))
    · filter_upwards [Ioo_mem_nhdsGT (hb p p.2)] with t ht using ht.2
    · by_cases hq : q = p
      · exact .of_forall fun t h => absurd hq h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 fun h : (p : EuclideanSpace ℝ (Fin 2)) = q
          => hq (Subtype.ext h.symm)))] with t ht _ using ht.2
  choose t ht htb htd using fun p => (hr p).exists
  classical
  set r : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => if h : p ∈ D.crossings then t ⟨p, h⟩ else 1
  have hrp : ∀ p : D.crossings, r p = t p := fun p => dif_pos p.2
  obtain ⟨m, S, hS, -⟩ := exists_smoothing_of_twoArcs D.crossingNumber D r rfl
    (fun p hp => (hrp ⟨p, hp⟩).symm ▸ (ht ⟨p, hp⟩).1)
    (fun p hp q hq hne => by
      refine closedBall_disjoint_closedBall ?_
      have h1 := htd ⟨p, hp⟩ ⟨q, hq⟩ fun h => hne (congrArg Subtype.val h).symm
      have h2 := htd ⟨q, hq⟩ ⟨p, hp⟩ fun h => hne (congrArg Subtype.val h)
      rw [dist_comm q p] at h2
      rw [hrp ⟨p, hp⟩, hrp ⟨q, hq⟩]
      linarith)
    (fun p hp => (hrp ⟨p, hp⟩).symm ▸ harcs ⟨p, hp⟩ _ (ht ⟨p, hp⟩))
  exact ⟨r, m, S, hS, fun p hp => (hrp ⟨p, hp⟩).symm ▸ htb ⟨p, hp⟩⟩

/-- A closed braid diagram about `O` has a Seifert smoothing inside discs that miss `O`. -/
theorem exists_isSeifertSmoothing_notMem {n : ℕ} {O : EuclideanSpace ℝ (Fin 2)}
    (h : D.IsClosedBraidDiagram O n) :
    ∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (S : PlaneDiagram m),
      D.IsSeifertSmoothing r S ∧ ∀ p ∈ D.crossings, O ∉ closedBall p (r p) := by
  obtain ⟨r, m, S, hS, hr⟩ := D.exists_isSeifertSmoothing (fun p => dist O p) fun p hp => by
    obtain ⟨i, j, s, t, rfl, -, -⟩ := hp
    obtain ⟨ρ, θ, -, -, hρ⟩ := h.1 i
    refine dist_pos.2 fun he => ?_
    have h1 := congrArg (fun v => ‖v - O‖) (he.trans (hρ s).2)
    simp only [sub_self, norm_zero, polarPoint, add_sub_cancel_left, norm_smul] at h1
    have h2 : (0 : ℝ) < ‖(!₂[Real.cos (θ s), Real.sin (θ s)] : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [norm_pos_iff]
      intro h0
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      simp at e0 e1
      have := Real.sin_sq_add_cos_sq (θ s)
      rw [e0, e1] at this
      norm_num at this
    nlinarith [Real.norm_of_nonneg (hρ s).1.le, (hρ s).1]
  exact ⟨r, m, S, hS, fun p hp hO => (mem_closedBall.1 hO).not_gt (hr p hp)⟩

end PlaneDiagram

end Diagram
