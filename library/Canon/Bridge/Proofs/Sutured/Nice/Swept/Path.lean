/-
Trajectories of a field through the level zero of a height.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Field
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates

/-!
# Trajectories through the middle level

The surface is the interior part of the level zero of a height that increases along the field.  A
trajectory through a point of it is above the level at positive times and below it at negative
ones, so it has one point and one time over each of its points; an interior point that a curve
joins to the two sides of the level has one; and over a point that is not at an extreme height
both depend continuously on the point.

## Main definitions

* `Sutured.Nice.path w ι p`: the trajectory, with its times.
* `Sutured.Nice.IsLevel ι f`: the surface is the level.

## Main results

* `Sutured.Nice.IsLevel.path_unique`, `Sutured.Nice.IsLevel.exists_path_of_curve`.
* `Sutured.Nice.IsLevel.eventually_mem_of_path`, `Sutured.Nice.IsLevel.eventually_exists_path`.
* `Sutured.Nice.IsLevel.eventually_path_mem`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {X : Type*}

/-- The trajectory of the field through the point `p` of the surface, with its times. -/
def path (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (ι : X → M) (p : X) : Set (ℝ × M) :=
  {a | ∃ c : ℝ → M, IsMIntegralCurveOn c w (uIcc 0 a.1) ∧ c 0 = ι p ∧ c a.1 = a.2}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A curve from a point of the surface gives points of its trajectory. -/
theorem mem_path_of_curve {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {ι : X → M} {p : X} {c : ℝ → M}
    {a b s t : ℝ} (hc : IsMIntegralCurveOn c w (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (he : c s = ι p) : (t - s, c t) ∈ path w ι p := by
  refine ⟨fun u => c (u + s), (hc.comp_add s).mono fun u hu => ?_, by simpa using he, by simp⟩
  show u + s ∈ Icc a b
  rcases le_total 0 (t - s) with h0 | h0
  · rw [uIcc_of_le h0] at hu
    exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2, ht.2]⟩
  · rw [uIcc_of_ge h0] at hu
    exact ⟨by linarith [hu.1, ht.1], by linarith [hu.2, hs.2]⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The trajectories of the reversed field have the opposite times. -/
theorem mem_path_neg {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {ι : X → M} {p : X} {t : ℝ} {q : M} :
    (t, q) ∈ path (fun x => -w x) ι p ↔ (-t, q) ∈ path w ι p := by
  have key : ∀ (u : ∀ x : M, TangentSpace (𝓡∂ 3) x) (t : ℝ), (t, q) ∈ path u ι p →
      (-t, q) ∈ path (fun x => -u x) ι p := by
    rintro u t ⟨c, hc, h0, ht⟩
    have h1 := IsHeightField.isMIntegralCurveOn_neg hc
    have h2 := mem_path_of_curve (p := p) (s := 0) (t := -t) h1
      ⟨by linarith [le_max_left (0 : ℝ) t], by linarith [min_le_left (0 : ℝ) t]⟩
      ⟨by linarith [le_max_right (0 : ℝ) t], by linarith [min_le_right (0 : ℝ) t]⟩
      (by simpa using h0)
    rw [sub_zero] at h2
    simp only [comp_apply, neg_mul_neg, mul_one] at h2
    rwa [show c t = q from ht] at h2
  exact ⟨fun h => by simpa using key _ _ h, fun h => by simpa using key _ _ h⟩

/-- The surface is embedded with the interior part of the level zero as image. -/
structure IsLevel [TopologicalSpace X] (ι : X → M) (f : M → ℝ) : Prop where
  /-- It is embedded. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- Its image is the level. -/
  range_eq : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}

namespace IsLevel

variable [TopologicalSpace X] {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {ι : X → M}
  (hι : IsLevel ι f) (h : IsHeightField w f)

include hι

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The same surface for the opposite height. -/
theorem neg : IsLevel ι fun q => -f q :=
  ⟨hι.isEmbedding, hι.range_eq.trans (by simp)⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the surface has height zero. -/
theorem height_eq (p : X) : f (ι p) = 0 := (hι.range_eq.subset (mem_range_self p)).2

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the surface is interior. -/
theorem mem_interior (p : X) : ι p ∈ (𝓡∂ 3).interior M :=
  (hι.range_eq.subset (mem_range_self p)).1

include h

variable {p p' : X} {t t' : ℝ} {q : M}

/-- At positive times a trajectory is above the level. -/
theorem height_pos (hq : (t, q) ∈ path w ι p) (ht : 0 < t) : 0 < f q := by
  obtain ⟨c, hc, h0, h1⟩ := hq
  obtain rfl : c t = q := h1
  change IsMIntegralCurveOn c w (uIcc 0 t) at hc
  rw [uIcc_of_le ht.le] at hc
  exact h.height_pos_of_level hc ht (by rw [h0, hι.height_eq])

/-- At negative times a trajectory is below the level. -/
theorem height_neg (hq : (t, q) ∈ path w ι p) (ht : t < 0) : f q < 0 := by
  obtain ⟨c, hc, h0, h1⟩ := hq
  obtain rfl : c t = q := h1
  change IsMIntegralCurveOn c w (uIcc 0 t) at hc
  rw [uIcc_of_ge ht.le] at hc
  exact h.height_neg_of_level hc ht (by rw [h0, hι.height_eq])

/-- The time of a point on a trajectory has the sign of its height. -/
theorem time_pos_iff (hq : (t, q) ∈ path w ι p) : 0 < t ↔ 0 < f q := by
  refine ⟨hι.height_pos h hq, fun hf => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · linarith [hι.height_neg h hq ht]
  · obtain ⟨c, -, h0, h1⟩ := hq
    rw [show c 0 = q from h1] at h0
    linarith [h0 ▸ hι.height_eq p]
  · exact ht

/-- The time of a point on a trajectory is negative exactly when the point is below the level. -/
theorem time_neg_iff (hq : (t, q) ∈ path w ι p) : t < 0 ↔ f q < 0 := by
  have h1 := hι.neg.time_pos_iff h.neg (p := p) (t := -t) (q := q)
    (mem_path_neg.2 (by simpa using hq))
  simpa using h1

/-- The height of a point between the surface and a point of a trajectory is between their
heights. -/
theorem height_between {c : ℝ → M} (hc : IsMIntegralCurveOn c w (uIcc 0 t)) (h0 : c 0 = ι p)
    {r : ℝ} (hr : r ∈ uIcc 0 t) : f (c r) ∈ uIcc 0 (f (c t)) := by
  have hm := h.monotoneOn (a := min 0 t) (b := max 0 t) hc
  have hf0 : f (c 0) = 0 := by rw [h0, hι.height_eq]
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hr
    have h1 := hm (left_mem_uIcc) (uIcc_of_le ht ▸ hr : r ∈ uIcc 0 t) hr.1
    have h2 := hm (uIcc_of_le ht ▸ hr : r ∈ uIcc 0 t) right_mem_uIcc hr.2
    simp only [comp_apply, hf0] at h1 h2
    rw [uIcc_of_le (h1.trans h2)]
    exact ⟨h1, h2⟩
  · rw [uIcc_of_ge ht] at hr
    have h1 := hm (uIcc_of_ge ht ▸ hr : r ∈ uIcc 0 t) left_mem_uIcc hr.2
    have h2 := hm right_mem_uIcc (uIcc_of_ge ht ▸ hr : r ∈ uIcc 0 t) hr.1
    simp only [comp_apply, hf0] at h1 h2
    rw [uIcc_of_ge (h2.trans h1)]
    exact ⟨h2, h1⟩

/-- Away from the extreme heights a trajectory is in the interior. -/
theorem mem_interior_of_path [T2Space M] (hq : (t, q) ∈ path w ι p) (hlt : |f q| < 1) :
    q ∈ (𝓡∂ 3).interior M := by
  obtain ⟨c, hc, h0, h1⟩ := hq
  obtain rfl : c t = q := h1
  change IsMIntegralCurveOn c w (uIcc 0 t) at hc
  have hall : ∀ r ∈ uIcc 0 t, |f (c r)| < 1 := fun r hr => by
    have h1 := hι.height_between h hc h0 hr
    exact lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc h1) hlt
  exact (h.mem_interior_iff hc hall left_mem_uIcc right_mem_uIcc).2 (h0 ▸ hι.mem_interior p)

/-- **A point is on one trajectory, at one time.** -/
theorem path_unique [T2Space M] (hq : (t, q) ∈ path w ι p) (hq' : (t', q) ∈ path w ι p') :
    t = t' ∧ p = p' := by
  suffices key : ∀ {u : ∀ x : M, TangentSpace (𝓡∂ 3) x} {g : M → ℝ}, IsHeightField u g →
      IsLevel ι g → ∀ {s s' : ℝ} {a b : X}, (s, q) ∈ path u ι a → (s', q) ∈ path u ι b →
      0 ≤ s → s ≤ s' → s = s' ∧ a = b by
    rcases lt_trichotomy 0 t with ht | ht | ht
    · have ht' : 0 < t' := (hι.time_pos_iff h hq').2 (hι.height_pos h hq ht)
      rcases le_total t t' with hle | hle
      · exact key h hι hq hq' ht.le hle
      · exact (key h hι hq' hq ht'.le hle).imp Eq.symm Eq.symm
    · have ht' : ¬ 0 < t' ∧ ¬ t' < 0 := by
        rw [hι.time_pos_iff h hq', hι.time_neg_iff h hq', ← hι.time_pos_iff h hq,
          ← hι.time_neg_iff h hq, ← ht]
        simp
      exact key h hι hq hq' ht.le (by linarith [not_lt.1 ht'.2, ht.le])
    · have ht' : t' < 0 := (hι.time_neg_iff h hq').2 (hι.height_neg h hq ht)
      have e : ∀ {s : ℝ} {a : X}, (s, q) ∈ path w ι a → (-s, q) ∈ path (fun x => -w x) ι a :=
        fun hs => mem_path_neg.2 (by simpa using hs)
      rcases le_total t t' with hle | hle
      · have := key h.neg hι.neg (e hq') (e hq) (by linarith) (by linarith)
        exact ⟨(neg_injective this.1).symm, this.2.symm⟩
      · exact (key h.neg hι.neg (e hq) (e hq') (by linarith) (by linarith)).imp
          (fun hh => neg_injective hh) id
  intro u g h' hι' s s' a b ⟨c, hc, h0, h1⟩ ⟨c', hc', h0', h1'⟩ hs hle
  rw [uIcc_of_le hs] at hc
  rw [uIcc_of_le (hs.trans hle)] at hc'
  have hd : IsMIntegralCurveOn (fun r => c' (r + (s' - s))) u (Icc 0 s) :=
    (hc'.comp_add (s' - s)).mono fun r hr => show r + (s' - s) ∈ Icc 0 s' from
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have heq := h'.eqOn_of_eq hc hd (right_mem_Icc.2 hs) (by
    show c s = c' (s + (s' - s))
    rw [add_sub_cancel, h1, h1']) (left_mem_Icc.2 hs)
  simp only [zero_add] at heq
  have hss : s = s' := by
    by_contra hne
    have hpos : 0 < g (c' (s' - s)) := h'.height_pos_of_level
      (hc'.mono (Icc_subset_Icc_right (by linarith))) (sub_pos.2 (lt_of_le_of_ne hle hne))
      (by rw [h0', hι'.height_eq])
    rw [← heq, h0, hι'.height_eq] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hss, hι'.isEmbedding.injective ?_⟩
  rw [← h0, ← h0', heq, hss, sub_self]

/-- A curve from below the level to above it, with an interior point and away from the extreme
heights, passes the surface. -/
theorem exists_path_of_curve [T2Space M] {c : ℝ → M} {a b : ℝ}
    (hc : IsMIntegralCurveOn c w (Icc a b)) (hab : a ≤ b)
    (hlt : ∀ s ∈ Icc a b, |f (c s)| < 1) {r : ℝ} (hr : r ∈ Icc a b)
    (hri : c r ∈ (𝓡∂ 3).interior M) (ha : f (c a) ≤ 0) (hb : 0 ≤ f (c b)) :
    ∃ s ∈ Icc a b, ∃ p, c s = ι p ∧ ∀ u ∈ Icc a b, (u - s, c u) ∈ path w ι p := by
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hab
    (h.contMDiff_height.continuous.comp_continuousOn hc.continuousOn) ⟨ha, hb⟩
  obtain ⟨p, hp⟩ := hι.range_eq.superset ⟨(h.mem_interior_iff hc hlt hr hs).2 hri, hs0⟩
  exact ⟨s, hs, p, hp.symm, fun u hu => mem_path_of_curve hc hs hu hp.symm⟩

variable [T2Space M]

/-- On a range of levels a trajectory is an orbit of a height flow that agrees with the field
there, and conversely. -/
theorem mem_path_iff {v : ∀ x : M, TangentSpace (𝓡∂ 3) x} {Θ : ℝ → M → M} {s : ℝ}
    (hΘ : IsHeightFlow v f Θ) (hv : ∀ x, |f x| ≤ s → v x = w x) (hs : |f q| ≤ s) :
    (t, q) ∈ path w ι p ↔ Θ t (ι p) = q := by
  constructor
  · rintro ⟨c, hc, h0, h1⟩
    obtain rfl : c t = q := h1
    change IsMIntegralCurveOn c w (uIcc 0 t) at hc
    have hcv : IsMIntegralCurveOn c v (uIcc 0 t) := fun r hr => by
      have h1 := hι.height_between h hc h0 hr
      have := hc r hr
      rwa [← hv (c r) ((by simpa using abs_sub_left_of_mem_uIcc h1 : |f (c r)| ≤ _).trans hs)]
        at this
    have h1 := hΘ.eq_flow_of_Icc hcv (right_mem_uIcc : t ∈ uIcc 0 t)
    have h2 := hΘ.eq_flow_of_Icc hcv (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 t)
    rw [h1, ← h0, h2, ← hΘ.map_add]
    congr 1
    ring
  · rintro rfl
    refine ⟨fun r => Θ r (ι p), fun r hr => ?_, hΘ.map_zero _, rfl⟩
    have h0 : f (Θ 0 (ι p)) = 0 := by rw [hΘ.map_zero, hι.height_eq]
    have hb : |f (Θ r (ι p))| ≤ s := by
      have hm := hΘ.monotone_height (ι p)
      refine le_trans ?_ hs
      rcases le_total 0 t with ht | ht
      · rw [uIcc_of_le ht] at hr
        have h1 := hm hr.1
        have h2 := hm hr.2
        simp only [h0] at h1
        rw [abs_of_nonneg h1]
        exact h2.trans (le_abs_self _)
      · rw [uIcc_of_ge ht] at hr
        have h1 := hm hr.1
        have h2 := hm hr.2
        simp only [h0] at h2
        rw [abs_of_nonpos h2]
        exact (neg_le_neg h1).trans (neg_le_abs _)
    have := (hΘ.isMIntegralCurve (ι p) r).hasMFDerivWithinAt (s := uIcc 0 t)
    rwa [hv _ hb] at this

/-- Over a point that is not at an extreme height the time and the point of the surface depend
continuously on the point. -/
theorem eventually_mem_of_path (hq : (t, q) ∈ path w ι p) (hlt : |f q| < 1) {U : Set X}
    (hU : U ∈ 𝓝 p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 q, ∀ t' p', (t', y) ∈ path w ι p' → p' ∈ U ∧ |t' - t| < η := by
  obtain ⟨s, hs, hs1⟩ := exists_between hlt
  obtain ⟨v, Θ, hΘ, hv, -⟩ := h.exists_flow s ((abs_nonneg _).trans hs.le) hs1
  have hT := (hι.mem_path_iff h hΘ hv hs.le).1 hq
  have h0 : f (ι p) = 0 := hι.height_eq p
  have hvp : v (ι p) ≠ 0 := by
    rw [hv _ (by rw [h0, abs_zero]; exact (abs_nonneg _).trans hs.le)]
    exact h.ne_zero _ h0
  have hvq : v q ≠ 0 := hT ▸ hΘ.field_flow_ne_zero hvp t
  have hex : ∃ r, f (Θ r q) = 0 := ⟨-t, by rw [← hT, hΘ.flow_neg_flow, h0]⟩
  have hlev : levelTime f Θ 0 q = -t :=
    hΘ.levelTime_eq hvq (by rw [← hT, hΘ.flow_neg_flow, h0])
  obtain ⟨O, hO, hOU⟩ : ∃ O ∈ 𝓝 (ι p), ι ⁻¹' O ⊆ U := by
    rwa [hι.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hU
  have hpt : Θ (levelTime f Θ 0 q) q = ι p := by rw [hlev, ← hT, hΘ.flow_neg_flow]
  filter_upwards [(continuous_abs.comp h.contMDiff_height.continuous).continuousAt.eventually
      (eventually_lt_nhds hs), hΘ.eventually_field_ne_zero hvq,
    (hΘ.continuousAt_flow_levelTime hvq hex).preimage_mem_nhds
      (show O ∈ 𝓝 (Θ (levelTime f Θ 0 q) q) from hpt ▸ hO),
    (hΘ.continuousAt_levelTime hvq hex).eventually
      (Metric.ball_mem_nhds _ hη)] with y hy hvy hyO hyη t' p' hp'
  have hT' := (hι.mem_path_iff h hΘ hv hy.le).1 hp'
  have hlev' : levelTime f Θ 0 y = -t' :=
    hΘ.levelTime_eq hvy (by rw [← hT', hΘ.flow_neg_flow, hι.height_eq])
  refine ⟨hOU ?_, ?_⟩
  · show ι p' ∈ O
    have : Θ (levelTime f Θ 0 y) y = ι p' := by rw [hlev', ← hT', hΘ.flow_neg_flow]
    rw [← this]
    exact hyO
  · have := Metric.mem_ball.1 hyη
    rw [hlev, hlev', Real.dist_eq] at this
    rwa [abs_sub_comm, show -t - -t' = t' - t by ring] at this

/-- Near a point of a trajectory that is not at an extreme height all points are on trajectories. -/
theorem eventually_exists_path (hq : (t, q) ∈ path w ι p) (hlt : |f q| < 1) :
    ∀ᶠ y in 𝓝 q, ∃ t' p', (t', y) ∈ path w ι p' := by
  obtain ⟨s, hs, hs1⟩ := exists_between hlt
  obtain ⟨v, Θ, hΘ, hv, -⟩ := h.exists_flow s ((abs_nonneg _).trans hs.le) hs1
  have hT := (hι.mem_path_iff h hΘ hv hs.le).1 hq
  have h0 : f (ι p) = 0 := hι.height_eq p
  have hvp : v (ι p) ≠ 0 := by
    rw [hv _ (by rw [h0, abs_zero]; exact (abs_nonneg _).trans hs.le)]
    exact h.ne_zero _ h0
  have hvq : v q ≠ 0 := hT ▸ hΘ.field_flow_ne_zero hvp t
  filter_upwards [(continuous_abs.comp h.contMDiff_height.continuous).continuousAt.eventually
      (eventually_lt_nhds hs),
    hΘ.eventually_levelTime_mem hvq (c := 0) ⟨-t, by rw [← hT, hΘ.flow_neg_flow, h0]⟩ one_pos,
    (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (hι.mem_interior_of_path h hq hlt)]
    with y hy ⟨⟨r, hr⟩, _⟩ hyi
  obtain ⟨p', hp'⟩ := hι.range_eq.superset ⟨(hΘ.mem_interior_iff r y).2 hyi, hr⟩
  refine ⟨-r, p', (hι.mem_path_iff h hΘ hv hy.le).2 ?_⟩
  rw [hp', hΘ.flow_neg_flow]

/-- The point of a trajectory depends continuously on the time and the point of the surface. -/
theorem eventually_path_mem (hq : (t, q) ∈ path w ι p) (hlt : |f q| < 1) {O : Set M}
    (hO : O ∈ 𝓝 q) : ∀ᶠ a : X × ℝ in 𝓝 (p, t), ∃ y ∈ O, (a.2, y) ∈ path w ι a.1 := by
  obtain ⟨s, hs, hs1⟩ := exists_between hlt
  obtain ⟨v, Θ, hΘ, hv, -⟩ := h.exists_flow s ((abs_nonneg _).trans hs.le) hs1
  have hT := (hι.mem_path_iff h hΘ hv hs.le).1 hq
  have hc : Continuous fun a : X × ℝ => Θ a.2 (ι a.1) :=
    hΘ.continuous_flow.comp (continuous_snd.prodMk (hι.isEmbedding.continuous.comp continuous_fst))
  have hmem : O ∩ {x | |f x| < s} ∈ 𝓝 (Θ t (ι p)) := hT ▸ inter_mem hO
    ((continuous_abs.comp h.contMDiff_height.continuous).continuousAt.eventually
      (eventually_lt_nhds hs))
  filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (p, t)) hmem] with a ha
  exact ⟨_, ha.1, (hι.mem_path_iff h hΘ hv ha.2.le).2 rfl⟩

end IsLevel

end Sutured.Nice
