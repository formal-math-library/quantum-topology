/-
Trajectories through the part swept above a set of the middle level do not end on the surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Path
import Canon.Lemmas.Manifold.IntegralCurve.DependenceOnStart

/-!
# Leaving the swept part

Let a closed set `K` be met in the interior by the trajectories through some points of the surface
only, those of them in an open set `O` at negative times.  A point above the level is swept from
`O` when no trajectory from outside `O` comes near it.  Then no curve of the field leads from a
swept point to `K`, not even to a boundary point of it: nearby interior points of `K` would be on
trajectories from `O` at positive times.  So a field changed on a set of swept points only has
the same curves ending on `K`.

## Main definitions

* `Sutured.Nice.IsSwept w f ι O z`.

## Main results

* `Sutured.Nice.Crossed.notMem_of_curve`, `Sutured.Nice.Crossed.notMem_change`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {X : Type*} [TopologicalSpace X]

/-- The interior point `z` is above the level and the trajectories near it come from `O`. -/
def IsSwept (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (ι : X → M) (O : Set X) (z : M) :
    Prop :=
  z ∈ (𝓡∂ 3).interior M ∧ 0 < f z ∧
    ∀ᶠ y in 𝓝 z, ∀ t p, (t, y) ∈ path w ι p → p ∈ O

/-- The closed set `K` is met in the interior by trajectories through `P` only, and by those
through `O ∩ P` below the level. -/
structure Crossed (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (ι : X → M) (K : Set M)
    (P O : Set X) : Prop where
  /-- The field and its height. -/
  field : IsHeightField w f
  /-- The surface. -/
  level : IsLevel ι f
  /-- The set is the closure of its interior points. -/
  dense : K ⊆ closure (K ∩ (𝓡∂ 3).interior M)
  /-- Its interior points are on trajectories through `P`. -/
  exists_path : ∀ q ∈ K ∩ (𝓡∂ 3).interior M, ∃ p ∈ P, ∃ t, (t, q) ∈ path w ι p
  /-- Over `O` they are below the level. -/
  time_neg : ∀ p ∈ P ∩ O, ∀ t q, (t, q) ∈ path w ι p → q ∈ K ∩ (𝓡∂ 3).interior M → t < 0

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {ι : X → M} {K : Set M}
  {P O : Set X}

omit [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace X] in
/-- Being swept is an open condition. -/
theorem isOpen_setOf_isSwept (hf : Continuous f) : IsOpen {z | IsSwept w f ι O z} :=
  ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter
    ((isOpen_lt continuous_const hf).inter isOpen_setOfPred_eventually_nhds))

/-- An interior point above the level whose trajectory comes from the open set `O` is swept. -/
theorem IsLevel.isSwept_of_path [T2Space M] (hι : IsLevel ι f) (h : IsHeightField w f)
    (hO : IsOpen O) {z : M} (hz : z ∈ (𝓡∂ 3).interior M) (h0 : 0 < f z) {t : ℝ} {p : X}
    (hp : (t, z) ∈ path w ι p) (hpO : p ∈ O) : IsSwept w f ι O z :=
  ⟨hz, h0, (hι.eventually_mem_of_path h hp (h.abs_lt_one hz) (hO.mem_nhds hpO) one_pos).mono
    fun _ hy t' p' hp' => (hy t' p' hp').1⟩

variable [T2Space M]

/-- Along a curve above the level the trajectory of the end passes through the start. -/
theorem IsLevel.mem_path_earlier (hι : IsLevel ι f) (h : IsHeightField w f) {c : ℝ → M} {a b : ℝ}
    (hc : IsMIntegralCurveOn c w (Icc a b)) (hab : a ≤ b) (ha : 0 < f (c a)) {t : ℝ} {p : X}
    (hp : (t, c b) ∈ path w ι p) : b - a < t ∧ (t - (b - a), c a) ∈ path w ι p := by
  have hbpos : 0 < f (c b) :=
    ha.trans_le (h.monotoneOn hc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)
  have ht := (hι.time_pos_iff h hp).2 hbpos
  obtain ⟨d, hd, hd0, hd1⟩ := hp
  change IsMIntegralCurveOn d w (uIcc 0 t) at hd
  change d t = c b at hd1
  rw [uIcc_of_le ht.le] at hd
  have hc' : IsMIntegralCurveOn (fun u => c (u + (b - t))) w (Icc (max 0 (t - (b - a))) t) :=
    (hc.comp_add (b - t)).mono fun u hu => show u + (b - t) ∈ Icc a b from
      ⟨by linarith [le_max_right 0 (t - (b - a)), hu.1], by linarith [hu.2]⟩
  have heq := h.eqOn_of_eq (hd.mono (Icc_subset_Icc_left (le_max_left _ _))) hc'
    (right_mem_Icc.2 (max_le ht.le (by linarith))) (by simp [hd1])
    (left_mem_Icc.2 (max_le ht.le (by linarith)))
  rcases le_or_gt t (b - a) with hle | hlt
  · rw [max_eq_left (by linarith)] at heq
    simp only [zero_add] at heq
    have hpos : 0 < f (c (b - t)) := ha.trans_le (h.monotoneOn hc (left_mem_Icc.2 hab)
      ⟨by linarith, by linarith⟩ (by linarith))
    rw [← heq, hd0, hι.height_eq] at hpos
    exact absurd hpos (lt_irrefl _)
  · rw [max_eq_right (by linarith)] at heq
    simp only [show t - (b - a) + (b - t) = a by ring] at heq
    refine ⟨hlt, ?_⟩
    have := mem_path_of_curve (p := p) hd (s := 0) (t := t - (b - a)) ⟨le_rfl, ht.le⟩
      ⟨by linarith, by linarith⟩ hd0
    rwa [sub_zero, heq] at this

namespace Crossed

variable (H : Crossed w f ι K P O)

include H

omit [T2Space M] in
/-- A swept point is off the set. -/
theorem notMem_of_isSwept {z : M} (hz : IsSwept w f ι O z) : z ∉ K := fun hK => by
  obtain ⟨p, hp, t, ht⟩ := H.exists_path z ⟨hK, hz.1⟩
  exact (H.time_neg p ⟨hp, hz.2.2.self_of_nhds t p ht⟩ t z ht ⟨hK, hz.1⟩).not_gt
    ((H.level.time_pos_iff H.field ht).2 hz.2.1)

/-- **No curve of the field leads from a swept point to the set.** -/
theorem notMem_of_curve {c : ℝ → M} {a b : ℝ} (hc : IsMIntegralCurveOn c w (Icc a b))
    (hab : a < b) (ha : IsSwept w f ι O (c a)) : c b ∉ K := by
  intro hK
  have hι := H.level
  have h := H.field
  have hmono := h.monotoneOn hc
  have hbpos : 0 < f (c b) :=
    ha.2.1.trans_le (hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le)
  -- the trajectories through the points of the curve come from `O`
  have hfoot : ∀ s ∈ Icc a b, ∀ t p, (t, c s) ∈ path w ι p → p ∈ O := fun s hs t p hp =>
    ha.2.2.self_of_nhds _ p (hι.mem_path_earlier h (hc.mono (Icc_subset_Icc_right hs.2)) hs.1
      ha.2.1 hp).2
  by_cases hint : c b ∈ (𝓡∂ 3).interior M
  · obtain ⟨p, hpP, t, ht⟩ := H.exists_path _ ⟨hK, hint⟩
    exact (H.time_neg p ⟨hpP, hfoot b (right_mem_Icc.2 hab.le) t p ht⟩ t _ ht ⟨hK, hint⟩).not_gt
      ((hι.time_pos_iff h ht).2 hbpos)
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hw1 : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1
      fun x => (⟨x, -w x⟩ : TangentBundle (𝓡∂ 3) M) := h.neg.contMDiff_field.of_le (by simp)
  obtain ⟨δ₁, hδ₁, hstay⟩ := Manifold.exists_eventually_curve_mem hw1 (c b)
    ((isOpen_lt continuous_const h.contMDiff_height.continuous).mem_nhds hbpos)
  obtain ⟨δ₂, hδ₂, hend⟩ := Manifold.exists_eventually_curve_endpoint_mem hw1 (c b)
  -- a point of the curve shortly before its end
  set δ := min (min δ₁ δ₂) (b - a)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hδab : δ ≤ b - a := min_le_right _ _
  obtain ⟨s, hs, hslt⟩ := h.exists_abs_lt c (b - δ) (b - δ / 2) (by linarith)
    (hc.mono (Icc_subset_Icc (by linarith) (by linarith)))
  have hsab : s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfs : 0 < f (c s) := ha.2.1.trans_le (hmono (left_mem_Icc.2 hab.le) hsab hsab.1)
  have hsint : c s ∈ (𝓡∂ 3).interior M := by
    refine (h.mem_interior_iff (hc.mono (Icc_subset_Icc_right hsab.2)) (fun u hu => ?_)
      (left_mem_Icc.2 hsab.1) (right_mem_Icc.2 hsab.1)).2 ha.1
    have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans hsab.2⟩
    have h1 := hmono (left_mem_Icc.2 hab.le) hu' hu.1
    have h2 := hmono hu' hsab hu.2
    simp only [comp_apply] at h1 h2
    rw [abs_of_pos (ha.2.1.trans_le h1)]
    exact lt_of_le_of_lt (h2.trans (le_abs_self _)) hslt
  have hnear : ∀ᶠ y in 𝓝 (c s), ∀ t p, (t, y) ∈ path w ι p → p ∈ O := by
    obtain ⟨v, Θ, R, hΘ, -, hR, -, hv, -, he⟩ := h.exists_flow_curve (s := (1 + |f (c s)|) / 2)
      (by linarith) (hc.mono (Icc_subset_Icc_right hsab.2)) fun u hu => by
        have h1 := hmono (left_mem_Icc.2 hab.le) ⟨hu.1, hu.2.trans hsab.2⟩ hu.1
        have h2 := hmono ⟨hu.1, hu.2.trans hsab.2⟩ hsab hu.2
        simp only [comp_apply] at h1 h2
        rw [abs_of_pos (ha.2.1.trans_le h1)]
        exact lt_of_le_of_lt (h2.trans (le_abs_self _)) hslt
    set T := s - a
    have hT : Θ (-T) (c s) = c a := by
      rw [he a (left_mem_Icc.2 hsab.1) s (right_mem_Icc.2 hsab.1)]
      simp [T]
    filter_upwards [(hΘ.continuous_time (-T)).continuousAt.eventually
        (hT ▸ (isOpen_setOf_isSwept h.contMDiff_height.continuous).mem_nhds ha :
          {z | IsSwept w f ι O z} ∈ 𝓝 (Θ (-T) (c s))),
      h.contMDiff_height.continuous.continuousAt.eventually (eventually_lt_nhds
        (show f (c s) < R by linarith [le_abs_self (f (c s))]))] with y hy hyR t p hp
    have hyc : IsMIntegralCurveOn (fun u => Θ (u - T) y) w (Icc 0 T) := fun u hu => by
      have hm := hΘ.monotone_height y
      have h1 := hm (show -T ≤ u - T by linarith [hu.1])
      have h2 := hm (show u - T ≤ 0 by linarith [hu.2])
      simp only [hΘ.map_zero] at h2
      have hle : |f (Θ (u - T) y)| ≤ R := by
        rw [abs_of_pos (hy.2.1.trans_le h1)]
        exact h2.trans hyR.le
      have h3 := ((hΘ.isMIntegralCurve y).comp_add (-T) u).hasMFDerivWithinAt (s := Icc 0 T)
      rw [← hv _ hle]
      simp only [comp_def] at h3
      exact h3
    refine hy.2.2.self_of_nhds (t - T) p ?_
    have := (hι.mem_path_earlier h hyc (by linarith [hsab.1]) (by simpa using hy.2.1)
      (t := t) (p := p) (by simpa [hΘ.map_zero] using hp)).2
    simpa using this
  -- the interior points of the set near the end
  set r := b - s
  have hr0 : 0 ≤ r := by linarith [hsab.2]
  have hrδ : r ≤ δ := by linarith [hs.1]
  have hrev : IsMIntegralCurveOn (fun u => c (b - u)) (fun x => -w x) (Icc 0 r) := by
    have h1 := (IsHeightField.isMIntegralCurveOn_neg
      (hc.mono (Icc_subset_Icc hsab.1 le_rfl))).comp_add (-b)
    refine Manifold.IsMIntegralCurveOn.congr_eqOn (h1.mono fun u hu => ?_) fun u _ => ?_
    · show u + -b ∈ Icc (-b) (-s)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · show c (b - u) = c ((u + -b) * -1)
      congr 1
      ring
  have hO' : {y | ∀ t p, (t, y) ∈ path w ι p → p ∈ O} ∈ 𝓝 ((fun u => c (b - u)) r) := by
    show _ ∈ 𝓝 (c (b - r))
    rw [show b - r = s by simp [r]]
    exact hnear
  have hev := (hstay.and (hend r _ hr0
    (hrδ.trans ((min_le_left _ _).trans (min_le_right _ _))) hrev (by simp) _ hO')).and
    (h.contMDiff_height.continuous.continuousAt.eventually (eventually_gt_nhds hbpos))
  obtain ⟨y, hyK, ⟨hy1, hy2⟩, hy3⟩ :=
    ((mem_closure_iff_frequently.1 (H.dense hK)).and_eventually hev).exists
  obtain ⟨p, hpP, t, hp⟩ := H.exists_path y hyK
  have ht : 0 < t := (hι.time_pos_iff h hp).2 hy3
  obtain ⟨d, hd, hd0, hd1⟩ := id hp
  change IsMIntegralCurveOn d w (uIcc 0 t) at hd
  change d t = y at hd1
  rw [uIcc_of_le ht.le] at hd
  have hdrev : ∀ T ≤ t, IsMIntegralCurveOn (fun u => d (t - u)) (fun x => -w x) (Icc 0 T) :=
    fun T hT => by
      refine Manifold.IsMIntegralCurveOn.congr_eqOn
        (((IsHeightField.isMIntegralCurveOn_neg hd).comp_add (-t)).mono fun u hu => ?_)
        fun u _ => ?_
      · show u + -t ∈ Icc (-t) (-0)
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · show d (t - u) = d ((u + -t) * -1)
        congr 1
        ring
  rcases lt_or_ge t r with htr | hrt
  · have h1 := hy1 t (fun u => d (t - u))
      (htr.le.trans (hrδ.trans ((min_le_left _ _).trans (min_le_left _ _)))) (hdrev t le_rfl)
      (by simp [hd1]) t ⟨ht.le, le_rfl⟩
    simp [hd0, hι.height_eq] at h1
  · have hpath := mem_path_of_curve (p := p) hd (s := 0) (t := t - r) ⟨le_rfl, ht.le⟩
      ⟨by linarith, by linarith⟩ hd0
    have h1 := hy2 (fun u => d (t - u)) (hdrev r hrt) (by simp [hd1]) (t - r) p
      (by simpa using hpath)
    exact (H.time_neg p ⟨hpP, h1⟩ t y hp hyK).not_gt ht

/-- **A field changed on swept points only has the same curves ending on the set.** -/
theorem notMem_change {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {C : Set M} (hC : IsClosed C)
    (hCs : ∀ z ∈ C, IsSwept w f ι O z) (huw : ∀ q ∉ C, u q = w q) {c : ℝ → M} {a b : ℝ}
    (hc : IsMIntegralCurveOn c u (Icc a b)) (hb : c b ∈ K) : ∀ s ∈ Icc a b, c s ∉ C := by
  intro s hs hsC
  set T := Icc a b ∩ c ⁻¹' C with hT
  have hTc : IsClosed T := hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hC
  obtain ⟨s', hs', hmax⟩ := (isCompact_Icc.of_isClosed_subset hTc inter_subset_left).exists_isMaxOn
    ⟨s, hs, hsC⟩ continuousOn_id
  rcases hs'.1.2.eq_or_lt with he | hlt
  · exact H.notMem_of_isSwept (hCs _ hs'.2) (he ▸ hb)
  have hev : ∀ᶠ r in 𝓝[Icc a b] s', IsSwept w f ι O (c r) :=
    (hc.continuousOn s' hs'.1).eventually
      ((isOpen_setOf_isSwept H.field.contMDiff_height.continuous).mem_nhds (hCs _ hs'.2))
  have hle : 𝓝[>] s' ≤ 𝓝[Icc a b] s' := nhdsWithin_le_of_mem
    (mem_of_superset (Ioc_mem_nhdsGT hlt) fun r hr => ⟨hs'.1.1.trans hr.1.le, hr.2⟩)
  obtain ⟨r, hr, hrs', hrb⟩ := ((hev.filter_mono hle).and (Ioo_mem_nhdsGT hlt)).exists
  refine H.notMem_of_curve (c := c) (a := r) (b := b) (fun x hx => ?_) hrb hr hb
  have hxC : c x ∉ C := fun hxC => by
    have : x ≤ s' := hmax ⟨⟨hs'.1.1.trans (hrs'.le.trans hx.1), hx.2⟩, hxC⟩
    linarith [hx.1]
  have := (hc x ⟨hs'.1.1.trans (hrs'.le.trans hx.1), hx.2⟩).mono
    (Icc_subset_Icc_left (hs'.1.1.trans hrs'.le))
  rwa [huw _ hxC] at this

end Crossed

end Sutured.Nice
