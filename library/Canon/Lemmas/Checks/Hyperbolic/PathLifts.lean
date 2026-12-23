/-
Lifts of paths through a local homeomorphism whose partial lifts have limits.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of paths through local homeomorphisms

A local homeomorphism need not lift paths, as a lift can leave the space before the end of the path.
If the lifts of the proper initial parts of a path have limits, then the whole path has a lift.  If
the paths of a contraction of the base to a point can be lifted, then the local homeomorphism is
bijective.

## Main results

* `ChecksPathLifts.exists_lift`: a path lifts when its partial lifts have limits.
* `ChecksPathLifts.bijective_of_contraction`: a local homeomorphism that lifts the paths of a
  contraction is bijective.
-/

open Set Filter Topology unitInterval

namespace ChecksPathLifts

variable {E H : Type*} [TopologicalSpace E] [TopologicalSpace H] {f : E → H}

/-- A lift on `[0, t]` of the path `c`, from the point `p`. -/
def IsLift (f : E → H) (c : ℝ → H) (p : E) (t : ℝ) (a : ℝ → E) : Prop :=
  ContinuousOn a (Icc 0 t) ∧ a 0 = p ∧ ∀ s ∈ Icc 0 t, f (a s) = c s

/-- Two lifts from the same point agree where both are defined. -/
theorem IsLift.eq_of_le (hf : IsLocalHomeomorph f) (sep : IsSeparatedMap f) {c : ℝ → H} {p : E}
    {t t' : ℝ} {a a' : ℝ → E} (h : IsLift f c p t a) (h' : IsLift f c p t' a') {s : ℝ} (hs : 0 ≤ s)
    (ht : s ≤ t) (ht' : s ≤ t') : a s = a' s :=
  sep.eqOn_of_comp_eqOn hf.isLocallyInjective (isPreconnected_Icc (a := 0) (b := s))
    (h.1.mono (Icc_subset_Icc_right ht)) (h'.1.mono (Icc_subset_Icc_right ht'))
    (fun r hr => (h.2.2 r ⟨hr.1, hr.2.trans ht⟩).trans (h'.2.2 r ⟨hr.1, hr.2.trans ht'⟩).symm)
    (left_mem_Icc.2 hs) (h.2.1.trans h'.2.1.symm) (right_mem_Icc.2 hs)

/-- A lift on `[0, t]` with `t < 1` extends beyond `t`. -/
theorem IsLift.exists_gt (hf : IsLocalHomeomorph f) {c : ℝ → H} (hc : Continuous c) {p : E}
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) {a : ℝ → E} (h : IsLift f c p t a) :
    ∃ t' ∈ Ioc t 1, ∃ a', IsLift f c p t' a' := by
  obtain ⟨e, he, hfe⟩ := hf (a t)
  have hct : f (a t) = c t := h.2.2 t (right_mem_Icc.2 ht0)
  have hmem : c ⁻¹' e.target ∈ 𝓝 t := by
    refine hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [← hct, hfe]
    exact e.map_source he
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hlt : t < min (t + δ / 2) 1 := lt_min (by linarith) ht
  refine ⟨min (t + δ / 2) 1, ⟨hlt, min_le_right _ _⟩,
    fun s => if s ≤ t then a s else e.symm (c s), ?_, ?_, fun s hs => ?_⟩
  · have hsub : ∀ s ∈ Icc t (min (t + δ / 2) 1), c s ∈ e.target := fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2.trans (min_le_left _ _)])
    rw [← Icc_union_Icc_eq_Icc ht0 hlt.le]
    refine ContinuousOn.union_of_isClosed (h.1.congr fun s hs => if_pos hs.2)
      ((e.continuousOn_symm.comp hc.continuousOn hsub).congr fun s hs => ?_)
      isClosed_Icc isClosed_Icc
    rcases hs.1.eq_or_lt with rfl | hlt'
    · simp only [le_refl, if_true, Function.comp_apply]
      rw [← hct, hfe, e.left_inv he]
    · exact if_neg hlt'.not_ge
  · simp only [ht0, if_true]
    exact h.2.1
  · by_cases hst : s ≤ t
    · simp only [hst, if_true]
      exact h.2.2 s ⟨hs.1, hst⟩
    · simp only [hst, if_false]
      have hs' : c s ∈ e.target := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (not_le.1 hst).le)]
        linarith [hs.2.trans (min_le_left _ _)])
      rw [hfe, e.right_inv hs']

/-- A curve on `[0, t)` with a limit at `t` extends continuously to `[0, t]`. -/
theorem continuousOn_ite {Y : Type*} [TopologicalSpace Y] {t : ℝ} {q : ℝ → Y}
    (hq : ContinuousOn q (Ico 0 t)) {y : Y} (hy : Tendsto q (𝓝[<] t) (𝓝 y)) :
    ContinuousOn (fun s => if s < t then q s else y) (Icc 0 t) := by
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hst
  · refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono Icc_subset_Iic_self
    rw [ContinuousWithinAt, if_neg (lt_irrefl s)]
    refine hy.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (if_pos hr).symm
  · have hev : Ico 0 t ∈ 𝓝[Icc 0 t] s :=
      mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, hst, fun r hr => ⟨hr.2.1, hr.1⟩⟩
    refine ((hq s ⟨hs.1, hst⟩).mono_of_mem_nhdsWithin hev).congr_of_eventuallyEq ?_ (if_pos hst)
    filter_upwards [hev] with r hr using if_pos hr.2

/-- A curve on `[0, t)` of a covering space has a limit when its projection has one. -/
theorem exists_tendsto_of_isCoveringMap {X : Type*} [TopologicalSpace X] {π : E → X}
    (hπ : IsCoveringMap π) {t : ℝ} (ht : 0 < t) {a : ℝ → E} (ha : ContinuousOn a (Ico 0 t)) {x : X}
    (hx : Tendsto (fun s => π (a s)) (𝓝[<] t) (𝓝 x)) : ∃ q, Tendsto a (𝓝[<] t) (𝓝 q) := by
  have hmem : ∀ u : I, t * u ∈ Icc 0 t := fun u =>
    ⟨mul_nonneg ht.le u.2.1, mul_le_of_le_one_right ht.le u.2.2⟩
  let b : C(I, X) := ⟨fun u => if t * u < t then π (a (t * u)) else x,
    (continuousOn_ite (hπ.continuous.comp_continuousOn ha) hx).comp_continuous (by fun_prop) hmem⟩
  have hb0 : b 0 = π (a 0) := by simp [b, ht]
  let l := hπ.liftPath b (a 0) hb0
  have hl : ∀ s ∈ Ico 0 t, a s = l (projIcc 0 1 zero_le_one (s / t)) := by
    have hcont : ContinuousOn (fun s => l (projIcc 0 1 zero_le_one (s / t))) (Ico 0 t) := by
      fun_prop
    refine hπ.eqOn_of_comp_eqOn isPreconnected_Ico ha hcont (fun s hs => ?_) (left_mem_Ico.2 ht) ?_
    · have h1 : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ht.le, (div_le_one ht).2 hs.2.le⟩
      have h2 := congrFun (hπ.liftPath_lifts b (a 0) hb0) (projIcc 0 1 zero_le_one (s / t))
      simp only [Function.comp_apply] at h2 ⊢
      refine Eq.trans ?_ h2.symm
      simp [b, projIcc_of_mem zero_le_one h1, mul_div_cancel₀ s ht.ne', hs.2]
    · rw [zero_div, projIcc_left]
      exact (hπ.liftPath_zero b (a 0) hb0).symm
  refine ⟨l 1, ?_⟩
  have h1 : Tendsto (fun s => l (projIcc 0 1 zero_le_one (s / t))) (𝓝[<] t) (𝓝 (l 1)) := by
    have h2 : Continuous fun s : ℝ => l (projIcc 0 1 zero_le_one (s / t)) := by fun_prop
    have h3 := (h2.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
    rwa [div_self ht.ne', projIcc_right] at h3
  refine h1.congr' ?_
  filter_upwards [Ico_mem_nhdsLT ht] with s hs using (hl s hs).symm

/-- A path lifts from a point over its start if each lift of a proper initial part of it from this
point has a limit. -/
theorem exists_lift [T2Space H] (hf : IsLocalHomeomorph f) (sep : IsSeparatedMap f) {c : ℝ → H}
    (hc : Continuous c) {p : E} (hp : f p = c 0)
    (hlim : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ a : ℝ → E, ContinuousOn a (Ico 0 t) → a 0 = p →
      (∀ s ∈ Ico 0 t, f (a s) = c s) → ∃ q, Tendsto a (𝓝[<] t) (𝓝 q)) :
    ∃ a, IsLift f c p 1 a := by
  let T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ a, IsLift f c p t a}
  have h0 : (0 : ℝ) ∈ T := by
    refine ⟨left_mem_Icc.2 zero_le_one, fun _ => p, continuousOn_const, rfl, fun s hs => ?_⟩
    rw [Icc_self, mem_singleton_iff] at hs
    rw [hs, hp]
  have hbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  have ht0 : 0 ≤ sSup T := le_csSup hbdd h0
  have ht1 : sSup T ≤ 1 := csSup_le ⟨0, h0⟩ fun s hs => hs.1.2
  generalize ht : sSup T = t at ht0 ht1
  have hdown : ∀ s, 0 ≤ s → s < t → ∃ a, IsLift f c p s a := by
    intro s hs hst
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (ht.symm ▸ hst)
    obtain ⟨a, ha⟩ := hr.2
    exact ⟨a, ha.1.mono (Icc_subset_Icc_right hsr.le), ha.2.1,
      fun r' hr' => ha.2.2 r' ⟨hr'.1, hr'.2.trans hsr.le⟩⟩
  have hmem : ∃ a, IsLift f c p t a := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      exact h0.2
    have : Nonempty E := ⟨p⟩
    choose! A hA using hdown
    -- the lifts on the smaller intervals together
    let q : ℝ → E := fun s => A ((s + t) / 2) s
    have hq : ∀ r, 0 ≤ r → r < t → ∀ s ∈ Icc 0 r, q s = A r s := fun r hr hrt s hs =>
      (hA ((s + t) / 2) (by linarith [hs.1]) (by linarith [hs.2])).eq_of_le hf sep (hA r hr hrt)
        hs.1 (by linarith [hs.2]) hs.2
    have hqc : ContinuousOn q (Ico 0 t) := by
      intro s hs
      have hr0 : 0 ≤ (s + t) / 2 := by linarith [hs.1]
      have hrt : (s + t) / 2 < t := by linarith [hs.2]
      have hsr : s < (s + t) / 2 := by linarith [hs.2]
      have hnhds : Icc 0 ((s + t) / 2) ∈ 𝓝[Ico 0 t] s :=
        mem_nhdsWithin.2 ⟨Iio ((s + t) / 2), isOpen_Iio, hsr, fun r hr => ⟨hr.2.1, hr.1.le⟩⟩
      exact (((hA _ hr0 hrt).1 s ⟨hs.1, hsr.le⟩).congr (hq _ hr0 hrt)
        (hq _ hr0 hrt s ⟨hs.1, hsr.le⟩)).mono_of_mem_nhdsWithin hnhds
    have hqf : ∀ s ∈ Ico 0 t, f (q s) = c s := fun s hs =>
      (hA ((s + t) / 2) (by linarith [hs.1]) (by linarith [hs.2])).2.2 s
        ⟨hs.1, by linarith [hs.2]⟩
    have hq0 : q 0 = p := (hA _ (by linarith) (by linarith)).2.1
    obtain ⟨x, hx⟩ := hlim t ⟨h, ht1⟩ q hqc hq0 hqf
    have hIco : Ico 0 t ∈ 𝓝[<] t := Ico_mem_nhdsLT h
    have hfx : f x = c t := tendsto_nhds_unique
      ((hf.continuous.tendsto x).comp hx)
      (((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [hIco] with s hs using (hqf s hs).symm))
    refine ⟨fun s => if s < t then q s else x, continuousOn_ite hqc hx, ?_, fun s hs => ?_⟩
    · simp only [h, if_true]
      exact hq0
    · by_cases hst : s < t
      · simp only [hst, if_true]
        exact hqf s ⟨hs.1, hst⟩
      · simp only [hst, if_false]
        rw [hfx, le_antisymm hs.2 (not_lt.1 hst)]
  obtain ⟨a, ha⟩ := hmem
  rcases ht1.eq_or_lt with h | h
  · exact ⟨a, h ▸ ha⟩
  · obtain ⟨t', ht', a', ha'⟩ := ha.exists_gt hf hc ht0 h
    have : t' ≤ sSup T := le_csSup hbdd ⟨⟨ht0.trans ht'.1.le, ht'.2⟩, a', ha'⟩
    exact absurd (this.trans_eq ht) ht'.1.not_ge

/-- A separated local homeomorphism from a connected space is bijective when it lifts the paths of a
contraction of its target to the image of a point, from this point. -/
theorem bijective_of_contraction [PreconnectedSpace E] (hf : IsLocalHomeomorph f)
    (sep : IsSeparatedMap f) (F : C(I × H, H)) {p : E} (h1 : ∀ x, F (1, x) = x)
    (hp : ∀ t, F (t, f p) = f p)
    (hlift : ∀ x, ∃ a : C(I, E), a 0 = p ∧ ∀ t, f (a t) = F (t, x)) : Function.Bijective f := by
  choose a ha0 ha using hlift
  have hc : Continuous fun q : I × H => a q.2 q.1 :=
    hf.continuous_lift sep F (g := fun q => a q.2 q.1) (funext fun q => ha q.2 q.1)
      (by simp only [ha0]; exact continuous_const) fun x => (a x).continuous
  let g : H → E := fun x => a x 1
  have hg : Continuous g := hc.comp (continuous_const.prodMk continuous_id)
  have hfg : ∀ x, f (g x) = x := fun x => (ha x 1).trans (h1 x)
  have hgp : g (f p) = p := congrFun (sep.eq_of_comp_eq hf.isLocallyInjective
    (a (f p)).continuous continuous_const (funext fun t => (ha _ t).trans (hp t)) 0 (ha0 _)) 1
  have hgf : (fun y => g (f y)) = id := sep.eq_of_comp_eq hf.isLocallyInjective
    (hg.comp hf.continuous) continuous_id (funext fun y => hfg (f y)) p hgp
  exact ⟨Function.LeftInverse.injective (congrFun hgf), fun x => ⟨g x, hfg x⟩⟩

end ChecksPathLifts
