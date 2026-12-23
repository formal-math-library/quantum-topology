/-
A domain next to the discs at the zeros of a side flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Exits
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Domains next to the discs at zeros

The disc out of a zero of index one, without the zero, is connected.  Next to a point of it that
is on no disc into a zero the regular points are two sides; next to a point on a disc into a zero
of index two they are four quadrants.  So a domain without corners along the disc that takes one
value next to one point of it takes one value next to every point on no disc into a zero.

## Main definitions

* `Canon.Sutured.SideFlow.IsFlatAt`

## Main results

* `Canon.Sutured.SideFlow.isFlatAt_of_isFlatAt_low`
* `Canon.Sutured.SideFlow.isFlatAt_of_isFlatAt_high`
* `Canon.Sutured.SideFlow.isFlatAt_connection`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N}
  {h s : N → ℝ} (F : SideFlow o h s) {φ : ℝ → N → N}

/-- The function takes one value at the regular points next to `q`. -/
def IsFlatAt (D : N → ℤ) (q : N) : Prop :=
  ∃ c, ∀ᶠ r in 𝓝[F.regular] q, D r = c

omit [CompactSpace N] [T2Space N] in
/-- A function flat at a point is flat at the nearby points. -/
theorem eventually_isFlatAt {D : N → ℤ} {q : N} (hq : F.IsFlatAt D q) :
    ∀ᶠ y in 𝓝 q, F.IsFlatAt D y := by
  obtain ⟨c, hc⟩ := hq
  filter_upwards [(eventually_nhdsWithin_iff.1 hc).eventually_nhds] with y hy
  exact ⟨c, eventually_nhdsWithin_iff.2 hy⟩

omit [CompactSpace N] [T2Space N] in
/-- Next to a point where the regular points are the two sides of a coordinate plane, with one
value on each, a function is flat when the values agree. -/
theorem isFlatAt_iff_of_side {D : N → ℤ}
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} {y : N} (hy : y ∈ e.source)
    {l : Fin 3} (hl : e y l = 0) {g : Bool → ℤ}
    (hev : ∀ᶠ r in 𝓝 y, (r ∈ F.regular ↔ e r l ≠ 0) ∧
      (r ∈ F.regular → D r = g (decide (0 < e r l)))) :
    F.IsFlatAt D y ↔ g true = g false := by
  constructor
  · rintro ⟨c, hc⟩
    have key : ∀ a : ℝ, a ≠ 0 → g (decide (0 < a)) = c := by
      intro a ha
      have hct : ContinuousAt (fun t : ℝ => e.symm (e y + t • EuclideanSpace.single l a)) 0 :=
        ContinuousAt.comp (g := e.symm)
          (by simpa using e.continuousAt_symm (e.map_source hy)) (by fun_prop)
      have htg : ∀ᶠ t in 𝓝 (0 : ℝ), e y + t • EuclideanSpace.single l a ∈ e.target :=
        (show ContinuousAt (fun t : ℝ => e y + t • EuclideanSpace.single l a) 0 by
          fun_prop).preimage_mem_nhds (e.open_target.mem_nhds (by simpa using e.map_source hy))
      have hnb : ∀ᶠ t in 𝓝 (0 : ℝ),
          ((e.symm (e y + t • EuclideanSpace.single l a) ∈ F.regular →
              D (e.symm (e y + t • EuclideanSpace.single l a)) = c) ∧
            ((e.symm (e y + t • EuclideanSpace.single l a) ∈ F.regular ↔
              e (e.symm (e y + t • EuclideanSpace.single l a)) l ≠ 0) ∧
            (e.symm (e y + t • EuclideanSpace.single l a) ∈ F.regular →
              D (e.symm (e y + t • EuclideanSpace.single l a)) =
                g (decide (0 < e (e.symm (e y + t • EuclideanSpace.single l a)) l))))) :=
        hct.eventually (p := fun r => (r ∈ F.regular → D r = c) ∧
          ((r ∈ F.regular ↔ e r l ≠ 0) ∧ (r ∈ F.regular → D r = g (decide (0 < e r l)))))
          (by simpa [e.left_inv hy] using (eventually_nhdsWithin_iff.1 hc).and hev)
      obtain ⟨t, ⟨ht1, ⟨h1, h2, h3⟩⟩, ht0⟩ := (((htg.and hnb).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
      have hco : e (e.symm (e y + t • EuclideanSpace.single l a)) l = t * a := by
        rw [e.right_inv ht1]
        simp [hl]
      have hreg := h2.2 (by rw [hco]; exact mul_ne_zero (ne_of_gt ht0) ha)
      rw [← h1 hreg, h3 hreg, hco]
      congr 1
      exact decide_eq_decide.2 (mul_pos_iff_of_pos_left ht0).symm
    rw [← show decide ((0 : ℝ) < 1) = true by simp, key 1 one_ne_zero,
      ← show decide ((0 : ℝ) < -1) = false by simp, key (-1) (by norm_num)]
  · intro hg
    refine ⟨g true, eventually_nhdsWithin_iff.2 (hev.mono fun r hr hreg => ?_)⟩
    rw [hr.2 hreg]
    cases decide (0 < e r l) <;> simp [hg]

omit [CompactSpace N] [T2Space N] in
/-- The zeros are fixed by the flow. -/
theorem flow_low [T2Space N] (hφ : IsFlowOf φ F.field) (i : Fin F.size) (t : ℝ) :
    φ t (F.low i) = F.low i := by
  obtain ⟨χ, hc⟩ := (F.low_zero i).2.1.exists_chart
  exact hc.flow_center hφ F.contMDiff_field t

omit [CompactSpace N] in
/-- A point with an orbit into a zero is not higher than it. -/
theorem height_le_of_mem_stableIn (hφ : IsFlowOf φ F.field) {x r : N}
    (hx : x ∈ stableIn h F.field r) : F.height x ≤ F.height r := by
  obtain ⟨hp, hl⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hx
  refine ge_of_tendsto ((F.contMDiff_height.continuous.tendsto r).comp hl)
    ((eventually_ge_atTop 0).mono fun t ht => ?_)
  have := F.monotoneOn_height hφ (convex_Ici 0) (fun u hu => (hp u hu).le)
    (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simpa [hφ.map_zero] using this

/-- **The disc out of a zero of index one near any of its points** is a coordinate plane, and no
other disc out of a zero comes near. -/
theorem exists_disc_chart (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) {i : Fin F.size} {q : N}
    (hq : q ∈ unstableIn h F.field (F.low i)) :
    ∃ f : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), q ∈ f.source ∧ f q 0 = 0 ∧
      ∀ᶠ y in 𝓝 q, 0 < h y ∧ (f y 0 = 0 ↔ y ∈ unstableIn h F.field (F.low i)) ∧
        ∀ r, y ∈ unstableIn h F.field r → r = F.low i := by
  obtain ⟨e, ρ, -, hpe, he0, hρ, -, hbox⟩ := F.exists_low_box hh hs hφ i
  obtain ⟨hqp, hql⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hq
  have hB : e.source ∩ e ⁻¹' Metric.ball 0 ρ ∈ 𝓝 (F.low i) :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hpe, by simp [he0, hρ]⟩
  obtain ⟨T, hT, hTB⟩ := ((eventually_le_atBot (0 : ℝ)).and (hql.eventually hB)).exists
  have hct : ∀ t, Continuous fun y => φ t y := fun t =>
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  let Φ : N ≃ₜ N :=
    { toFun := φ T
      invFun := φ (-T)
      left_inv := fun y => by rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]
      right_inv := fun y => by rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]
      continuous_toFun := hct T
      continuous_invFun := hct (-T) }
  have hseg : ∀ u ∈ uIcc 0 T, 0 < h (φ u q) := fun u hu =>
    hqp u (by rw [uIcc_of_ge hT] at hu; exact hu.2)
  refine ⟨Φ.toOpenPartialHomeomorph.trans e, ⟨trivial, hTB.1⟩, ?_, ?_⟩
  · change e (φ T q) 0 = 0
    rcases (hbox _ hTB.1 hTB.2).2 with ⟨h0, -⟩ | ⟨-, hno⟩
    · exact h0
    · exact absurd ((F.flow_mem_unstableIn_iff hφ hseg).2 hq) (hno _)
  · filter_upwards [(hct T).continuousAt.preimage_mem_nhds
      ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds hTB),
      F.eventually_segment_pos hh.contMDiff.continuous hφ hseg] with y hyB hys
    have hy0 : 0 < h y := by simpa [hφ.map_zero] using hys 0 left_mem_uIcc
    refine ⟨hy0, ?_, fun r hr => ?_⟩
    · change e (φ T y) 0 = 0 ↔ _
      rw [← F.flow_mem_unstableIn_iff hφ hys]
      rcases (hbox _ hyB.1 hyB.2).2 with ⟨h0, hu, -⟩ | ⟨h0, hno⟩
      · exact iff_of_true h0 hu
      · exact iff_of_false h0 (hno _)
    · have hr' := (F.flow_mem_unstableIn_iff hφ hys).2 hr
      rcases (hbox _ hyB.1 hyB.2).2 with ⟨-, -, huni⟩ | ⟨-, hno⟩
      · exact huni r hr'
      · exact absurd hr' (hno r)

/-- Near a point of the disc out of a zero of index one other than it no orbit ends at a zero of
index one. -/
theorem eventually_notMem_stableIn_low (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) {i : Fin F.size} {q : N}
    (hq : q ∈ unstableIn h F.field (F.low i)) (hne : q ≠ F.low i) :
    (∀ᶠ y in 𝓝 q, ∀ k, y ∉ stableIn h F.field (F.low k)) ∧
      ((∀ j, q ∉ stableIn h F.field (F.high j)) →
        ∀ᶠ y in 𝓝 q, ∀ r, y ∉ stableIn h F.field r) := by
  have hexit : (∀ j, q ∉ stableIn h F.field (F.high j)) →
      ∀ᶠ y in 𝓝 q, ∀ r, y ∉ stableIn h F.field r := fun hno => by
    have hq0 : 0 < h q := by
      simpa [hφ.map_zero] using ((mem_unstableIn_iff F.contMDiff_field hφ).1 hq).1 0 le_rfl
    obtain ⟨T, hT, hneg⟩ := F.exists_neg_forward hh hs hφ hq0
      (F.notMem_stableIn_low hφ hq hne) hno
    have hc : Continuous fun y => h (φ T y) :=
      hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hneg)] with y hy r hr
    exact hy.not_gt (((mem_stableIn_iff F.contMDiff_field hφ).1 hr).1 T hT.le)
  refine ⟨?_, hexit⟩
  by_cases hno : ∀ j, q ∉ stableIn h F.field (F.high j)
  · exact (hexit hno).mono fun y hy k => hy _
  push Not at hno
  obtain ⟨j, hj⟩ := hno
  obtain ⟨hp, hl⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hj
  obtain ⟨T, hT, hpos⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((F.contMDiff_height.continuous.tendsto _).comp hl).eventually
      (eventually_gt_nhds (F.high_zero j).2.2))).exists
  change 0 < F.height (φ T q) at hpos
  have hseg : ∀ u ∈ uIcc 0 T, 0 < h (φ u q) := fun u hu =>
    hp u (by rw [uIcc_of_le hT] at hu; exact hu.1)
  have hc : Continuous fun y => F.height (φ T y) :=
    F.contMDiff_height.continuous.comp
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds hpos),
    F.eventually_segment_pos hh.contMDiff.continuous hφ hseg] with y hy hys k hk
  linarith [F.height_le_of_mem_stableIn hφ ((F.flow_mem_stableIn_iff hφ hys).2 hk),
    (F.low_zero k).2.2]

omit [CompactSpace N] [T2Space N] in
/-- A domain takes one value on a connected set of regular points. -/
theorem IsDomain.eq_of_isPreconnected {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D)
    {S : Set N} (hS : IsPreconnected S) (hSr : S ⊆ F.regular) {a b : N} (ha : a ∈ S)
    (hb : b ∈ S) : D a = D b :=
  hS.constant (fun r hr => (continuousWithinAt_const.congr_of_eventuallyEq
    ((hD.1 r (hSr hr)).filter_mono (nhdsWithin_mono r hSr)) rfl)) ha hb

/-- Next to a point of the disc out of a zero of index one on no disc into a zero the regular
points are two connected sides. -/
theorem exists_sides (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D) {i : Fin F.size}
    {q : N} (hq : q ∈ unstableIn h F.field (F.low i)) (hne : q ≠ F.low i)
    (hno : ∀ j, q ∉ stableIn h F.field (F.high j)) :
    ∃ g : Bool → ℤ, ∀ᶠ z in 𝓝 q, z ∈ unstableIn h F.field (F.low i) →
      (F.IsFlatAt D z ↔ g true = g false) := by
  obtain ⟨f, hqf, hf0, hev⟩ := F.exists_disc_chart hh hs hφ hq
  have hall := hev.and ((F.eventually_notMem_stableIn_low hh hs hφ hq hne).2 hno)
  obtain ⟨δ, hδ, hδB⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ∀ᶠ z in 𝓝 (f q), z ∈ f.target from f.open_target.mem_nhds (f.map_source hqf)).and
      ((f.continuousAt_symm (f.map_source hqf)).eventually (by rwa [f.left_inv hqf])))
  have hreg : ∀ z ∈ Metric.ball (f q) δ, (f.symm z ∈ F.regular ↔ z 0 ≠ 0) := fun z hz => by
    obtain ⟨hzt, ⟨hh0, hiff, huni⟩, hns⟩ := hδB z hz
    rw [f.right_inv hzt] at hiff
    constructor
    · intro hr h0
      exact hr.2 (Or.inl (mem_iUnion.2 ⟨i, Or.inl (hiff.1 h0)⟩))
    · refine fun h0 => ⟨hh0, ?_⟩
      rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
      · exact h0 (hiff.2 (huni _ hk ▸ hk))
      · exact hns _ hk
      · have := F.injective (a₁ := Sum.inr k) (a₂ := Sum.inl i) (huni _ hk)
        simp at this
      · exact hns _ hk
  set c := f q
  have hside : ∀ a : ℝ, a ≠ 0 → ∀ z ∈ Metric.ball c δ, 0 < a * z 0 → ∀ w ∈ Metric.ball c δ,
      0 < a * w 0 → D (f.symm z) = D (f.symm w) := by
    intro a _ z hz hza w hw hwa
    have hconv : Convex ℝ (Metric.ball c δ ∩ {u | 0 < a * u 0}) :=
      (convex_ball c δ).inter (convex_halfSpace_gt
        (f := fun u : EuclideanSpace ℝ (Fin 3) => a * u 0)
        ⟨fun u v => by simp [mul_add], fun r u => by simp; ring⟩ 0)
    refine hD.eq_of_isPreconnected F (hconv.isPreconnected.image f.symm
      (f.continuousOn_symm.mono fun u hu => (hδB u hu.1).1)) ?_ (mem_image_of_mem _ ⟨hz, hza⟩)
      (mem_image_of_mem _ ⟨hw, hwa⟩)
    rintro _ ⟨u, ⟨hu, hua⟩, rfl⟩
    exact (hreg u hu).2 fun e => by simp [e] at hua
  let pt : Bool → EuclideanSpace ℝ (Fin 3) := fun b =>
    c + EuclideanSpace.single 0 (bif b then δ / 2 else -(δ / 2))
  have hpt : ∀ b, pt b ∈ Metric.ball c δ := fun b => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, PiLp.norm_single]
    cases b <;> simp [abs_of_pos hδ] <;> linarith
  refine ⟨fun b => D (f.symm (pt b)), ?_⟩
  filter_upwards [(f.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    (show q ∈ f.source ∩ f ⁻¹' Metric.ball c δ from ⟨hqf, Metric.mem_ball_self hδ⟩)]
    with z ⟨hzs, hzB⟩ hzU
  obtain ⟨-, ⟨-, hiff, -⟩, -⟩ := hδB (f z) hzB
  rw [f.left_inv hzs] at hiff
  refine F.isFlatAt_iff_of_side hzs (hiff.2 hzU) (g := fun b => D (f.symm (pt b))) ?_
  filter_upwards [(f.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    (show z ∈ f.source ∩ f ⁻¹' Metric.ball c δ from ⟨hzs, hzB⟩)] with r ⟨hrs, hrB⟩
  have hr := hreg (f r) hrB
  rw [f.left_inv hrs] at hr
  refine ⟨hr, fun hrr => ?_⟩
  rcases lt_or_gt_of_ne (hr.1 hrr) with hlt | hgt
  · rw [decide_eq_false hlt.not_gt]
    simpa [f.left_inv hrs] using hside (-1) (by norm_num) (f r) hrB (by linarith) (pt false)
      (hpt false) (by simp [pt, c, hf0]; linarith)
  · rw [decide_eq_true hgt]
    simpa [f.left_inv hrs] using hside 1 one_ne_zero (f r) hrB (by linarith) (pt true)
      (hpt true) (by simp [pt, c, hf0]; linarith)

open Classical in
/-- Next to a point of a connection the regular points are four quadrants with the values of the
corner, and along either disc the domain is flat on a side when the two values there agree. -/
theorem exists_quadrants (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D)
    {i j : Fin F.size} {q : N} (hq : q ∈ F.connection i j) :
    ∃ (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (v : Bool → Bool → ℤ),
      q ∈ e.source ∧ e q = 0 ∧
      v true true - v false true - v true false + v false false =
        (if q ∈ x then 1 else 0) - (if q ∈ y then 1 else 0) ∧
      ∀ᶠ z in 𝓝 q, (z ∈ F.regular ↔ e z 0 ≠ 0 ∧ e z 1 ≠ 0) ∧
        (z ∈ F.regular → D z = v (decide (0 < e z 0)) (decide (0 < e z 1))) ∧
        (z ∈ unstableIn h F.field (F.low i) ↔ e z 1 = 0) ∧
        (z ∈ stableIn h F.field (F.high j) ↔ e z 0 = 0) ∧
        ∀ k, z ∈ stableIn h F.field (F.high k) → k = j := by
  obtain ⟨e, -, hqe, he0, -, hdisc, v, hv, hcorner⟩ := hD.2.2 i j q hq
  obtain ⟨e', -, hqe', -, -, -, hoth⟩ := F.transverse i j q hq
  have hne : q ≠ F.low i := fun e => by
    have h1 := (mem_stableIn_iff F.contMDiff_field hφ).1 hq.2
    simp only [e, F.flow_low hφ i] at h1
    have h2 := F.injective (a₁ := Sum.inl i) (a₂ := Sum.inr j)
      (tendsto_nhds_unique tendsto_const_nhds h1.2)
    simp at h2
  obtain ⟨f, -, -, hev⟩ := F.exists_disc_chart hh hs hφ hq.1
  refine ⟨e, v, hqe, he0, hcorner, ?_⟩
  filter_upwards [e.open_source.mem_nhds hqe, e'.open_source.mem_nhds hqe', hev,
    (F.eventually_notMem_stableIn_low hh hs hφ hq.1 hne).1] with z hz hz' ⟨hh0, _, huni⟩ hnl
  obtain ⟨-, h1, h2⟩ := hdisc z hz
  obtain ⟨-, -, hol, hoh⟩ := hoth z hz'
  have hreg : z ∈ F.regular ↔ e z 0 ≠ 0 ∧ e z 1 ≠ 0 := by
    constructor
    · exact fun hr => ⟨fun h0 => hr.2 (Or.inr (mem_iUnion.2 ⟨j, Or.inr (h2.2 h0)⟩)),
        fun h0 => hr.2 (Or.inl (mem_iUnion.2 ⟨i, Or.inl (h1.2 h0)⟩))⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨hh0, ?_⟩
      rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
      · exact hz1 (h1.1 (huni _ hk ▸ hk))
      · exact hnl k hk
      · have := F.injective (a₁ := Sum.inr k) (a₂ := Sum.inl i) (huni _ hk)
        simp at this
      · obtain rfl : k = j := by_contra fun hkj => hoh k hkj hk
        exact hz0 (h2.1 hk)
  exact ⟨hreg, fun hr => hv z ⟨hz, hr⟩ (hreg.1 hr).1 (hreg.1 hr).2, h1, h2,
    fun k hk => by_contra fun hkj => hoh k hkj hk⟩

omit [CompactSpace N] in
/-- A point on the disc out of a zero of index one, other than it, is not moved to it. -/
theorem flow_ne_low (hφ : IsFlowOf φ F.field) {i : Fin F.size} {z : N} (hz : z ≠ F.low i)
    (t : ℝ) : φ t z ≠ F.low i := fun e => hz (by
  rw [← hφ.map_zero z, ← neg_add_cancel t, hφ.map_add, e, F.flow_low hφ])

/-- The disc out of a zero of index one, without the zero, is connected. -/
theorem isPreconnected_unstableIn_diff (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) (i : Fin F.size) :
    IsPreconnected (unstableIn h F.field (F.low i) \ {F.low i}) := by
  obtain ⟨e, ρ, -, hpe, he0, hρ, htgt, hbox⟩ := F.exists_low_box hh hs hφ i
  set W := unstableIn h F.field (F.low i) \ {F.low i}
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun a =>
    WithLp.toLp 2 ![0, a.1 * Real.cos a.2, a.1 * Real.sin a.2]
  have hgc : Continuous g := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun l => by fin_cases l <;> simp <;> fun_prop)
  have hgn : ∀ a, 0 ≤ a.1 → ‖g a‖ = a.1 := fun a ha => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [g, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq ha]
  set P0 : Set N := e.symm ∘ g '' (Ioo 0 ρ ×ˢ univ)
  have hgball : ∀ a ∈ Ioo (0 : ℝ) ρ ×ˢ (univ : Set ℝ), g a ∈ Metric.ball 0 ρ := fun a ha => by
    rw [mem_ball_zero_iff, hgn a ha.1.1.le]
    exact ha.1.2
  have hP0 : IsPreconnected P0 :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ (e.continuousOn_symm.comp hgc.continuousOn
      fun a ha => htgt (hgball a ha))
  have hP0W : P0 ⊆ W := by
    rintro _ ⟨a, ha, rfl⟩
    have hb := hgball a ha
    have hr : e (e.symm (g a)) = g a := e.right_inv (htgt hb)
    refine ⟨?_, fun he => ?_⟩
    · rcases (hbox (e.symm (g a)) (e.map_target (htgt hb)) (by rwa [hr])).2 with
        ⟨-, hu, -⟩ | ⟨hne, -⟩
      · exact hu
      · exact absurd (by rw [hr]; simp [g]) hne
    · have h0 : g a = 0 := by
        rw [← hr, show e.symm (g a) = F.low i from he, he0]
      have := hgn a ha.1.1.le
      rw [h0, norm_zero] at this
      exact ha.1.1.ne this
  have hmemP0 : ∀ z ∈ e.source, e z ∈ Metric.ball 0 ρ → z ∈ W → z ∈ P0 := by
    intro z hz hzb hzW
    have h0 : e z 0 = 0 := by
      rcases (hbox z hz hzb).2 with ⟨h0, -⟩ | ⟨-, hno⟩
      · exact h0
      · exact absurd hzW.1 (hno _)
    let w : ℂ := ⟨e z 1, e z 2⟩
    have hw : ‖w‖ = ‖e z‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [h0, w]
    have hpos : 0 < ‖e z‖ := norm_pos_iff.2 fun e0 => hzW.2 (by
      rw [mem_singleton_iff, ← e.left_inv hz, e0, ← he0, e.left_inv hpe])
    refine ⟨(‖w‖, Complex.arg w), ⟨⟨hw ▸ hpos, hw ▸ mem_ball_zero_iff.1 hzb⟩, trivial⟩, ?_⟩
    have hg : g (‖w‖, Complex.arg w) = e z := by
      ext l
      fin_cases l
      · simp [g, h0]
      · simp [g, Complex.norm_mul_cos_arg, w]
      · simp [g, Complex.norm_mul_sin_arg, w]
    simp only [comp_apply, hg, e.left_inv hz]
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hjoin : ∀ z ∈ W, ∃ S ⊆ W, IsPreconnected S ∧ z ∈ S ∧ (S ∩ P0).Nonempty := by
    rintro z ⟨hzU, hzne⟩
    obtain ⟨hzp, hzl⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hzU
    obtain ⟨T, hT, hTe, hTb⟩ := ((eventually_le_atBot (0 : ℝ)).and (hzl.eventually
      ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        (show F.low i ∈ e.source ∩ e ⁻¹' Metric.ball 0 ρ from ⟨hpe, by simp [he0, hρ]⟩)))).exists
    have hS : (fun u => φ u z) '' Icc T 0 ⊆ W := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨(F.flow_mem_unstableIn_iff hφ fun v hv => hzp v ?_).2 hzU, F.flow_ne_low hφ hzne u⟩
      rw [uIcc_of_ge hu.2] at hv
      exact hv.2
    refine ⟨_, hS, isPreconnected_Icc.image _
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
      ⟨0, ⟨hT, le_rfl⟩, hφ.map_zero z⟩, φ T z, mem_image_of_mem _ ⟨le_rfl, hT⟩,
      hmemP0 _ hTe hTb (hS (mem_image_of_mem _ ⟨le_rfl, hT⟩))⟩
  obtain ⟨A, hAW, hA, haA, hAP⟩ := hjoin a ha
  obtain ⟨B, hBW, hB, hbB, hBP⟩ := hjoin b hb
  refine ⟨A ∪ P0 ∪ B, union_subset (union_subset hAW hP0W) hBW, Or.inl (Or.inl haA), Or.inr hbB,
    (hA.union' hAP hP0).union' ?_ hB⟩
  obtain ⟨w, hwB, hwP⟩ := hBP
  exact ⟨w, Or.inr hwP, hwB⟩

/-- **Flatness goes along the disc out of a zero of index one**: if the domain has no corners on
the disc and is flat at one point of it, it is flat at each point of it on no disc into a zero. -/
theorem isFlatAt_of_isFlatAt_low (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) {x y : Set N} {D : N → ℤ}
    (hD : F.IsDomain x y D) {i : Fin F.size} (hxy : ∀ j, ∀ q ∈ F.connection i j, q ∈ x ↔ q ∈ y)
    {q₀ : N} (hq₀ : q₀ ∈ unstableIn h F.field (F.low i)) (hne₀ : q₀ ≠ F.low i)
    (hflat : F.IsFlatAt D q₀) {q : N} (hq : q ∈ unstableIn h F.field (F.low i))
    (hne : q ≠ F.low i) (hno : ∀ j, q ∉ stableIn h F.field (F.high j)) : F.IsFlatAt D q := by
  classical
  set U := unstableIn h F.field (F.low i)
  let P : Set N := {y | ∀ᶠ z in 𝓝 y, z ∈ U → (∀ j, z ∉ stableIn h F.field (F.high j)) →
    F.IsFlatAt D z}
  let Q : Set N := {y | ∀ᶠ z in 𝓝 y, z ∈ U → (∀ j, z ∉ stableIn h F.field (F.high j)) →
    ¬F.IsFlatAt D z}
  have key : ∀ z ∈ U \ {F.low i}, (z ∈ P ∨ z ∈ Q) ∧ ¬(z ∈ P ∧ z ∈ Q) := by
    rintro z ⟨hzU, hzne⟩
    by_cases hzno : ∀ j, z ∉ stableIn h F.field (F.high j)
    · refine ⟨?_, fun hPQ => (hPQ.2.self_of_nhds hzU hzno) (hPQ.1.self_of_nhds hzU hzno)⟩
      obtain ⟨g, hg⟩ := F.exists_sides hh hs hφ hD hzU hzne hzno
      rcases eq_or_ne (g true) (g false) with he | he
      · exact Or.inl (hg.mono fun w hw hwU _ => (hw hwU).2 he)
      · exact Or.inr (hg.mono fun w hw hwU _ hfl => he ((hw hwU).1 hfl))
    · push Not at hzno
      obtain ⟨j, hj⟩ := hzno
      obtain ⟨e, v, hze, hz0, hcor, hev⟩ := F.exists_quadrants hh hs hφ hD
        (show z ∈ F.connection i j from ⟨hzU, hj⟩)
      have hc0 : v true true - v false true - v true false + v false false = 0 := by
        rw [hcor, if_congr (hxy j z ⟨hzU, hj⟩) rfl rfl, sub_self]
      have hiff : ∀ᶠ w in 𝓝 z, w ∈ U → (∀ k, w ∉ stableIn h F.field (F.high k)) →
          (F.IsFlatAt D w ↔ v true true = v true false) := by
        filter_upwards [hev.eventually_nhds, e.open_source.mem_nhds hze] with w hw hws hwU hwno
        obtain ⟨-, -, h1, h2, -⟩ := hw.self_of_nhds
        have he0 : e w 0 ≠ 0 := fun e0 => hwno j (h2.2 e0)
        have hsgn : ∀ᶠ r in 𝓝 w, decide (0 < e r 0) = decide (0 < e w 0) ∧ e r 0 ≠ 0 := by
          have hc : ContinuousAt (fun r => e r 0) w :=
            ((PiLp.continuous_apply 2 _ 0).continuousAt).comp (e.continuousAt hws)
          rcases lt_or_gt_of_ne he0 with hlt | hgt
          · filter_upwards [hc.eventually (eventually_lt_nhds hlt)] with r hr
            exact ⟨by rw [decide_eq_false hr.not_gt, decide_eq_false hlt.not_gt], hr.ne⟩
          · filter_upwards [hc.eventually (eventually_gt_nhds hgt)] with r hr
            exact ⟨by rw [decide_eq_true hr, decide_eq_true hgt], hr.ne'⟩
        rw [F.isFlatAt_iff_of_side hws (h1.1 hwU) (g := v (decide (0 < e w 0)))
          ((hw.and hsgn).mono fun r hr => ⟨by rw [hr.1.1]; exact and_iff_right hr.2.2,
            fun hrr => by rw [hr.1.2.1 hrr, hr.2.1]⟩)]
        cases decide (0 < e w 0)
        · constructor <;> intro <;> linarith
        · rfl
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne (v true true) (v true false) with he | he
        · exact Or.inl (hiff.mono fun w hw hwU hwno => (hw hwU hwno).2 he)
        · exact Or.inr (hiff.mono fun w hw hwU hwno hfl => he ((hw hwU hwno).1 hfl))
      · rintro ⟨hP, hQ⟩
        have hct : ContinuousAt
            (fun t : ℝ => e.symm (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 :=
          ContinuousAt.comp (g := e.symm)
            (by simpa [← hz0] using e.continuousAt_symm (e.map_source hze)) (by fun_prop)
        have htg : ∀ᶠ t in 𝓝 (0 : ℝ),
            t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ e.target :=
          (show ContinuousAt (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 by
            fun_prop).preimage_mem_nhds (e.open_target.mem_nhds (by
              simpa [← hz0] using e.map_source hze))
        obtain ⟨t, ⟨⟨⟨hPt, hQt⟩, -, -, h1, h2, h3⟩, htt⟩, ht⟩ :=
          (((hct.eventually (p := fun w => ((w ∈ U → (∀ k, w ∉ stableIn h F.field (F.high k)) →
              F.IsFlatAt D w) ∧ (w ∈ U → (∀ k, w ∉ stableIn h F.field (F.high k)) →
              ¬F.IsFlatAt D w)) ∧ (w ∈ F.regular ↔ e w 0 ≠ 0 ∧ e w 1 ≠ 0) ∧
              (w ∈ F.regular → D w = v (decide (0 < e w 0)) (decide (0 < e w 1))) ∧
              (w ∈ unstableIn h F.field (F.low i) ↔ e w 1 = 0) ∧
              (w ∈ stableIn h F.field (F.high j) ↔ e w 0 = 0) ∧
              ∀ k, w ∈ stableIn h F.field (F.high k) → k = j)
            (by simpa [← hz0, e.left_inv hze] using (hP.and hQ).and hev)).and htg).filter_mono
              (nhdsWithin_le_nhds (s := Ioi 0))).and (self_mem_nhdsWithin (a := (0 : ℝ))) |>.exists
        rw [e.right_inv htt] at h1 h2
        have hwU : e.symm (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ U :=
          h1.2 (by simp)
        have hwno : ∀ k, e.symm (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∉
            stableIn h F.field (F.high k) := fun k hk => by
          obtain rfl := h3 k hk
          exact (ne_of_gt (show (0 : ℝ) < t from ht)) (by simpa using h2.1 hk)
        exact hQt hwU hwno (hPt hwU hwno)
  have hPo : IsOpen P := isOpen_setOfPred_eventually_nhds
  have hQo : IsOpen Q := isOpen_setOfPred_eventually_nhds
  have hP₀ : q₀ ∈ P := (F.eventually_isFlatAt hflat).mono fun z hz _ _ => hz
  by_contra hnf
  have hQq : q ∈ Q := (key q ⟨hq, hne⟩).1.resolve_left fun hP => hnf (hP.self_of_nhds hq hno)
  obtain ⟨z, hz, hzP, hzQ⟩ := F.isPreconnected_unstableIn_diff hh hs hφ i P Q hPo hQo
    (fun z hz => (key z hz).1) ⟨q₀, ⟨hq₀, hne₀⟩, hP₀⟩ ⟨q, ⟨hq, hne⟩, hQq⟩
  exact (key z hz).2 ⟨hzP, hzQ⟩

omit [CompactSpace N] [T2Space N] in
open Classical in
/-- A domain of a side flow is one of the reversed flow. -/
theorem IsDomain.reverse {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D)
    (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) : (F.reverse hsd).IsDomain x y D := by
  refine ⟨?_, ?_, fun i j p hp => ?_⟩
  · rw [regular_reverse]
    exact hD.1
  · rw [regular_reverse]
    exact fun q hq hsq => hD.2.1 q hq (neg_eq_zero.1 hsq)
  · replace hp : p ∈ F.connection j i := (connection_reverse F hsd i j).le hp
    obtain ⟨e, he, hpe, h0, ⟨b, hb, hbo⟩, hq, v, hv, hcor⟩ := hD.2.2 j i p hp
    obtain ⟨e', he', hs', h0', hb', hv', hco⟩ :=
      exists_swapped_chart he hpe h0 b hb hbo (X := F.field)
    refine ⟨e', he', hs' ▸ hpe, h0', hb', fun q hq' => ?_, fun a c => v c a,
      fun q hq' h1 h2 => ?_, ?_⟩
    · rw [hs'] at hq'
      obtain ⟨g1, g2, g3⟩ := hq q hq'
      refine ⟨hv' q hq' g1, ?_, ?_⟩
      · show q ∈ unstableIn h (fun y => -F.field y) (F.high i) ↔ _
        rw [unstableIn_neg, (hco q).2]
        exact g3
      · show q ∈ stableIn h (fun y => -F.field y) (F.low j) ↔ _
        rw [stableIn_neg, (hco q).1]
        exact g2
    · rw [hs', regular_reverse] at hq'
      rw [(hco q).1] at h1 ⊢
      rw [(hco q).2] at h2 ⊢
      exact hv q hq' h2 h1
    · rw [← hcor]
      ring

/-- **Flatness goes along the disc into a zero of index two.** -/
theorem isFlatAt_of_isFlatAt_high (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) {x y : Set N} {D : N → ℤ}
    (hD : F.IsDomain x y D) {j : Fin F.size} (hxy : ∀ i, ∀ q ∈ F.connection i j, q ∈ x ↔ q ∈ y)
    {q₀ : N} (hq₀ : q₀ ∈ stableIn h F.field (F.high j)) (hne₀ : q₀ ≠ F.high j)
    (hflat : F.IsFlatAt D q₀) {q : N} (hq : q ∈ stableIn h F.field (F.high j))
    (hne : q ≠ F.high j) (hno : ∀ i, q ∉ unstableIn h F.field (F.low i)) : F.IsFlatAt D q := by
  have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
  have hU : unstableIn h (F.reverse hsd).field ((F.reverse hsd).low j) =
      stableIn h F.field (F.high j) := unstableIn_neg h F.field _
  have hflat' : (F.reverse hsd).IsFlatAt D q₀ := by
    simpa only [IsFlatAt, regular_reverse] using hflat
  have := (F.reverse hsd).isFlatAt_of_isFlatAt_low hh hs.neg hφ.reverse (hD.reverse F hsd)
    (i := j) (fun i p hp => hxy i p ((connection_reverse F hsd j i).le hp)) (hU ▸ hq₀) hne₀ hflat'
    (hU ▸ hq) hne fun i => by
      rw [show stableIn h (F.reverse hsd).field ((F.reverse hsd).high i) =
        unstableIn h F.field (F.low i) from stableIn_neg h F.field _]
      exact hno i
  simpa only [IsFlatAt, regular_reverse] using this

/-- At a crossing of two discs along each of which the domain is flat it is flat. -/
theorem isFlatAt_connection (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D)
    {i j : Fin F.size} {q : N} (hq : q ∈ F.connection i j)
    (hU : ∀ᶠ z in 𝓝 q, z ∈ unstableIn h F.field (F.low i) →
      z ∉ stableIn h F.field (F.high j) → F.IsFlatAt D z)
    (hS : ∀ᶠ z in 𝓝 q, z ∈ stableIn h F.field (F.high j) →
      z ∉ unstableIn h F.field (F.low i) → F.IsFlatAt D z) :
    F.IsFlatAt D q := by
  obtain ⟨e, v, hqe, hq0, -, hev⟩ := F.exists_quadrants hh hs hφ hD hq
  have key : ∀ (l : Fin 3) (a : ℝ), a ≠ 0 → ∀ P : N → Prop, (∀ᶠ z in 𝓝 q, P z) →
      ∃ t > (0 : ℝ), t • EuclideanSpace.single l a ∈ e.target ∧
        P (e.symm (t • EuclideanSpace.single l a)) := by
    intro l a _ P hP
    have hct : ContinuousAt (fun t : ℝ => e.symm (t • EuclideanSpace.single l a)) 0 :=
      ContinuousAt.comp (g := e.symm)
        (by simpa [← hq0] using e.continuousAt_symm (e.map_source hqe)) (by fun_prop)
    have htg : ∀ᶠ t in 𝓝 (0 : ℝ), t • EuclideanSpace.single l a ∈ e.target :=
      (show ContinuousAt (fun t : ℝ => t • EuclideanSpace.single l a) 0 by
        fun_prop).preimage_mem_nhds (e.open_target.mem_nhds (by
          simpa [← hq0] using e.map_source hqe))
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((htg.and (hct.eventually
      (by simpa [← hq0, e.left_inv hqe] using hP))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
    exact ⟨t, ht, h1, h2⟩
  have hU' : ∀ a : ℝ, a ≠ 0 → v (decide (0 < a)) true = v (decide (0 < a)) false := by
    intro a ha
    obtain ⟨t, ht, htt, hfl, hzev, hsgn⟩ := key 0 a ha
      (fun z => (z ∈ unstableIn h F.field (F.low i) → z ∉ stableIn h F.field (F.high j) →
        F.IsFlatAt D z) ∧ (∀ᶠ w in 𝓝 z, (w ∈ F.regular ↔ e w 0 ≠ 0 ∧ e w 1 ≠ 0) ∧
        (w ∈ F.regular → D w = v (decide (0 < e w 0)) (decide (0 < e w 1))) ∧
        (w ∈ unstableIn h F.field (F.low i) ↔ e w 1 = 0) ∧
        (w ∈ stableIn h F.field (F.high j) ↔ e w 0 = 0) ∧
        ∀ k, w ∈ stableIn h F.field (F.high k) → k = j) ∧ z ∈ e.source)
      (hU.and (hev.eventually_nhds.and (e.open_source.mem_nhds hqe)))
    set z := e.symm (t • EuclideanSpace.single (0 : Fin 3) a)
    have hz : e z = t • EuclideanSpace.single (0 : Fin 3) a := e.right_inv htt
    obtain ⟨-, -, h1, h2, -⟩ := hzev.self_of_nhds
    have hz0 : e z 0 = t * a := by simp [hz]
    have hne : t * a ≠ 0 := mul_ne_zero ht.ne' ha
    have hs0 : ∀ᶠ w in 𝓝 z, decide (0 < e w 0) = decide (0 < a) ∧ e w 0 ≠ 0 := by
      have hc : ContinuousAt (fun r => e r 0) z :=
        ((PiLp.continuous_apply 2 _ 0).continuousAt).comp (e.continuousAt hsgn)
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · filter_upwards [hc.eventually (eventually_lt_nhds
          (show e z 0 < 0 by rw [hz0]; exact mul_neg_of_pos_of_neg ht hlt))] with r hr
        exact ⟨by rw [decide_eq_false hr.not_gt, decide_eq_false hlt.not_gt], hr.ne⟩
      · filter_upwards [hc.eventually (eventually_gt_nhds
          (show 0 < e z 0 by rw [hz0]; exact mul_pos ht hgt))] with r hr
        exact ⟨by rw [decide_eq_true hr, decide_eq_true hgt], hr.ne'⟩
    exact (F.isFlatAt_iff_of_side hsgn (l := 1) (by simp [hz])
      (g := v (decide (0 < a))) ((hzev.and hs0).mono fun r hr =>
        ⟨by rw [hr.1.1]; exact and_iff_right hr.2.2,
          fun hrr => by rw [hr.1.2.1 hrr, hr.2.1]⟩)).1
      (hfl (h1.2 (by simp [hz])) fun hm => hne (hz0 ▸ h2.1 hm))
  have hS' : v true true = v false true := by
    obtain ⟨t, ht, htt, hfl, hzev, hsgn⟩ := key 1 1 one_ne_zero
      (fun z => (z ∈ stableIn h F.field (F.high j) → z ∉ unstableIn h F.field (F.low i) →
        F.IsFlatAt D z) ∧ (∀ᶠ w in 𝓝 z, (w ∈ F.regular ↔ e w 0 ≠ 0 ∧ e w 1 ≠ 0) ∧
        (w ∈ F.regular → D w = v (decide (0 < e w 0)) (decide (0 < e w 1))) ∧
        (w ∈ unstableIn h F.field (F.low i) ↔ e w 1 = 0) ∧
        (w ∈ stableIn h F.field (F.high j) ↔ e w 0 = 0) ∧
        ∀ k, w ∈ stableIn h F.field (F.high k) → k = j) ∧ z ∈ e.source)
      (hS.and (hev.eventually_nhds.and (e.open_source.mem_nhds hqe)))
    set z := e.symm (t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have hz : e z = t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := e.right_inv htt
    obtain ⟨-, -, h1, h2, -⟩ := hzev.self_of_nhds
    have hz1 : 0 < e z 1 := by simpa [hz] using ht
    have hs1 : ∀ᶠ w in 𝓝 z, 0 < e w 1 :=
      (((PiLp.continuous_apply 2 _ 1).continuousAt).comp (e.continuousAt hsgn)).eventually
        (eventually_gt_nhds hz1)
    exact (F.isFlatAt_iff_of_side hsgn (l := 0) (by simp [hz])
      (g := fun b => v b true) ((hzev.and hs1).mono fun r hr =>
        ⟨by rw [hr.1.1]; exact and_iff_left hr.2.ne',
          fun hrr => by rw [hr.1.2.1 hrr, decide_eq_true hr.2]⟩)).1
      (hfl (h2.2 (by simp [hz])) fun hm => hz1.ne' (h1.1 hm))
  refine ⟨v true true, eventually_nhdsWithin_iff.2 (hev.mono fun r hr hrr => ?_)⟩
  rw [hr.2.1 hrr]
  have ht := hU' 1 one_ne_zero
  have hf := hU' (-1) (by norm_num)
  rw [decide_eq_true one_pos] at ht
  rw [decide_eq_false (by norm_num)] at hf
  cases decide (0 < e r 0) <;> cases decide (0 < e r 1)
  · rw [hS', hf]
  · exact hS'.symm
  · exact ht.symm
  · rfl

end Canon.Sutured.SideFlow
