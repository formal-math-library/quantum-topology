/-
The deck group of a punctured surface is countable and its peripheral deck transformations have
infinite order.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.DeckLift
import Canon.Bridge.Proofs.Surface.FlatCover.TorsionFree
import Canon.Lemmas.Surface.FlatCover.Lift
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Lemmas.Surface.PeripheralDisc
import Canon.Surface.PeripheralAround

/-!
# The deck group of a punctured surface

The deck group of a connected cover of a second countable space is countable.  The deck
transformation of a whole turn around a puncture of a flat model is not trivial, since the circle
around the puncture bounds no disc, and so it has infinite order, the group having no torsion.

* `IsQuotientCoveringMap.countable_group`: the deck group is countable.
* `Surface.FlatModel.starDeck_zpow_eq_one`: a whole turn around a puncture has infinite order.
-/

open scoped Real
open Complex Filter Topology Set Metric

/-- The deck group of a connected covering of a second countable space is countable. -/
theorem IsQuotientCoveringMap.countable_group {X S G : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [Group G] [MulAction G X] {p : X → S} [SecondCountableTopology S]
    [PreconnectedSpace X] [Nonempty X] (hp : IsQuotientCoveringMap p G) : Countable G := by
  have := Canon.secondCountableTopology_of_isCoveringMap hp.isCoveringMap
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hc : IsCoveringMap p := hp.isCoveringMap
  have : DiscreteTopology (p ⁻¹' {p x}) := (hc (p x)).discreteTopology_fiber
  have : Countable (p ⁻¹' {p x}) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact (hp.fiberEquivGroup ⟨x, rfl⟩).symm.injective.countable

namespace Surface

namespace FlatModel

variable {X S Sbar G : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Sbar]
  [Group G] [MulAction G X] (M : FlatModel S) {p : X → S} {ι : S → Sbar} {g n : ℕ}

/-- A circle around a puncture of a flat model is a loop around that puncture. -/
theorem isPeripheralLoopAround_range_star [T2Space Sbar] (hι : IsEmbedding ι) {q : M.Special}
    {y : Sbar} (hy : y ∉ range ι)
    (hlim : Tendsto (fun z : ℝ × ℝ => ι (M.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y))
    {r : ℝ} (hr : r ∈ Ioo 0 M.radius) :
    IsPeripheralLoopAround (range ι)ᶜ y
      (ι '' range fun t : ℝ => M.star q r (t * (M.prongs q * π))) := by
  classical
  set P := (M.prongs q : ℝ) * π with hP
  have hP0 : P ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (M.prongs_pos q).ne') Real.pi_ne_zero
  set F : ℂ → Sbar := fun w =>
    if w = 0 then y else ι (M.star q (r * ‖w‖) (P / (2 * π) * arg w)) with hF
  have hmem : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → r * ‖w‖ ∈ Ioo 0 M.radius := fun w hw hw1 =>
    ⟨mul_pos hr.1 (norm_pos_iff.2 hw), lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le hw1) hr.2⟩
  have hcont : ContinuousOn F (closedBall 0 1) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, show F 0 = y from if_pos rfl]
      refine (hlim.comp (Tendsto.prodMk (show Tendsto (fun w : ℂ => r * ‖w‖) _ (𝓝[>] 0) from ?_)
        (tendsto_top (f := fun w : ℂ => P / (2 * π) * arg w)))).congr' ?_
      · refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun v hv =>
          mul_pos hr.1 (norm_pos_iff.2 fun h => hv.2 h)⟩
        have h : Tendsto (fun w : ℂ => r * ‖w‖) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_norm_zero (E := ℂ)).const_mul r
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with v hv
        exact (if_neg fun h => hv.2 h).symm
    · -- a continuous branch of the angle
      obtain ⟨a, ha, hstar⟩ : ∃ a : ℂ → ℝ, ContinuousAt a w ∧ ∀ v, v ≠ 0 → ‖v‖ ≤ 1 →
          M.star q (r * ‖v‖) (P / (2 * π) * a v) = M.star q (r * ‖v‖) (P / (2 * π) * arg v) := by
        by_cases hs : w ∈ slitPlane
        · exact ⟨arg, continuousAt_arg hs, fun v _ _ => rfl⟩
        · refine ⟨fun v => arg (-v) + π, ?_, fun v hv hv1 => ?_⟩
          · refine (ContinuousAt.comp (g := arg) (continuousAt_arg ?_)
              continuous_neg.continuousAt).add continuousAt_const
            rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
            refine Or.inl ?_
            rcases hs.1.lt_or_eq with h | h
            · simpa using h
            · exact absurd (Complex.ext h hs.2) hw0
          · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
              (show ((arg (-v) + π : ℝ) : Real.Angle) = (arg v : Real.Angle) by
                rw [Real.Angle.coe_add, arg_neg_coe_angle hv, add_assoc,
                  Real.Angle.coe_pi_add_coe_pi, add_zero])
            refine ((M.star_eq_iff q q _ (hmem v hv hv1) _ (hmem v hv hv1) _ _).2
              ⟨rfl, rfl, -k, ?_⟩)
            change P / (2 * π) * arg v = P / (2 * π) * (arg (-v) + π) + ((-k : ℤ) : ℝ) * P
            have : arg v = arg (-v) + π - 2 * π * k := by linarith
            rw [this]
            push_cast
            field_simp
            ring
      have h1 : ContinuousWithinAt (fun v => ι (M.star q (r * ‖v‖) (P / (2 * π) * a v)))
          (closedBall 0 1) w := by
        have h2 : ContinuousAt (Function.uncurry (M.star q)) (r * ‖w‖, P / (2 * π) * a w) :=
          (M.continuousOn_star q).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            ⟨hmem w hw0 (by simpa using hw), mem_univ _⟩)
        refine (hι.continuous.continuousAt.comp ?_).continuousWithinAt
        exact ContinuousAt.comp (g := Function.uncurry (M.star q))
          (f := fun v => (r * ‖v‖, P / (2 * π) * a v)) h2
          ((continuousAt_const.mul continuous_norm.continuousAt).prodMk
            (continuousAt_const.mul ha))
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0), eventually_mem_nhdsWithin]
          with v hv hv1
        rw [hF]
        simp only [if_neg (show v ≠ 0 from hv), hstar v hv (by simpa using hv1)]
      · rw [hF]
        simp only [if_neg hw0, hstar w hw0 (by simpa using hw)]
  have hinj : InjOn F (closedBall 0 1) := by
    intro v hv w hw e
    rcases eq_or_ne v 0 with rfl | hv0 <;> rcases eq_or_ne w 0 with rfl | hw0
    · rfl
    · rw [hF] at e
      simp only [if_neg hw0] at e
      exact absurd ⟨_, e.symm⟩ hy
    · rw [hF] at e
      simp only [if_neg hv0] at e
      exact absurd ⟨_, e⟩ hy
    · rw [hF] at e
      simp only [if_neg hv0, if_neg hw0] at e
      obtain ⟨-, hn, k, hk⟩ := (M.star_eq_iff q q _ (hmem v hv0 (by simpa using hv)) _
        (hmem w hw0 (by simpa using hw)) _ _).1 (hι.injective e)
      have h1 : arg w = arg v + 2 * π * k := by
        have hk' : P / (2 * π) * arg w = P / (2 * π) * arg v + k * P := hk
        field_simp at hk'
        linarith
      have hk0 : k = 0 := by
        have := Real.pi_pos
        have hlt : |(k : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;>
            nlinarith [neg_pi_lt_arg v, arg_le_pi v, neg_pi_lt_arg w, arg_le_pi w]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      refine ext_norm_arg (mul_left_cancel₀ hr.1.ne' hn) ?_
      simp [h1, hk0]
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨hy, fun z => F z, ((continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
    fun a b h => Subtype.ext (hinj a.2 b.2 h)).isEmbedding, ?_,
    ⟨⟨0, by simp⟩, by simp, by simp [hF]⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨w, hw⟩, hw1, rfl⟩
      have hw1' : ‖w‖ = 1 := hw1
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1']; exact one_ne_zero)
      refine ⟨_, ⟨arg w / (2 * π), rfl⟩, ?_⟩
      simp only [hF, if_neg hw0, hw1', mul_one]
      rw [div_mul_eq_mul_div, mul_comm (arg w), ← div_mul_eq_mul_div]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      set w := exp (((2 * π * t : ℝ) : ℂ) * I) with hw
      have hw1 : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
      refine ⟨⟨w, by simp [hw1]⟩, hw1, ?_⟩
      simp only [hF, if_neg (norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)), hw1, mul_one]
      congr 1
      refine (M.star_eq_iff q q r hr r hr _ _).2
        ⟨rfl, rfl, toIocDiv Real.two_pi_pos (-π) (2 * π * t), ?_⟩
      rw [hw, arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
      change t * P = _ + _ * P
      have := Real.pi_ne_zero
      field_simp
      ring
  · rintro _ ⟨⟨⟨w, hw⟩, rfl⟩, hV⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [hF]
    · exact absurd ⟨_, (if_neg hw0).symm⟩ hV

/-- A whole turn around a puncture has infinite order. -/
theorem starDeck_zpow_eq_one [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hp : IsQuotientCoveringMap p G)
    (hS : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n = 1)) {q : M.Special}
    (hlim : ∃ y, y ∉ range ι ∧
      Tendsto (fun z : ℝ × ℝ => ι (M.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y))
    {m : ℤ} (hm : M.starDeck hp q ^ m = 1) : m = 0 := by
  obtain ⟨hT, hι, hfin, hcard⟩ := id hS
  have := hT.t2Space
  have : T2Space S := hι.isEmbedding.t2Space
  obtain ⟨y, hy, hlim⟩ := hlim
  have hn : 0 < n := by
    rw [← hcard]
    exact (Set.ncard_pos hfin).2 ⟨y, hy⟩
  have hr : M.radius / 2 ∈ Ioo 0 M.radius := ⟨by linarith [M.radius_pos], by linarith [M.radius_pos]⟩
  by_contra hm0
  have hne : M.starDeck hp q ≠ 1 := by
    intro h1
    set L : ℝ → X := fun t => M.starLift hp q (M.radius / 2, t * (M.prongs q * π)) with hL
    have hlift : IsDeckLift G p (range fun t : ℝ => M.star q (M.radius / 2) (t * (M.prongs q * π)))
        L (M.starDeck hp q) := by
      refine ⟨(M.starLift_spec hp q).1.comp_continuous (by fun_prop) fun t => ⟨hr, mem_univ _⟩,
        fun t => ?_, ?_, fun t t' h => ?_⟩
      · rw [hL]
        simp only [add_mul, one_mul]
        exact (M.starLift_spec hp q).2.2.1 _ hr _
      · exact congrArg range (funext fun t => M.map_starLift hp q hr _)
      · rw [hL] at h
        simp only [M.map_starLift hp q hr] at h
        obtain ⟨-, -, k, hk⟩ := (M.star_eq_iff q q _ hr _ hr _ _).1 h
        have hP : (M.prongs q : ℝ) * π ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.2 (M.prongs_pos q).ne') Real.pi_ne_zero
        exact ⟨k, mul_right_cancel₀ hP (by rw [hk]; ring)⟩
    exact hS.not_boundsDisk_of_ne_plane hgn
      (M.isPeripheralLoopAround_range_star hι.isEmbedding hy hlim hr) (hlift.boundsDisk hp h1)
  have := hS.isMulTorsionFree_deck hp
  exact not_isOfFinOrder_of_isMulTorsionFree hne (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm0, hm⟩)

end FlatModel

end Surface
