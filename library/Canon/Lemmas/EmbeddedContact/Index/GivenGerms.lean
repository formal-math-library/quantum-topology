/-
Functions without zeros on punctured Riemann surfaces, with given germs at the punctures.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.EmbeddedContact.Index.OrderLog
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Functions with given germs at the punctures

The orders at the punctures of a function without zeros on a punctured closed surface add up to
zero.  Conversely there are smooth such functions with any germs at the punctures whose orders do.

## Main definitions

* `EmbeddedContact.HasSmoothOrder G z n`: the function is smooth near `z` and outside it, and has
  there the order `n`.

## Main results

* `EmbeddedContact.exists_eventuallyEq_of_hasSmoothOrder`: germs of order zero.
* `EmbeddedContact.eventually_exists_dipole`: a function with a pole and a zero next to it.
* `EmbeddedContact.exists_eventuallyEq_of_sum_eq_zero`: any germs.
-/

open BorderedFloer.Strips.Adjunction FloerAnalysis.IND Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

/-- The inverse function has the opposite order. -/
theorem BorderedFloer.Strips.Adjunction.HasOrder.inv {G : ℂ → ℂ} {a : ℂ} {m : ℤ}
    (h : HasOrder G a m) : HasOrder (fun z => (G z)⁻¹) a (-m) := by
  obtain ⟨R, L, hL, he⟩ := h
  refine ⟨R, fun w => -L w, hL.neg, fun w hw => ⟨?_, ?_⟩⟩
  · exact (congrArg (·⁻¹) (he w hw).1).trans (Complex.exp_neg _).symm
  · simp only [(he w hw).2]
    push_cast
    ring

namespace EmbeddedContact

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {F G : D → ℂ} {z : D} {m n : ℤ}

/-- The function `G` on the surface is smooth near `z` and outside it, and has at `z` the order `n`
in the chart there. -/
def HasSmoothOrder (G : D → ℂ) (z : D) (n : ℤ) : Prop :=
  HasOrder (fun ζ => G ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) n ∧
    ∀ᶠ w in 𝓝[≠] z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G w

/-- Near the point and outside it the function has no zeros. -/
theorem HasSmoothOrder.eventually_ne_zero (h : HasSmoothOrder G z n) : ∀ᶠ w in 𝓝[≠] z, G w ≠ 0 := by
  filter_upwards [(tendsto_chartAt z).eventually h.1.eventually_ne_zero, nhdsWithin_le_nhds
    ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z))] with w h1 h2
  rwa [(chartAt ℂ z).left_inv h2] at h1

/-- Orders add in products. -/
theorem HasSmoothOrder.mul (h : HasSmoothOrder G z n) (h' : HasSmoothOrder F z m) :
    HasSmoothOrder (fun w => G w * F w) z (n + m) := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2] with w h1 h2
  exact (contDiff_mul (𝕜 := ℝ)).contMDiff.contMDiffAt.comp w (h1.prodMk_space h2)

/-- The inverse function has the opposite order. -/
theorem HasSmoothOrder.inv (h : HasSmoothOrder G z n) :
    HasSmoothOrder (fun w => (G w)⁻¹) z (-n) := by
  refine ⟨h.1.inv, ?_⟩
  filter_upwards [h.2, h.eventually_ne_zero] with w h1 h2
  exact (contDiffAt_inv ℝ h2).contMDiffAt.comp w h1

/-- The function one has order zero everywhere. -/
theorem hasSmoothOrder_one (z : D) : HasSmoothOrder (fun _ => 1) z 0 :=
  ⟨hasOrder_const one_ne_zero _, .of_forall fun _ => contMDiffAt_const⟩

/-- A power of the coordinate times a function without zeros has the exponent as its order. -/
theorem hasOrder_of_eq_zpow_mul (hF : ∀ᶠ w in 𝓝 z, ContinuousAt F w) (h0 : F z ≠ 0)
    (h : ∀ᶠ w in 𝓝[≠] z, G w = (chartAt ℂ z w - chartAt ℂ z z) ^ n * F w) :
    HasOrder (fun ζ => G ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) n := by
  have hz := mem_chart_source ℂ z
  have h1 := (chartAt ℂ z).continuousAt_symm ((chartAt ℂ z).map_source hz)
  rw [ContinuousAt, (chartAt ℂ z).left_inv hz] at h1
  have h2 : HasOrder (fun ζ => F ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) 0 := by
    refine hasOrder_zero_of_ne ?_ (by rwa [(chartAt ℂ z).left_inv hz])
    filter_upwards [h1.eventually hF, (chartAt ℂ z).open_target.mem_nhds
      ((chartAt ℂ z).map_source hz)] with ζ hζ hζt
    exact ContinuousAt.comp (g := F) hζ ((chartAt ℂ z).continuousAt_symm hζt)
  have h3 := (hasOrder_sub_zpow (chartAt ℂ z z) n).mul h2
  rw [add_zero] at h3
  refine h3.congr ?_
  filter_upwards [(tendsto_chartAt_symm z).eventually h, nhdsWithin_le_nhds
    ((chartAt ℂ z).open_target.mem_nhds ((chartAt ℂ z).map_source hz))] with ζ hζ hζt
  rw [hζ, (chartAt ℂ z).right_inv hζt]

/-- The powers of the coordinate have their exponents as orders. -/
theorem hasSmoothOrder_zpow [IsManifold 𝓘(ℝ, ℂ) ∞ D] (z : D) (n : ℤ) :
    HasSmoothOrder (fun w => (chartAt ℂ z w - chartAt ℂ z z) ^ n) z n := by
  have hz := mem_chart_source ℂ z
  refine ⟨hasOrder_of_eq_zpow_mul (F := fun _ => 1) (.of_forall fun _ => continuousAt_const)
    one_ne_zero (.of_forall fun w => (mul_one _).symm), ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ z).open_source.mem_nhds hz), self_mem_nhdsWithin]
    with w hw hwz
  have h1 : ContDiffAt ℂ ∞ (fun ζ => (ζ - chartAt ℂ z z) ^ n) (chartAt ℂ z w) :=
    ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 fun h =>
      hwz ((chartAt ℂ z).injOn hw hz h))).contDiffAt
  exact (h1.restrict_scalars ℝ).contMDiffAt.comp w
    ((contMDiffOn_chart w hw).contMDiffAt ((chartAt ℂ z).open_source.mem_nhds hw))

/-- A function of order zero has a smooth logarithm near the point and outside it. -/
theorem HasSmoothOrder.exists_exp [IsManifold 𝓘(ℝ, ℂ) ∞ D] (h : HasSmoothOrder G z 0) :
    ∃ L : D → ℂ, ∀ᶠ w in 𝓝[≠] z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧ Complex.exp (L w) = G w := by
  have hz := mem_chart_source ℂ z
  obtain ⟨g, hg, he⟩ := h.1.exists_exp
  have h1 : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ z z), ContDiffAt ℝ ∞ g ζ := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 he, (tendsto_chartAt_symm z).eventually
      h.2, nhdsWithin_le_nhds ((chartAt ℂ z).open_target.mem_nhds ((chartAt ℂ z).map_source hz)),
      self_mem_nhdsWithin] with ζ h1 h2 h3 h4
    refine Lasagna.contDiffAt_of_exp_eq (hg.continuousAt (isOpen_ne.mem_nhds h4))
      (contMDiffAt_iff_contDiffAt.1 (h2.comp ζ ((contMDiffOn_chart_symm ζ h3).contMDiffAt
        ((chartAt ℂ z).open_target.mem_nhds h3)))) ?_
    filter_upwards [h1] with ξ hξ
    simpa using hξ.symm
  refine ⟨fun w => g (chartAt ℂ z w), ?_⟩
  filter_upwards [(tendsto_chartAt z).eventually (h1.and he), nhdsWithin_le_nhds
    ((chartAt ℂ z).open_source.mem_nhds hz)] with w h2 h3
  refine ⟨h2.1.contMDiffAt.comp w ((contMDiffOn_chart w h3).contMDiffAt
    ((chartAt ℂ z).open_source.mem_nhds h3)), ?_⟩
  simpa [(chartAt ℂ z).left_inv h3] using h2.2.symm

variable [T2Space D] {B : Finset D} {q : D → D → ℂ}

/-- **Functions with given germs of order zero** at finitely many points, without zeros. -/
theorem exists_eventuallyEq_of_hasSmoothOrder [IsManifold 𝓘(ℝ, ℂ) ∞ D]
    (hq : ∀ t ∈ B, HasSmoothOrder (q t) t 0) :
    ∃ u : D → ℂ, (∀ z ∉ B, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u z) ∧ (∀ z, u z ≠ 0) ∧
      ∀ t ∈ B, ∀ᶠ z in 𝓝[≠] t, u z = q t z := by
  choose! L hL using fun t ht => (hq t ht).exists_exp
  have hβ (t) (ht : t ∈ B) : ∃ β : SmoothBumpFunction 𝓘(ℝ, ℂ) t, ∀ z ∈ tsupport β, z ≠ t →
      z ∉ B ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (L t) z := by
    have h1 := eventually_nhdsWithin_iff.1 ((B.finite_toSet.eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite t)).and ((hL t ht).mono fun z hz => hz.1))
    obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) t).mem_iff.1 h1
    exact ⟨β, hβ⟩
  choose β hβ using hβ
  refine ⟨fun z => Complex.exp (∑ t : B, β t t.2 z • L t z), fun z hz => ?_,
    fun z => Complex.exp_ne_zero _, fun t ht => ?_⟩
  · refine (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff.contMDiffAt.comp z
      (contMDiffAt_finsetSum fun t _ => ?_)
    by_cases h : z ∈ tsupport (β t t.2)
    · exact (β t t.2).contMDiff.contMDiffAt.smul (hβ t t.2 z h fun h => hz (h ▸ t.2)).2
    · refine contMDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
      exact (congrArg (· • _) hw).trans (zero_smul ℝ _)
  · have h1 : ∀ᶠ z in 𝓝 t, ∀ s : B, s ≠ ⟨t, ht⟩ → β s s.2 z = 0 := by
      refine eventually_all.2 fun s => ?_
      by_cases hs : s = ⟨t, ht⟩
      · exact .of_forall fun z h => absurd hs h
      · have h2 : t ∉ tsupport (β s s.2) := fun h =>
          (hβ s s.2 t h fun h => hs (Subtype.ext h.symm)).1 ht
        exact (notMem_tsupport_iff_eventuallyEq.1 h2).mono fun z hz _ => hz
    filter_upwards [hL t ht, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (β t ht).eventuallyEq_one]
      with z hz h2 h3
    rw [Fintype.sum_eq_single ⟨t, ht⟩ fun s hs => (congrArg (· • _) (h2 s hs)).trans
      (zero_smul ℝ _), ← hz.2]
    exact congrArg Complex.exp ((congrArg (· • L t z) h3).trans (one_smul ℝ _))

variable [IsManifold 𝓘(ℂ) ω D]

open Classical in
/-- **A function with a simple pole and a simple zero next to it**, and no others. -/
theorem eventually_exists_dipole (x : D) : ∀ᶠ y in 𝓝[≠] x, ∃ G : D → ℂ,
    ∀ z, HasSmoothOrder G z ((Pi.single y 1 - Pi.single x 1 : D → ℤ) z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := IsManifold.real_of_complex D
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨β⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, ℂ) x) := inferInstance
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hx),
    nhdsWithin_le_nhds ((φ.continuousAt hx).eventually (Metric.ball_mem_nhds _ β.rIn_pos))]
    with y hyx hys hy
  have hs (z) (hz : z ∈ φ.source) : φ.source ∈ 𝓝 z := φ.open_source.mem_nhds hz
  have hne (z) (hz : z ∈ φ.source) (h : z ≠ x) : φ z - φ x ≠ 0 :=
    sub_ne_zero.2 fun h' => h (φ.injOn hz hx h')
  let G (z : D) : ℂ := 1 - β z • ((φ y - φ x) / (φ z - φ x))
  have hG (z) (hz : z ∈ φ.source) (h : z ≠ x) (hβ : β z = 1) :
      G z = (φ z - φ y) / (φ z - φ x) := by
    simp only [G, hβ]
    rw [one_smul, one_sub_div (hne z hz h), sub_sub_sub_cancel_right]
  have hsmooth (z) (hz : z ≠ x) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G z := by
    by_cases h : z ∈ tsupport β
    · have hzs := β.tsupport_subset_chartAt_source h
      have h1 : ContDiffAt ℂ ∞ (fun w => (φ y - φ x) / (w - φ x)) (φ z) :=
        contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (hne z hzs hz)
      exact contMDiffAt_const.sub (β.contMDiff.contMDiffAt.smul ((h1.restrict_scalars ℝ).contMDiffAt
        |>.comp z ((contMDiffOn_chart z hzs).contMDiffAt (hs z hzs))))
    · refine contMDiffAt_const (c := (1 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
      simp [G, hw]
  refine ⟨G, fun z => ⟨?_, ((eventually_cofinite_ne x).filter_mono (nhdsNE_le_cofinite z)).mono
    hsmooth⟩⟩
  obtain rfl | hzx := eq_or_ne z x
  · rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hyx), zero_sub]
    refine hasOrder_of_eq_zpow_mul (G := G) (F := fun w => φ w - φ y) ?_
      (fun h => hne y hys hyx (by rw [← neg_sub, h, neg_zero])) ?_
    · filter_upwards [hs z hx] with w hw using (φ.continuousAt hw).sub continuousAt_const
    · filter_upwards [nhdsWithin_le_nhds β.eventuallyEq_one, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hs z hx)] with w h1 h2 h3
      rw [hG w h3 h2 h1, zpow_neg_one, div_eq_inv_mul]
  obtain rfl | hzy := eq_or_ne z y
  · rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hzx, sub_zero]
    have hz := mem_chart_source ℂ z
    have hO := (chartAt ℂ z).open_source.inter φ.open_source
    have hzm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) z
    have hxm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    refine hasOrder_of_eq_zpow_mul (G := G)
      (F := fun w => chartSlope (chartAt ℂ z) φ z w / (φ w - φ x)) ?_
      (div_ne_zero (chartSlope_ne_zero hzm hxm hz hys hz hys) (hne z hys hyx)) ?_
    · filter_upwards [hO.mem_nhds ⟨hz, hys⟩, isOpen_ne.mem_nhds hyx] with w hw hwx
      exact ContinuousAt.div (((continuousOn_chartSlope hzm hxm).continuousAt
        ((hO.prod hO).mem_nhds ⟨⟨hz, hys⟩, hw⟩)).comp (f := fun w => (z, w)) (by fun_prop))
        ((φ.continuousAt hw.2).sub continuousAt_const) (hne w hw.2 hwx)
    · filter_upwards [nhdsWithin_le_nhds (β.eventuallyEq_one_of_dist_lt hys hy), nhdsWithin_le_nhds
        (hO.mem_nhds ⟨hz, hys⟩), nhdsWithin_le_nhds (isOpen_ne.mem_nhds hyx)] with w h1 h2 h3
      rw [hG w h2.2 h3 h1, zpow_one, sub_eq_chartSlope_mul hz h2.1]
      ring
  · rw [Pi.sub_apply, Pi.single_eq_of_ne hzy, Pi.single_eq_of_ne hzx, sub_zero]
    refine hasOrder_of_eq_zpow_mul (F := G) ?_ ?_ (.of_forall fun w => by simp)
    · filter_upwards [isOpen_ne.mem_nhds hzx] with w hw using (hsmooth w hw).continuousAt
    by_cases hz : z ∈ φ.source ∧ ‖φ z - φ x‖ ≤ β.rIn
    · rw [hG z hz.1 hzx (β.one_of_dist_le hz.1 ((dist_eq_norm _ _).trans_le hz.2))]
      exact div_ne_zero (sub_ne_zero.2 fun h => hzy (φ.injOn hz.1 hys h)) (hne z hz.1 hzx)
    · have h1 : ‖β z • ((φ y - φ x) / (φ z - φ x))‖ < 1 := by
        by_cases hzs : z ∈ φ.source
        · have h2 : ‖φ y - φ x‖ < ‖φ z - φ x‖ :=
            (mem_ball_iff_norm.1 hy).trans (not_le.1 fun h => hz ⟨hzs, h⟩)
          rw [norm_smul, norm_div, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
          exact mul_lt_one_of_nonneg_of_lt_one_right β.le_one (by positivity)
            ((div_lt_one (norm_pos_iff.2 (hne z hzs hzx))).2 h2)
        · rw [show β z = 0 from Function.notMem_support.1 fun h => hzs (β.support_subset_source h),
            zero_smul, norm_zero]
          exact one_pos
      exact fun h => h1.ne (by rw [← sub_eq_zero.1 h, norm_one])

/-- **Functions with given germs** at finitely many points of a closed surface, smooth and without
zeros elsewhere: the orders of the germs add up to zero. -/
theorem exists_eventuallyEq_of_sum_eq_zero [CompactSpace D] [PreconnectedSpace D] {m : D → ℤ}
    (hq : ∀ t ∈ B, HasSmoothOrder (q t) t (m t)) (h0 : ∑ t ∈ B, m t = 0) :
    ∃ u : D → ℂ, (∀ z ∉ B, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u z ∧ u z ≠ 0) ∧
      ∀ t ∈ B, ∀ᶠ z in 𝓝[≠] t, u z = q t z := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := IsManifold.real_of_complex D
  let Γ : AddSubgroup (D → ℤ) :=
    { carrier := {m | ∃ G : D → ℂ, ∀ z, HasSmoothOrder G z (m z)}
      zero_mem' := ⟨fun _ => 1, hasSmoothOrder_one⟩
      add_mem' := fun ⟨G, hG⟩ ⟨F, hF⟩ => ⟨fun z => G z * F z, fun z => (hG z).mul (hF z)⟩
      neg_mem' := fun ⟨G, hG⟩ => ⟨fun z => (G z)⁻¹, fun z => (hG z).inv⟩ }
  have hΓ (x y : D) : Pi.single x 1 - Pi.single y 1 ∈ Γ := by
    refine QuotientAddGroup.eq_iff_sub_mem.1 (IsLocallyConstant.apply_eq_of_preconnectedSpace
      (f := fun x => (↑(Pi.single x 1 : D → ℤ) : (D → ℤ) ⧸ Γ))
      ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_) x y)
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_exists_dipole x)] with y hy
    obtain rfl | h := eq_or_ne y x
    exacts [rfl, QuotientAddGroup.eq_iff_sub_mem.2 (hy h)]
  obtain rfl | ⟨p, hp⟩ := B.eq_empty_or_nonempty
  · exact ⟨fun _ => 1, fun z _ => ⟨contMDiffAt_const, one_ne_zero⟩, by simp⟩
  obtain ⟨G, hG⟩ : ∑ t ∈ B, m t • (Pi.single t 1 - Pi.single p 1) ∈ Γ :=
    sum_mem fun t _ => zsmul_mem (hΓ t p) _
  have hM (z : D) : (∑ t ∈ B, m t • (Pi.single t 1 - Pi.single p 1 : D → ℤ)) z =
      if z ∈ B then m z else 0 := by
    simp [Finset.sum_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, h0]
  have hS : {z | ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G z ∧ G z ≠ 0}ᶜ.Finite := by
    refine cofinite_le_codiscrete (mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun z _ => ?_)
    filter_upwards [(hG z).2, (hG z).eventually_ne_zero] with w h1 h2 using .inl ⟨h1, h2⟩
  let C := hS.toFinset ∪ B
  have hC (z) : ∀ᶠ w in 𝓝[≠] z, w ∉ C :=
    C.finite_toSet.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)
  let r (t z : D) : ℂ := if t ∈ B then q t z else 1
  have hr (t : D) : HasSmoothOrder (fun z => r t z * (G z)⁻¹) t 0 := by
    have h1 := hG t
    rw [hM] at h1
    by_cases ht : t ∈ B
    · simpa [r, ht] using (hq t ht).mul h1.inv
    · simpa [r, ht] using (hasSmoothOrder_one t).mul h1.inv
  obtain ⟨u, hu, hu0, huC⟩ := exists_eventuallyEq_of_hasSmoothOrder (B := C) fun t _ => hr t
  have hur (t) (ht : t ∈ C) : ∀ᶠ z in 𝓝[≠] t, (if z ∈ C then 1 else G z * u z) = r t z := by
    filter_upwards [hC t, huC t ht, (hG t).eventually_ne_zero] with z h1 h2 h3
    rw [if_neg h1, h2, mul_comm, inv_mul_cancel_right₀ h3]
  refine ⟨fun z => if z ∈ C then 1 else G z * u z, fun z hz => ?_, fun t ht => ?_⟩
  · by_cases hzC : z ∈ C
    · refine ⟨contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => 1) ?_, by simp [hzC]⟩
      filter_upwards [eventually_nhdsWithin_iff.1 (hur z hzC)] with w hw
      obtain rfl | h := eq_or_ne w z
      exacts [if_pos hzC, (hw h).trans (if_neg hz)]
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G z ∧ G z ≠ 0 :=
        not_not.1 fun h => hzC (Finset.mem_union_left _ (hS.mem_toFinset.2 h))
      refine ⟨((contDiff_mul (𝕜 := ℝ)).contMDiff.contMDiffAt.comp z
        (h1.1.prodMk_space (hu z hzC))).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [C.finite_toSet.isClosed.isOpen_compl.mem_nhds hzC] with w hw using if_neg hw
      · simpa [hzC] using ⟨h1.2, hu0 z⟩
  · exact (hur t (Finset.mem_union_right _ ht)).mono fun z hz => hz.trans (by simp [r, ht])

end EmbeddedContact
