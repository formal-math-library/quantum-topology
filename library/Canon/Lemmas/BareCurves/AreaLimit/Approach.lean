/-
Maps that tend to a map off finitely many points.
-/
import Canon.Lemmas.BareCurves.AreaDecay
import Canon.Lemmas.BareCurves.AreaLimit.Local
import Canon.Lemmas.BareCurves.LimitClass

/-!
# Maps that tend to a map off finitely many points

## Main definition

* `BareCurves.IsApproach`: maps that tend to a map off finitely many points.

## Main results

* `BareCurves.IsApproach.exists_forall_measure_le`: the area off the embedded part is small.
* `BareCurves.IsApproach.exists_eventually_measure_le`: the area is bounded.
-/

open Filter Function Manifold MeasureTheory Module Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {w : X → V} {C r : ℝ}
  {u : BareMap L} {P : Finset u.carrier} {F : Filter (Σ v : BareMap L, u.carrier → v.carrier)}

/-- The maps in the filter `F` tend to `u` off `P`, and near the values of `u` the symplectic form
has primitives, on balls of one size. -/
structure IsApproach (σ : SymplecticForm 𝓘(ℝ, E) X) (w : X → V) (C r : ℝ) (u : BareMap L)
    (P : Finset u.carrier) (F : Filter (Σ v : BareMap L, u.carrier → v.carrier)) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w
  nonneg : 0 ≤ C
  pos : 0 < r
  le_approach : F ≤ u.exactApproach P
  hasPrimitiveNear : ∀ p, HasPrimitiveNear σ L w C r (u.toFun p)

namespace IsApproach

variable (hF : IsApproach σ w C r u P F)
include hF

/-- The maps are close to `u` off small neighbourhoods of `P`. -/
theorem eventually_isCloseOff {W : Set u.carrier} (hW : IsOpen W) (hP : ↑P ⊆ W) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in F, BareMap.IsExactOff W {x | ‖w x.2 - w (u.toFun x.1)‖ < ε} q.2 :=
  BareCurves.eventually_isCloseOff (l := F) (u := fun q => q.1) (ψ := fun q => q.2)
    (show Tendsto (fun q : Σ v : BareMap L, u.carrier → v.carrier => q) F _ from hF.le_approach)
    hW hP
    (isOpen_lt ((hF.contMDiff.continuous.comp continuous_snd).sub (hF.contMDiff.continuous.comp
      (u.continuous_toFun.comp continuous_fst))).norm continuous_const) fun p => by simpa using hε

/-- Near each point off `P` the surface is embedded in the domains of the maps. -/
theorem exists_isPartOf {p : u.carrier} (hp : p ∉ P) :
    ∃ N : Opens u.carrier, p ∈ N ∧ (↑N ⊆ (↑P : Set u.carrier)ᶜ) ∧ ∀ ε > 0, ∀ᶠ q in F,
      IsPartOf N q.1 {y | ‖w y - w (u.toFun p)‖ < r} q.2 ∧
        ∀ x ∈ N, ‖w (q.1.toFun (q.2 x)) - w (u.toFun x)‖ < ε := by
  obtain ⟨W, Q, hW, hQ, hPW, hpQ, hWQ⟩ := SeparatedNhds.of_isCompact_isCompact
    P.finite_toSet.isCompact (isCompact_singleton (x := p)) (by simpa using hp)
  have hf := hF.contMDiff.continuous.comp u.continuous_toFun
  have hr := hF.pos
  let N : Opens u.carrier := ⟨Q ∩ {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r / 2},
    hQ.inter (isOpen_lt (hf.sub continuous_const).norm continuous_const)⟩
  have hN : ∀ x ∈ N, x ∉ W := fun x hx h => disjoint_left.1 hWQ h hx.1
  refine ⟨N, ⟨hpQ rfl, by simpa using hr⟩, fun x hx h => hN x hx (hPW h), fun ε hε => ?_⟩
  filter_upwards [hF.eventually_isCloseOff hW hPW (ε := min ε (r / 2)) (by positivity)] with q hq
  obtain ⟨⟨O, hO, hψ, hh⟩, h1, -⟩ := hq
  have hNO : N ≤ O := fun x hx => hO (hN x hx)
  have h2 : ∀ x ∈ N, ‖w (q.1.toFun (q.2 x)) - w (u.toFun x)‖ < min ε (r / 2) := fun x hx =>
    h1 x (hN x hx)
  refine ⟨⟨hψ.comp (Opens.isOpenEmbedding_of_le hNO), isHolomorphic_of_le hNO hh, fun x hx => ?_⟩,
    fun x hx => (h2 x hx).trans_le (min_le_left _ _)⟩
  have h3 := (h2 x hx).trans_le (min_le_right _ _)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (w (q.1.toFun (q.2 x))) (w (u.toFun x))
    (w (u.toFun p))
  exact h4.trans_lt (by linarith [show ‖w (u.toFun x) - w (u.toFun p)‖ < r / 2 from hx.2])

variable [FiniteDimensional ℝ V] (ht : ∀ᶠ q in F, IsTameMap σ q.1 w C)
include ht

/-- **No area is lost**: the area off the embedded part is small compared with the whole area. -/
theorem exists_forall_measure_le {ε : ℝ} (hε : 0 < ε) : ∃ W : Set u.carrier, IsOpen W ∧ ↑P ⊆ W ∧
    ∀ᶠ q in F, ∀ μ, IsAreaMeasure q.1 σ μ → μ.real (q.2 '' Wᶜ)ᶜ ≤ ε * μ.real univ := by
  obtain ⟨θ, ⟨hθ, hθ1⟩, hθV⟩ := exists_forall_measure_ball_le_pow E X V hF.nonneg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.card * θ ^ n ≤ ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (y := θ) (x := ε / (P.card + 1)) (by positivity) hθ1
    rw [lt_div_iff₀ (by positivity)] at hn
    exact ⟨n, by linarith [pow_pos hθ n]⟩
  have hr := hF.pos
  have hf := hF.contMDiff.continuous.comp u.continuous_toFun
  obtain ⟨s, hs⟩ : ∃ s, s = r / 8 ^ n := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ by positivity
  let W : Set u.carrier := ⋃ p ∈ P, {x | ‖w (u.toFun x) - w (u.toFun p)‖ < s / 2}
  have hW : IsOpen W := isOpen_biUnion fun p _ =>
    isOpen_lt (hf.sub continuous_const).norm continuous_const
  have hPW : ↑P ⊆ W := fun p hp => mem_iUnion₂.2 ⟨p, hp, by simpa using hs0⟩
  refine ⟨W, hW, hPW, ?_⟩
  filter_upwards [ht, hF.eventually_isCloseOff hW hPW (half_pos hs0)] with q hq
    hq' μ hμ
  have := hμ.1
  have h1 : (q.2 '' Wᶜ)ᶜ ⊆ ⋃ p ∈ P, {x | ‖w (q.1.toFun x) - w (u.toFun p)‖ < s} := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hq'.2.2 x hx
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    have h2 : ‖w (q.1.toFun x) - w (u.toFun y)‖ < s / 2 := hyx
    have h3 : ‖w (u.toFun y) - w (u.toFun p)‖ < s / 2 := hyp
    exact mem_iUnion₂.2 ⟨p, hp, (norm_sub_le_norm_sub_add_norm_sub _ (w (u.toFun y)) _).trans_lt
      (by linarith)⟩
  calc _ ≤ ∑ p ∈ P, μ.real {x | ‖w (q.1.toFun x) - w (u.toFun p)‖ < s} :=
        (measureReal_mono h1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ p ∈ P, θ ^ n * μ.real univ := Finset.sum_le_sum fun p _ => hs ▸
        hθV σ L w q.1 μ r (u.toFun p) n hF.contMDiff hq hμ hr (hF.hasPrimitiveNear p)
    _ = P.card * θ ^ n * μ.real univ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn measureReal_nonneg

omit [FiniteDimensional ℝ V] in
/-- The area near a point off `P` is small compared with the whole area, up to a constant. -/
theorem exists_nhds_measure_image_le {p : u.carrier} (hp : p ∉ P) : ∃ D ∈ 𝓝 p, ∃ c, 0 ≤ c ∧
    ∀ᶠ q in F, ∀ μ, IsAreaMeasure q.1 σ μ → ∀ δ > 0,
      μ.real (q.2 '' D) ≤ c * (1 / δ + δ * μ.real univ) := by
  obtain ⟨N, hpN, -, hN⟩ := hF.exists_isPartOf hp
  obtain ⟨κ, hκ⟩ := (hF.hasPrimitiveNear p).exists_isPrimitiveOn
  set z₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 (isOpen_chartPart p N.isOpen) z₀
    (mem_chartPart_self hpN)
  let h : ContDiffBump z₀ := ⟨ρ / 5, ρ / 4, by positivity, by linarith⟩
  let χ : ContDiffBump z₀ := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  have hs : tsupport h ⊆ Metric.closedBall z₀ (ρ / 4) := h.tsupport_eq.subset
  have hh : tsupport h ⊆ chartPart p N :=
    hs.trans ((Metric.closedBall_subset_ball (by linarith)).trans hρN)
  have hχ : tsupport χ ⊆ chartPart p N := χ.tsupport_eq.subset.trans
    ((Metric.closedBall_subset_ball (show ρ / 2 < ρ by linarith)).trans hρN)
  obtain ⟨M, hM0, hM⟩ := exists_forall_abs_fderiv_le (h.contDiff (n := 2)) h.hasCompactSupport
  have hr := hF.pos
  have hC := hF.nonneg
  set R := ‖w (u.toFun p)‖ + r + (‖κ (u.toFun p)‖ + C * r)
  have hR0 : 0 ≤ R := by positivity
  have hR : ∀ y ∈ {y | ‖w y - w (u.toFun p)‖ < r}, ‖w y‖ ≤ R ∧ ‖κ y‖ ≤ R := fun y hy => by
    have hy' : ‖w y - w (u.toFun p)‖ < r := hy
    have h1 := norm_le_norm_add_norm_sub' (w y) (w (u.toFun p))
    have h2 := norm_le_norm_add_norm_sub' (κ y) (κ (u.toFun p))
    have h3 := (hκ.norm_sub_le y hy (u.toFun p) (by simpa using hr)).trans
      (mul_le_mul_of_nonneg_left hy'.le hC)
    have h4 : 0 ≤ C * r := by positivity
    exact ⟨by linarith [norm_nonneg (κ (u.toFun p))], by linarith [norm_nonneg (w (u.toFun p))]⟩
  refine ⟨{x | chartFunction p h x = 1}, ?_, M * R * (4 * planeBasis.addHaar.real
    (tsupport h ∩ {z | 0 < z 0}) + 2 * C), by positivity, ?_⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) p, continuousAt_extChartAt (I := 𝓡∂ 2) p
      (Metric.closedBall_mem_nhds z₀ (by positivity : 0 < ρ / 5))] with x hx hx'
    exact (indicator_of_mem hx _).trans (h.one_of_mem_closedBall hx')
  filter_upwards [ht, hN 1 one_pos] with q hq hq' μ hμ δ hδ
  have := hμ.1
  have h1 := hq'.1.abs_integral_le hpN hq.contMDiff hμ hF.contMDiff hκ (h.contDiff (n := 2))
    h.hasCompactSupport hh hM0 hR0 hδ hM hR (hq.hasEnergyLe hC hq'.1 hpN hμ hF.contMDiff hκ
      (χ.contDiff (n := 2)) χ.hasCompactSupport hχ (fun z => ⟨χ.nonneg, χ.le_one⟩)
      (isClosed_tsupport h) fun z hz => χ.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (by show ρ / 4 ≤ ρ / 3; linarith) (hs hz)))
  have hk := continuous_pushed hq'.1.isOpenEmbedding (continuous_chartFunction h.continuous
    h.hasCompactSupport hh) (tsupport_chartFunction_subset h.hasCompactSupport hh)
  have hk0 := pushed_mem (ψ := q.2) (s := Ici (0 : ℝ)) (by simp)
    (chartFunction_mem (h := h) (p := p) (by simp) fun z => h.nonneg)
  have h2 : q.2 '' {x | chartFunction p h x = 1} ⊆ {x | 1 ≤ pushed q.2 (chartFunction p h) x} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : chartFunction p h x = 1 := hx
    have hN := (subset_tsupport _).trans (tsupport_chartFunction_subset h.hasCompactSupport hh)
    exact (hx'.symm.trans (pushed_apply hq'.1.injOn hN (hN (by
      rw [mem_support, hx']
      exact one_ne_zero))).symm).le
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (.of_forall hk0)
    (hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) 1
  rw [one_mul] at h3
  refine (measureReal_mono h2).trans (h3.trans ((le_abs_self _).trans (h1.trans ?_)))
  rw [mul_assoc (M * R)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : 0 ≤ planeBasis.addHaar.real (tsupport h ∩ {z | 0 < z 0}) := measureReal_nonneg
  have h6 : 0 ≤ δ * μ.real univ := mul_nonneg hδ.le measureReal_nonneg
  have h7 : 0 ≤ 1 / δ := by positivity
  have h8 : 4 / δ = 4 * (1 / δ) := by ring
  rw [h8]
  nlinarith [mul_nonneg h4 h6, mul_nonneg hC h7]

/-- **The area is bounded.** -/
theorem exists_eventually_measure_le : ∃ A, 0 ≤ A ∧
    ∀ᶠ q in F, ∀ μ, IsAreaMeasure q.1 σ μ → μ.real univ ≤ A := by
  obtain ⟨W, hW, hPW, hWF⟩ := hF.exists_forall_measure_le ht one_half_pos
  let p : Set u.carrier → Prop := fun D => ∃ c, 0 ≤ c ∧ ∀ᶠ q in F, ∀ μ : Measure q.1.carrier,
    IsAreaMeasure q.1 σ μ → ∀ δ > 0, μ.real (q.2 '' D) ≤ c * (1 / δ + δ * μ.real univ)
  obtain ⟨c, hc, hcF⟩ : p Wᶜ := by
    refine hW.isClosed_compl.isCompact.induction_on (p := p)
      ⟨0, le_rfl, by simp⟩ (fun D D' hD ⟨c, hc, h⟩ => ⟨c, hc, h.mono fun q hq μ hμ δ hδ => ?_⟩)
      (fun D D' ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => ⟨c + c', by positivity, ?_⟩) fun p hp => ?_
    · have := hμ.1
      exact (measureReal_mono (image_mono hD)).trans (hq μ hμ δ hδ)
    · filter_upwards [h, h'] with q hq hq' μ hμ δ hδ
      rw [image_union, add_mul]
      exact (measureReal_union_le _ _).trans (add_le_add (hq μ hμ δ hδ) (hq' μ hμ δ hδ))
    · obtain ⟨D, hD, h⟩ := hF.exists_nhds_measure_image_le ht fun h => hp (hPW h)
      exact ⟨D, mem_nhdsWithin_of_mem_nhds hD, h⟩
  refine ⟨16 * c * (c + 1), by positivity, ?_⟩
  filter_upwards [hWF, hcF] with q hq hq' μ hμ
  have := hμ.1
  have h1 := hq' μ hμ (1 / (4 * (c + 1))) (by positivity)
  have h2 : μ.real univ ≤ μ.real (q.2 '' Wᶜ) + μ.real (q.2 '' Wᶜ)ᶜ := by
    rw [← union_compl_self (q.2 '' Wᶜ)]
    exact measureReal_union_le _ _
  have h3 : c * (1 / (4 * (c + 1)) * μ.real univ) ≤ 1 / 4 * μ.real univ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [one_div_one_div, mul_add] at h1
  linarith [hq μ hμ]

end IsApproach

end BareCurves
