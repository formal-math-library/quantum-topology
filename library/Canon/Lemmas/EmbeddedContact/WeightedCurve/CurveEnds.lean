/-
The length of a holomorphic curve near its ends.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveStokes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.EndLength
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints

/-!
# The length of a holomorphic curve near its ends

The part of a holomorphic curve at large heights lies in small discs about the punctures. There the
area `ds ∧ α` tends to the periods of the closed orbits.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_end_disc`: discs about the punctures.
* `EmbeddedContact.IsChartPartition.tendsto_pieceIntegral_end`: the area of the part at large
  heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

omit [T2Space M] in
/-- **A disc about a puncture**, as small as we like. -/
theorem Parametrisation.IsTamedCurve.exists_end_disc (hu : u.IsTamedCurve α X) {z : u.Domain}
    {σ : ℤˣ} {C : Set M} {k : ℕ} (he : u.IsEnd α z σ C k) {W : Set u.Domain} (hW : W ∈ 𝓝 z)
    (hWi : W \ {z} ⊆ u.interior) : ∃ δ : ℝ, 0 < δ ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, chartAt ℂ z z + δ * ζ ∈ (chartAt ℂ z).target ∧
        (chartAt ℂ z).symm (chartAt ℂ z z + δ * ζ) ∈ W) ∧
      IsHolomorphicMap X (ball 0 1 \ {0})
        (fun ζ => u.map ((chartAt ℂ z).symm (chartAt ℂ z z + δ * ζ))) ∧
      (planeMap {0} fun ζ => u.map ((chartAt ℂ z).symm (chartAt ℂ z z + δ * ζ))).IsEnd α
        (0 : ℂ) σ C k := by
  have := hu.2.1
  set e := chartAt ℂ z
  have h1 : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e z) := by
    refine inter_mem (e.open_target.mem_nhds (mem_chart_target ℂ z)) ?_
    have h2 := e.continuousAt_symm (mem_chart_target ℂ z)
    rw [ContinuousAt, e.left_inv (mem_chart_source ℂ z)] at h2
    exact h2 hW
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : e z + δ * ζ ∈ ball (e z) δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hζ)
  refine ⟨δ, hδ, fun ζ hζ => h2 (h3 ζ hζ), ?_, ?_⟩
  · refine (hu.isHolomorphicMap_chart z).comp_add_mul (e.isOpen_inter_preimage_symm
      u.isOpen_interior) fun ζ hζ => ⟨(h2 (h3 ζ hζ.1)).1, hWi ⟨(h2 (h3 ζ hζ.1)).2, fun h => ?_⟩⟩
    have h4 := e.right_inv (h2 (h3 ζ hζ.1)).1
    rw [mem_singleton_iff.1 h] at h4
    exact hζ.2 (by simpa [hδ.ne'] using h4)
  · obtain ⟨hk, γ, T, c, hγ, hC, h4, h5⟩ := he
    have h6 : Tendsto (fun r : ℝ => δ * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul δ).tendsto' 0 0 (mul_zero δ)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun r hr => mul_pos hδ hr⟩
    have h7 (r t : ℝ) : u.map (u.endPoint z σ (δ * r, t)) =
        (planeMap {0} fun ζ => u.map (e.symm (e z + δ * ζ))).map
          ((planeMap {0} fun ζ => u.map (e.symm (e z + δ * ζ))).endPoint (0 : ℂ) σ (r, t)) := by
      change u.map (e.symm _) = u.map (e.symm (e z + δ * (0 + _)))
      congr 3
      push_cast
      ring
    refine ⟨hk, γ, T, c, hγ, hC, ?_, fun N hN => ?_⟩
    · refine (h4.comp (h6.prodMap tendsto_id)).congr fun q => ?_
      exact congrArg (fun p : ℝ × M => ((σ : ℤ) : ℝ) * p.1) (h7 q.1 q.2)
    · filter_upwards [h6.eventually (h5 N hN)] with r hr t
      exact h7 r t ▸ hr t

namespace IsChartPartition

variable {N : ℕ} {b : Fin N → u.Domain} {A : Fin N → Set u.Domain} (hA : IsChartPartition b A)
include hA

/-- **The length of a holomorphic curve near its ends.** -/
theorem tendsto_pieceIntegral_end [CompactSpace M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {p m : Set M →₀ ℕ}
    (he : u.HasEnds α p m) (σ : ℤˣ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ' : HasCompactSupport ρ) :
    let φ j := u.map ∘ (chartAt ℂ (b j)).symm
    let A' j := chartAt ℂ (b j) '' (A j \ u.punctures)
    Tendsto (fun R => pieceIntegral 1 A' φ
      (tamingDensity α (fun x => ρ ((σ : ℤ) * x.1 - R)) 0)) atTop
        (𝓝 (action α (if σ = 1 then p else m) * ∫ s, ρ s)) := by
  classical
  intro φ A'
  obtain ⟨h1, h2, -, h4, hum, -⟩ := id hu
  obtain ⟨s, C, k, hs, rfl, rfl⟩ := he
  let e (τ : ℤˣ) : Set M →₀ ℕ := ∑ z ∈ u.punctures with s z = τ, Finsupp.single (C z) (k z)
  have hlim : action α (if σ = 1 then e 1 else e (-1)) =
      ∑ z ∈ u.punctures with s z = σ, action α (Finsupp.single (C z) (k z)) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [if_pos rfl, action_sum]
    · rw [if_neg (by decide), action_sum]
  -- disjoint discs about the punctures
  obtain ⟨D, hD, hDd⟩ := u.punctures.finite_toSet.t2_separation
  let W (z : u.Domain) : Set u.Domain := D z ∩ {w | w ≠ z → 0 < ((s z : ℤ) : ℝ) * (u.map w).1}
  have hW (z : u.Domain) (hz : z ∈ u.punctures) : W z ∈ 𝓝 z :=
    inter_mem ((hD z).2.mem_nhds (hD z).1) ((hs z hz).eventually_height 0)
  have hWi (z : u.Domain) (hz : z ∈ u.punctures) : W z \ {z} ⊆ u.interior := fun w hw hwP =>
    disjoint_left.1 (hDd hz hwP fun h => hw.2 h.symm) hw.1.1 (hD w).1
  have h5 (z : u.Domain) (hz : z ∈ u.punctures) := hu.exists_end_disc (hs z hz) (hW z hz) (hWi z hz)
  choose! δ hδ hδW hδX hδe using h5
  let q (z : u.Domain) (ζ : ℂ) : u.Domain := (chartAt ℂ z).symm (chartAt ℂ z z + δ z * ζ)
  let U : Set ℂ := ball 0 (1 / 2) \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hU1 : U ⊆ ball 0 1 := sdiff_subset.trans (ball_subset_ball (by norm_num))
  have hqC (z : u.Domain) (hz : z ∈ u.punctures) :
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (q z) (ball 0 1) :=
    (contMDiffOn_chart_symm (x := z)).comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn
      fun ζ hζ => (hδW z hz ζ hζ).1
  have hqR (z : u.Domain) (hz : z ∈ u.punctures) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (q z) (ball 0 1) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z)).comp
      (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun ζ hζ => (hδW z hz ζ hζ).1
  have hqe (z : u.Domain) (hz : z ∈ u.punctures) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      chartAt ℂ z (q z ζ) = chartAt ℂ z z + δ z * ζ := (chartAt ℂ z).right_inv (hδW z hz ζ hζ).1
  have hqi (z : u.Domain) (hz : z ∈ u.punctures) : InjOn (q z) (ball 0 1) := fun ζ hζ ζ' hζ' h => by
    have h6 := congrArg (chartAt ℂ z) h
    rw [hqe z hz ζ hζ, hqe z hz ζ' hζ', add_right_inj] at h6
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hδ z hz).ne') h6
  have hq0 (z : u.Domain) : q z 0 = z := by
    simp only [q, mul_zero, add_zero, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
  have hqU (z : u.Domain) (hz : z ∈ u.punctures) (ζ : ℂ) (hζ : ζ ∈ U) :
      q z ζ ∈ D z ∧ q z ζ ∈ u.interior ∧ 0 < ((s z : ℤ) : ℝ) * (u.map (q z ζ)).1 := by
    have h6 : q z ζ ≠ z := fun h => hζ.2 (hqi z hz (hU1 hζ) (mem_ball_self one_pos)
      (h.trans (hq0 z).symm))
    have h7 := (hδW z hz ζ (hU1 hζ)).2
    exact ⟨h7.1, hWi z hz ⟨h7, h6⟩, h7.2 h6⟩
  -- heights are bounded off the discs
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ w ∈ u.interior, R₀ < |(u.map w).1| →
      ∃ z ∈ u.punctures, w ∈ q z '' U := by
    have h6 (z : u.Domain) (hz : z ∈ u.punctures) : q z '' ball 0 (1 / 2) ∈ 𝓝 z := by
      have h7 := (chartAt ℂ z).continuousAt (mem_chart_source ℂ z)
      filter_upwards [h7 (ball_mem_nhds _ (half_pos (hδ z hz))),
        (chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)] with w hw hws
      have h8 : chartAt ℂ z z + δ z * ((chartAt ℂ z w - chartAt ℂ z z) / δ z) = chartAt ℂ z w := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hδ z hz).ne'), add_sub_cancel]
      refine ⟨(chartAt ℂ z w - chartAt ℂ z z) / δ z, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hδ z hz).le,
          div_lt_iff₀ (hδ z hz), one_div, ← div_eq_inv_mul]
        exact mem_ball_iff_norm.1 hw
      · change (chartAt ℂ z).symm _ = w
        rw [h8, (chartAt ℂ z).left_inv hws]
    have h7 : IsCompact (⋃ z ∈ u.punctures, _root_.interior (q z '' ball 0 (1 / 2)))ᶜ :=
      (isOpen_biUnion fun z _ => isOpen_interior).isClosed_compl.isCompact
    obtain ⟨R₀, h8⟩ := h7.exists_bound_of_continuousOn (f := fun w => (u.map w).1)
      (hum.continuousOn.fst.mono fun w hw hwP => hw (mem_biUnion hwP
        (mem_interior_iff_mem_nhds.2 (h6 w hwP))))
    refine ⟨R₀, fun w hw hwR => ?_⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (not_not.1 fun h => hwR.not_ge (h8 w h))
    obtain ⟨ζ, hζ, rfl⟩ := interior_subset hwz
    exact ⟨z, hz, ζ, ⟨hζ, fun h => hw (by rw [mem_singleton_iff.1 h, hq0]; exact hz)⟩, rfl⟩
  obtain ⟨B, hB⟩ := hρ'.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  -- the integral far up
  have h6 (R : ℝ) (hR : max R₀ 0 + B < R) :
      pieceIntegral 1 A' φ (tamingDensity α (fun x => ρ ((σ : ℤ) * x.1 - R)) 0) =
        ∑ z ∈ u.punctures with s z = σ, ∫ ζ in ball 0 (1 / 2),
          tamingDensity α (fun x => ρ ((σ : ℤ) * x.1 - R)) 0 (u.map ∘ q z) ζ := by
    set g : ℝ × M → ℝ := fun x => ρ ((σ : ℤ) * x.1 - R)
    have hg : Continuous g := by fun_prop
    have hgB (x : ℝ × M) (hx : g x ≠ 0) : |((σ : ℤ) : ℝ) * x.1 - R| ≤ B :=
      hB _ (subset_tsupport _ hx)
    have hσ (t : ℝ) : |((σ : ℤ) : ℝ) * t| = |t| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hg0 (x : ℝ × M) (hx : |R| + B < |x.1|) : g x = 0 ∧ (0 : ℝ × M → ℝ) x = 0 := by
      refine ⟨by_contra fun h => ?_, rfl⟩
      have h7 := abs_sub_abs_le_abs_sub (((σ : ℤ) : ℝ) * x.1) R
      rw [hσ] at h7
      linarith [hgB x h]
    have h7 (z : u.Domain) (hz : z ∈ u.punctures) :
        IntegrableOn (tamingDensity α g 0 (u.map ∘ q z)) U :=
      hu.integrableOn_tamingDensity hα hg continuous_zero hg0 isOpen_ball (hqR z hz)
        (isCompact_closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num)) hU.measurableSet
        (sdiff_subset.trans ball_subset_closedBall) fun ζ hζ => (hqU z hz ζ hζ).2.1
    have h8 (z : u.Domain) (hz : z ∈ u.punctures) := hA.sum_setIntegral_tamingDensity hu hU
      ((hqC z hz).mono hU1) ((hqi z hz).mono hU1) (fun ζ hζ => (hqU z hz ζ hζ).2.1) (h7 z hz)
    have h9 (j : Fin N) : ∫ ζ in A' j, tamingDensity α g 0 (φ j) ζ =
        ∑ z ∈ u.punctures with s z = σ, ∫ ζ in chartAt ℂ (b j) '' (A j ∩ q z '' U),
          tamingDensity α g 0 (φ j) ζ := by
      have hsub (z : u.Domain) (hz : z ∈ u.punctures.filter (s · = σ)) :
          chartAt ℂ (b j) '' (A j ∩ q z '' U) ⊆ A' j := image_mono fun x ⟨hx, hx'⟩ => ⟨hx, by
            obtain ⟨ζ, hζ, rfl⟩ := hx'
            exact (hqU z (Finset.mem_filter.1 hz).1 ζ hζ).2.1⟩
      obtain ⟨K, -, hAK, hKs⟩ := hA.exists_isCompact j
      rw [← integral_biUnion_finset _ (fun z hz => (h8 z (Finset.mem_filter.1 hz).1).1 j) ?_
        fun z hz => (hA.integrableOn_tamingDensity hα hu hg continuous_zero hg0 j).mono_set
          (hsub z hz)]
      · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hA.measurableSet_sdiff_punctures j)
          (iUnion₂_subset hsub) ?_
        rintro _ ⟨⟨x, hx, rfl⟩, hxn⟩
        have h10 : φ j (chartAt ℂ (b j) x) = u.map x :=
          congrArg u.map ((chartAt ℂ (b j)).left_inv (hKs (hAK hx.1)))
        have h11 : g (u.map x) = 0 := by
          by_contra h
          have h12 : max R₀ 0 < ((σ : ℤ) : ℝ) * (u.map x).1 := by
            linarith [(abs_le.1 (hgB _ h)).1]
          obtain ⟨z, hz, ζ, hζ, rfl⟩ := hR₀ x hx.2 ((le_max_left _ _).trans_lt
            (h12.trans_le ((le_abs_self _).trans_eq (hσ _))))
          refine hxn (mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hz, ?_⟩,
            mem_image_of_mem _ ⟨hx.1, mem_image_of_mem _ hζ⟩⟩)
          have h13 := (hqU z hz ζ hζ).2.2
          have h14 := (le_max_right _ _).trans_lt h12
          rcases Int.units_eq_one_or σ with rfl | rfl <;>
            rcases Int.units_eq_one_or (s z) with h | h <;> rw [h] at h13 ⊢ <;>
              simp at h13 h14 <;> linarith
        rw [tamingDensity, h10, h11]
        simp [tamingForm]
      · refine fun z hz z' hz' hzz => disjoint_left.2 ?_
        rintro _ ⟨x, ⟨hx, ζ, hζ, rfl⟩, rfl⟩ ⟨x', ⟨hx', ζ', hζ', rfl⟩, h⟩
        have h10 := (chartAt ℂ (b j)).injOn (hKs (hAK hx')) (hKs (hAK hx)) h
        have hz1 := (Finset.mem_filter.1 hz).1
        have hz2 := (Finset.mem_filter.1 hz').1
        exact disjoint_left.1 (hDd hz1 hz2 hzz) (hqU z hz1 ζ hζ).1 (h10 ▸ (hqU z' hz2 ζ' hζ').1)
    simp only [pieceIntegral, Pi.one_apply, Nat.cast_one, one_mul, h9]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ((h8 z (Finset.mem_filter.1 hz).1).2).trans ?_
    exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton 0))
  rw [hlim, Finset.sum_mul]
  refine (tendsto_finsetSum _ fun z hz => ?_).congr' ((eventually_gt_atTop (max R₀ 0 + B)).mono
    fun R hR => (h6 R hR).symm)
  obtain ⟨hzP, rfl⟩ := Finset.mem_filter.1 hz
  obtain ⟨-, γ, T, -, hγ, hC, -⟩ := hs z hzP
  rw [← hC, action_single hα hγ]
  exact tendsto_integral_end hα hX (hδX z hzP) (hδe z hzP) hγ hC hρ hρ' one_half_pos one_half_lt_one

end IsChartPartition

end EmbeddedContact
