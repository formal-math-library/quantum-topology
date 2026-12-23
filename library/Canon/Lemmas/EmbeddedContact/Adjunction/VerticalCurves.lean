/-
Vertical holomorphic curves are the cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Adjunction.FlowBox
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.FloerApplications.Taubes.Frames.Punctures

/-!
# Vertical curves

A holomorphic curve that is tangent to the cylinders over the trajectories of the Reeb field near a
point is so everywhere, and lies over one trajectory.  If the trajectory were not closed, the height
and the time would be a holomorphic function on the punctured surface.  Its real part would tend to
infinity at the punctures, but no holomorphic function does so.  Hence the curve is the cylinder
over a closed orbit.

## Main results

* `EmbeddedContact.not_tendsto_re_atTop`: real parts of holomorphic functions near a singularity.
* `EmbeddedContact.Parametrisation.IsCurve.isOrbitCylinder`: vertical curves are cylinders.
-/

open Complex Filter Manifold3 Set Topology
open FarFloer.Taubes (structureInChart)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The real part of a holomorphic function does not tend to infinity at an isolated singularity. -/
theorem not_tendsto_re_atTop {f : ℂ → ℂ} {c : ℂ} (hf : ∀ᶠ ζ in 𝓝[≠] c, DifferentiableAt ℂ f ζ) :
    ¬Tendsto (fun ζ => (f ζ).re) (𝓝[≠] c) atTop := fun h => by
  -- the function `exp (-f)` has a zero at `c`, and it has roots of every order
  let g (n : ℕ) : ℂ → ℂ := Function.update (fun ζ => exp (-(f ζ / (n + 1 : ℕ)))) c 0
  have hg (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ c) : g n ζ = exp (-(f ζ / (n + 1 : ℕ))) :=
    Function.update_of_ne hζ _ _
  have hg0 (n : ℕ) : g n c = 0 := Function.update_self ..
  have ha (n : ℕ) : AnalyticAt ℂ (g n) c := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 (tendsto_zero_iff_norm_tendsto_zero.2 ?_))
    · filter_upwards [hf, self_mem_nhdsWithin] with ζ h1 h2
      exact (h1.div_const _).neg.cexp.congr_of_eventuallyEq
        ((isOpen_ne.eventually_mem h2).mono fun ζ' => hg n)
    · refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (h.atTop_div_const (Nat.cast_pos.2 n.succ_pos))).congr fun ζ => ?_
      rw [norm_exp, neg_re, div_natCast_re]
      rfl
  have h1 (n : ℕ) : analyticOrderAt (g 0) c = (n + 1) • analyticOrderAt (g n) c := by
    rw [← analyticOrderAt_pow (ha n)]
    refine congrArg (analyticOrderAt · c) (funext fun ζ => ?_)
    rcases eq_or_ne ζ c with rfl | hζ
    · simp [hg0]
    · rw [Pi.pow_apply, hg _ hζ, hg _ hζ, ← exp_nat_mul, mul_neg, mul_div_cancel₀]
      · simp
      · exact Nat.cast_ne_zero.2 n.succ_ne_zero
  rcases h2 : analyticOrderAt (g 0) c with _ | k
  · obtain ⟨ζ, h3, h4⟩ := (((analyticOrderAt_eq_top.1 h2).filter_mono
      (nhdsWithin_le_nhds (s := {c}ᶜ))).and self_mem_nhdsWithin).exists
    exact exp_ne_zero _ ((hg 0 h4).symm.trans h3)
  · have h3 : k + 1 ≤ (k : ℕ∞) := by
      calc (k + 1 : ℕ∞) = (k + 1) • (1 : ℕ∞) := by simp
        _ ≤ (k + 1) • analyticOrderAt (g k) c := nsmul_le_nsmul_right
          (Order.one_le_iff_ne_zero.2 (analyticOrderAt_ne_zero.2 ⟨ha k, hg0 k⟩)) _
        _ = k := (h1 k).symm.trans h2
    exact absurd h3 (by exact_mod_cast k.lt_succ_self.not_ge)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {φ : ℝ → M → M} {u : Parametrisation M} {z : u.Domain}

namespace Parametrisation.IsCurve

section

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hφ : IsReebFlow α φ)
  (hu : u.IsCurve α J)
include hα hJ hφ hu

/-- **Vertical pieces** of a curve run along the trajectories of the Reeb field. -/
theorem exists_eq_flow (hz : z ∈ u.interior) (h : ∀ᶠ y in 𝓝 z, IsVerticalAt α u y) :
    ∃ w : u.Domain → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w z ∧
      ∀ᶠ y in 𝓝 z, u.map y = ((w y).re, φ (w y).im (u.map z).2) := by
  have := hu.2.2.2.1
  obtain ⟨Ψ, l, W, Q, hΨ, hΨ0, hb, h0, hF, -⟩ := hu.exists_isFlowBox hα hJ hφ hz
  have hzs := mem_chart_source ℂ z
  have hc : ContinuousAt (chartAt ℂ z).symm (chartAt ℂ z z) :=
    (chartAt ℂ z).symm.continuousAt (mem_chart_target ℂ z)
  have hQ : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), fderiv ℝ Q ζ = 0 := by
    filter_upwards [eventually_isVerticalAt_iff hu hz hΨ hb.contDiffAt hb.contDiffAt_base h0 hF hα
      hJ, hc.eventually (by rwa [(chartAt ℂ z).left_inv hzs])] with ζ h1 h2
    exact h1.1 h2
  have hQ0 : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), Q ζ = 0 := by
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
      (hQ.and (eventually_differentiableAt hb.contDiffAt_base))
    filter_upwards [Metric.ball_mem_nhds _ hr] with ζ hζ
    exact (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun ζ hζ => (h1 ζ hζ).2.differentiableWithinAt) (fun ζ hζ => (h1 ζ hζ).1) hζ
        (Metric.mem_ball_self hr)).trans (congrArg Prod.snd h0)
  refine ⟨W ∘ chartAt ℂ z, ?_, ?_⟩
  · have h1 : DifferentiableAt ℂ W (chartAt ℂ z z) := by
      refine differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hb.contDiffAt.differentiableAt (by simp), ?_⟩
      have h2 := hb.equation.self_of_nhds
      rw [hQ.self_of_nhds, zero_apply, zero_apply, map_zero, ofReal_zero, mul_zero, sub_zero] at h2
      rw [smul_eq_mul]
      linear_combination -I * h2 + fderiv ℝ W (chartAt ℂ z z) I * I_mul_I
    exact h1.mdifferentiableAt.comp z (mdifferentiableAt_atlas (chart_mem_atlas ℂ z) hzs)
  · have h1 : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
        φ (W ζ).im (u.map z).2 ∈ (extChartAt (𝓡 3) (u.map z).2).source := by
      refine ((hφ.2.2 (u.map z).2).1.continuous.continuousAt.comp
        (continuous_im.continuousAt.comp hb.contDiffAt.continuousAt)).eventually_mem ?_
      rw [Function.comp_apply, Function.comp_apply,
        show (W (chartAt ℂ z z)).im = 0 from congrArg Prod.fst h0, hφ.2.1]
      exact extChartAt_source_mem_nhds _
    filter_upwards [((chartAt ℂ z).continuousAt hzs).eventually (hF.and (hQ0.and (h1.and
      ((hu.isOpen_chartDomain z (u.map z).2).mem_nhds (mem_chartDomain hz))))),
      (chartAt ℂ z).open_source.mem_nhds hzs] with y ⟨h3, h4, h5, h6⟩ h7
    rw [inCharts, h4, hΨ0] at h3
    have h8 := h6.2.2
    rw [(chartAt ℂ z).left_inv h7] at h3 h8
    obtain ⟨h9, h10⟩ := Prod.mk.inj h3
    exact Prod.ext h9 ((extChartAt (𝓡 3) (u.map z).2).injOn h8 h5 h10)

/-- A curve with a vertical piece is vertical. -/
theorem forall_isVerticalAt (hz : z ∈ u.interior) (h : ∀ᶠ y in 𝓝 z, IsVerticalAt α u y) :
    ∀ y ∈ u.interior, IsVerticalAt α u y := by
  have := neBot_nhdsNE (D := u.Domain)
  refine (forall_or_forall_eventually hu.isPreconnected_interior
    fun y hy => ?_).resolve_right fun h1 => ?_
  · obtain ⟨Ψ, l, W, Q, hΨ, -, hb, h0, hF, -⟩ := hu.exists_isFlowBox hα hJ hφ hy
    have h1 := eventually_isVerticalAt_iff hu hy hΨ hb.contDiffAt hb.contDiffAt_base h0 hF hα hJ
    refine hb.exists_hasOrder.imp (fun h2 => eventually_of_chartAt ?_)
      fun ⟨m, hm⟩ => eventually_nhdsNE_of_chartAt ?_
    · filter_upwards [h1, h2] with ζ h3 h4 using h3.2 h4
    · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, hm.eventually_ne_zero] with ζ h3 h4 h5
      exact h4 (by rw [h3.1 h5, zero_apply])
  · obtain ⟨y, h2, h3⟩ := ((h1 z hz).and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact h2 h3

/-- The points of a vertical curve lie over one trajectory. -/
theorem exists_eq_flow_of_forall [T2Space M] (h : ∀ y ∈ u.interior, IsVerticalAt α u y)
    (hz : z ∈ u.interior) : ∀ y ∈ u.interior, ∃ t, (u.map y).2 = φ t (u.map z).2 := by
  have := neBot_nhdsNE (D := u.Domain)
  have h1 {y} (hy : y ∈ u.interior) : ∀ᶠ y' in 𝓝 y, ∃ t, (u.map y').2 = φ t (u.map y).2 := by
    obtain ⟨w, -, hw⟩ := hu.exists_eq_flow hα hJ hφ hy
      ((hu.isOpen_interior.eventually_mem hy).mono h)
    exact hw.mono fun y' h => ⟨_, congrArg Prod.snd h⟩
  refine (forall_or_forall_eventually hu.isPreconnected_interior fun y hy => ?_).resolve_right
    fun h2 => ?_
  · by_cases h2 : ∃ t, (u.map y).2 = φ t (u.map z).2
    · obtain ⟨t, ht⟩ := h2
      refine .inl ((h1 hy).mono fun y' ⟨s, hs⟩ => ⟨s + t, ?_⟩)
      rw [hs, ht, flow_add hα hφ]
    · refine .inr (((h1 hy).filter_mono nhdsWithin_le_nhds).mono fun y' ⟨s, hs⟩ ⟨t, ht⟩ =>
        h2 ⟨-s + t, ?_⟩)
      rw [flow_add hα hφ, ← ht, hs, ← flow_add hα hφ, neg_add_cancel, hφ.2.1]
  · obtain ⟨y, h3, h4⟩ := ((h2 z hz).and ((h1 hz).filter_mono nhdsWithin_le_nhds)).exists
    exact h3 h4

/-- **The trajectory under a vertical curve is closed.** -/
theorem exists_flow_eq_self [T2Space M] (h : ∀ y ∈ u.interior, IsVerticalAt α u y)
    (hz : z ∈ u.interior) : ∃ t, 0 < t ∧ φ t (u.map z).2 = (u.map z).2 := by
  by_contra! hne
  have := hu.2.1
  have := hu.2.2.2.1
  have hinj {s t : ℝ} (hst : φ s (u.map z).2 = φ t (u.map z).2) : s = t := by
    have h1 (s t : ℝ) (hst : φ s (u.map z).2 = φ t (u.map z).2) : s ≤ t := not_lt.1 fun h1 =>
      hne (-t + s) (by linarith) (by rw [flow_add hα hφ, hst, ← flow_add hα hφ, neg_add_cancel,
        hφ.2.1])
    exact (h1 s t hst).antisymm (h1 t s hst.symm)
  choose! τ hτ using hu.exists_eq_flow_of_forall hα hJ hφ h hz
  -- the height and the time are a holomorphic function
  let f (y : u.Domain) : ℂ := (u.map y).1 + τ y * I
  have hf {y : u.Domain} (hy : y ∈ u.interior) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := by
    obtain ⟨w, hw, h1⟩ := hu.exists_eq_flow hα hJ hφ hy
      ((hu.isOpen_interior.eventually_mem hy).mono h)
    refine (hw.add mdifferentiableAt_const).congr_of_eventuallyEq (f := fun y' => w y' + τ y * I) ?_
    filter_upwards [h1, hu.isOpen_interior.eventually_mem hy] with y' h2 h3
    have h4 : τ y' = (w y').im + τ y := hinj (by
      rw [← hτ y' h3, h2, hτ y hy, ← flow_add hα hφ])
    have h5 : (u.map y').1 = (w y').re := congrArg Prod.fst h2
    apply Complex.ext <;> simp [f, h4, h5]
  obtain ⟨p, hp⟩ := FarFloer.Taubes.punctures_nonempty hα hJ hu
  obtain ⟨σ, C, m, he⟩ := hu.2.2.2.2.2.2.1 p hp
  have hi : ∀ᶠ y in 𝓝[≠] p, y ∈ u.interior := by
    have h1 := (u.punctures.finite_toSet.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.mem_nhds (x := p) fun h => h.2 rfl),
      self_mem_nhdsWithin] with y h2 h3 h4
    exact h2 ⟨h4, h3⟩
  have ht := tendsto_nhdsNE (chartAt ℂ p).symm (mem_chart_target ℂ p)
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at ht
  refine not_tendsto_re_atTop (c := chartAt ℂ p p)
    (f := fun ζ => ((σ : ℤ) : ℂ) * f ((chartAt ℂ p).symm ζ)) ?_ ?_
  · filter_upwards [ht.eventually hi, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))] with ζ h1 h2
    exact ((hf h1).comp ζ (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p)
      h2)).differentiableAt.const_mul _
  · refine tendsto_atTop.2 fun R => ?_
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.2 (he.eventually_height R))] with ζ h1
    refine h1.le.trans_eq ?_
    simp [f]

end

/-- **Curves with a vertical piece** are the cylinders over closed orbits. -/
theorem isOrbitCylinder [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hz : z ∈ u.interior)
    (h : ∀ᶠ y in 𝓝 z, IsVerticalAt α u y) : IsOrbitCylinder α u := by
  obtain ⟨φ, hφ⟩ := Reeb.exists_isReebFlow hα
  have h1 := hu.forall_isVerticalAt hα hJ hφ hz h
  obtain ⟨t, ht, h2⟩ := hu.exists_flow_eq_self hα hJ hφ h1 hz
  obtain ⟨T, -, hT⟩ := Reeb.exists_isReebOrbit hα (hφ.2.2 (u.map z).2) ht (h2.trans (hφ.2.1 _).symm)
  have hC : range (fun t => φ t (u.map z).2) ∈ reebOrbits α := ⟨_, T, hT, rfl⟩
  obtain ⟨v, hv, hvi⟩ := exists_isCurve_cylinder hα hJ hC
  refine ⟨_, hC, (hu.image_eq_of_eventually hα hJ hv hz ?_).trans hvi⟩
  filter_upwards [hu.isOpen_interior.eventually_mem hz] with y hy
  obtain ⟨t, ht⟩ := hu.exists_eq_flow_of_forall hα hJ hφ h1 hz y hy
  exact hvi ▸ ⟨trivial, t, ht.symm⟩

end Parametrisation.IsCurve

end EmbeddedContact
