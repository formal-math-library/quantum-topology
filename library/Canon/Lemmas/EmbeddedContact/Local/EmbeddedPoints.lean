/-
Points near which the image of a holomorphic curve is a disc.
-/
import Canon.Lemmas.EmbeddedContact.Local.CountableSets
import Canon.Lemmas.EmbeddedContact.Local.InjectivePoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveStokes

/-!
# Embedded points of holomorphic curves

If the image of a somewhere injective holomorphic curve is near a point an immersed disc, then the
curve takes this value only once, and it is immersed there.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.injective_of_nhdsWithin_le`
-/

open Filter Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Parametrisation.IsTamedCurve

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {u : Parametrisation M} {D : ℂ → ℝ × M} {V : Set ℂ} {b : ℂ}
  {z z' : u.Domain}

/-- Two points of a somewhere injective curve at which it runs in the same part of a disc are
equal. -/
private theorem eq_of_factor (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
    {θ θ' : u.Domain → ℂ} (hz' : z' ∈ u.interior) (hθ : ContinuousAt θ z)
    (h : ∀ᶠ y in 𝓝 z, u.map y = D (θ y)) (hθ' : 𝓝 (θ z) ≤ Filter.map θ' (𝓝 z'))
    (h' : ∀ᶠ y in 𝓝 z', u.map y = D (θ' y)) : z = z' := by
  by_contra hne
  have := hu.2.1
  obtain ⟨N, hN, N', hN', hd⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hne)
  have h1 : ∀ᶠ w in 𝓝 (θ z), ∃ y ∈ N', y ∈ u.interior ∧ u.map y = D (θ' y) ∧ θ' y = w := by
    refine hθ' (mem_map.2 ?_)
    filter_upwards [hN', h', hu.isOpen_interior.eventually_mem hz'] with y h1 h2 h3
    exact ⟨y, h1, h3, h2, rfl⟩
  obtain ⟨s, hs, ⟨h2, h3⟩, y, h4, h5, h6, h7⟩ :=
    (hu.countable_compl hX rfl).2.dense_of_chartedSpace.inter_nhds_nonempty
      ((h.and hN).and (hθ.eventually h1))
  exact disjoint_left.1 hd h3 (hs.2.1 y h5 (by rw [h6, h7, h2]) ▸ h4)

omit [T2Space M] in
/-- Near a point over the centre of the disc the curve runs in the disc. -/
private theorem exists_factor_disc (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
    (hD : IsHolomorphicMap X V D) (hV : IsOpen V) (hb : b ∈ V)
    (hD0 : curveDeriv (planeMap ∅ D) b ≠ 0) (hDu : 𝓝[u.image] (D b) ≤ Filter.map D (𝓝 b))
    (hz : z ∈ u.interior) (h : u.map z = D b) : ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ (chartAt ℂ z z) ∧
      θ (chartAt ℂ z z) = b ∧
      ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), u.map ((chartAt ℂ z).symm ζ) = D (θ ζ) := by
  let e := chartAt ℂ z
  have ha : e.symm (e z) = z := e.left_inv (mem_chart_source ℂ z)
  have hU : IsOpen (e.target ∩ e.symm ⁻¹' u.interior) :=
    e.isOpen_inter_preimage_symm hu.isOpen_interior
  have haU : e z ∈ e.target ∩ e.symm ⁻¹' u.interior :=
    ⟨mem_chart_target ℂ z, by rwa [mem_preimage, ha]⟩
  refine ((hu.isHolomorphicMap_chart z).exists_factor hX hU hD hV haU hb
    ((congrArg u.map ha).trans h) hD0).resolve_left ?_
  rintro ⟨N, hN, N', hN', h1⟩
  have h2 : Tendsto (u.map ∘ e.symm) (𝓝 (e z)) (𝓝[u.image] (D b)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (hU.eventually_mem haU).mono fun ζ hζ =>
      mem_image_of_mem _ hζ.2⟩
    have := ((hu.isHolomorphicMap_chart z).1.contMDiffAt (hU.mem_nhds haU)).continuousAt
    rwa [ContinuousAt, Function.comp_apply, ha, h] at this
  have h3 : ∀ᶠ ζ in 𝓝 (e z), ζ = e z := by
    filter_upwards [hN, h2 (hDu (image_mem_map hN'))] with ζ h3 ⟨w, hw, h4⟩
    exact h1 ζ h3 w hw h4.symm
  obtain ⟨ζ, h4, h5⟩ := ((eventually_mem_nhdsWithin (a := e z) (s := {e z}ᶜ)).and
    (eventually_nhdsWithin_of_eventually_nhds h3)).exists
  exact h4 h5

/-- **Embedded points.** If near a point the image of a somewhere injective curve is an immersed
disc, then the curve takes this value only once, and its tangent plane is that of the disc. -/
theorem injective_of_nhdsWithin_le (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
    (hD : IsHolomorphicMap X V D) (hV : IsOpen V) (hb : b ∈ V)
    (hD0 : curveDeriv (planeMap ∅ D) b ≠ 0) (hDu : 𝓝[u.image] (D b) ≤ Filter.map D (𝓝 b))
    (hz : z ∈ u.interior) (h : u.map z = D b) :
    (∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) ∧
      ∃ c ≠ 0, ∀ v, curveDeriv u z v = curveDeriv (planeMap ∅ D) b (c * v) := by
  have := hu.2.2.2.1
  -- the curve in the disc near a point of a chart
  have key {z w : u.Domain} {θ : ℂ → ℂ} (hw : w ∈ (chartAt ℂ z).source) (hwi : w ∈ u.interior)
      (hθ : AnalyticAt ℂ θ (chartAt ℂ z w))
      (h : ∀ᶠ ζ in 𝓝 (chartAt ℂ z w), u.map ((chartAt ℂ z).symm ζ) = D (θ ζ)) :
      ContinuousAt (θ ∘ chartAt ℂ z) w ∧ (∀ᶠ y in 𝓝 w, u.map y = D ((θ ∘ chartAt ℂ z) y)) ∧
        𝓝 (θ (chartAt ℂ z w)) ≤ Filter.map (θ ∘ chartAt ℂ z) (𝓝 w) := by
    have hc := (chartAt ℂ z).continuousAt hw
    have h1 : ∀ᶠ y in 𝓝 w, u.map y = D ((θ ∘ chartAt ℂ z) y) := by
      filter_upwards [hc.eventually h, (chartAt ℂ z).open_source.mem_nhds hw] with y h1 h2
      rwa [(chartAt ℂ z).left_inv h2] at h1
    refine ⟨hθ.continuousAt.comp hc, h1, ?_⟩
    rw [← Filter.map_map, (chartAt ℂ z).map_nhds_eq hw]
    refine hθ.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h2 => ?_
    have := neBot_nhdsNE w
    obtain ⟨y, h3, h4, h5⟩ := ((hu.eventually_map_ne hX hwi).and
      (eventually_nhdsWithin_of_eventually_nhds (h1.and (hc.eventually h2)))).exists
    exact h3 (by rw [h4, h1.self_of_nhds, Function.comp_apply, h5, Function.comp_apply])
  obtain ⟨θ, hθ, hθb, hθD⟩ := exists_factor_disc hX hu hD hV hb hD0 hDu hz h
  have hz0 := mem_chart_source ℂ z
  refine ⟨fun z' hz' hzz => ?_, ?_⟩
  · obtain ⟨θ', hθ', hθb', hθD'⟩ := exists_factor_disc hX hu hD hV hb hD0 hDu hz' (hzz.trans h)
    obtain ⟨h1, h2, -⟩ := key (mem_chart_source ℂ z') hz' hθ' hθD'
    obtain ⟨-, h3, h4⟩ := key hz0 hz hθ hθD
    exact eq_of_factor hX hu hz h1 h2 (by rwa [Function.comp_apply, hθb', ← hθb]) h3
  -- the function is injective
  have hθ0 : deriv θ (chartAt ℂ z z) ≠ 0 := by
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hθ.eventually_analyticAt.and
      (hθD.eventually_nhds.and (((chartAt ℂ z).isOpen_inter_preimage_symm
        hu.isOpen_interior).eventually_mem (x := chartAt ℂ z z)
          ⟨(chartAt ℂ z).map_source hz0, by rwa [mem_preimage, (chartAt ℂ z).left_inv hz0]⟩)))
    refine StableMappingClass.Moduli.deriv_ne_zero_of_injOn Metric.isOpen_ball
      (fun ζ hζ => (h1 ζ hζ).1.differentiableAt.differentiableWithinAt) (fun ζ hζ ζ' hζ' h2 => ?_)
      (Metric.mem_ball_self hr)
    obtain ⟨h3, h4, h5, h6⟩ := h1 ζ hζ
    obtain ⟨h3', h4', h5', h6'⟩ := h1 ζ' hζ'
    have h7 := (chartAt ℂ z).right_inv h5
    have h7' := (chartAt ℂ z).right_inv h5'
    obtain ⟨h8, h9, -⟩ := key ((chartAt ℂ z).map_target h5) h6 (h7.symm ▸ h3) (h7.symm ▸ h4)
    obtain ⟨-, h10, h11⟩ := key ((chartAt ℂ z).map_target h5') h6' (h7'.symm ▸ h3') (h7'.symm ▸ h4')
    rw [h7'] at h11
    rw [← h7, ← h7', eq_of_factor hX hu h6' h8 h9 (by rwa [Function.comp_apply, h7, h2]) h10]
  refine ⟨deriv θ (chartAt ℂ z z), hθ0, fun v => ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z) z (.id ℝ ℂ) := by
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ℂ)) hz0).hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at h1
  have h2 := (hθ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp z h1
  have h3 := hD.mdifferentiableAt hV hb
  rw [← hθb] at h3
  have h4 := h3.hasMFDerivAt.comp z h2
  have h5 : u.map =ᶠ[𝓝 z] D ∘ θ ∘ chartAt ℂ z := (key hz0 hz hθ hθD).2.1
  refine (congrFun (pairDeriv_congr h5) v).trans ?_
  refine (pairDeriv_eq_mfderiv h4.mdifferentiableAt v).trans ?_
  rw [h4.mfderiv]
  refine Eq.trans ?_ (pairDeriv_eq_mfderiv (hD.mdifferentiableAt hV hb) _).symm
  rw [hθb]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) D b) (mul_comm v _)

end EmbeddedContact.Parametrisation.IsTamedCurve
