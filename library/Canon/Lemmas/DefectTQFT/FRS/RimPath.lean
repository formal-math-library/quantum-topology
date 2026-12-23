/-
The boundary circle of the planar disc, parametrised by the angle.
-/
import Canon.Lemmas.Bordism.PlanarElementary
import Canon.Lemmas.DefectTQFT.FRS.OrientedPlane
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The rim of the planar disc

The boundary of the planar disc is the image of `s ↦ outCollar (0, exp (i s))`, a smooth path
whose velocity is a non-zero tangent of the boundary.  Boundary points near one of its points lie
on it at nearby angles, on the side given by the second coordinate of the preferred chart.

## Main results

* `DefectTQFT.FRS.rimPath`: the path.
* `DefectTQFT.FRS.rimVel_one_ne_zero`: its velocity is tangent to the boundary and not zero.
* `DefectTQFT.FRS.eventually_rimPath`: boundary points near a point of the path.
* `DefectTQFT.FRS.isPreconnected_rim_sdiff`: the boundary without one point is connected.
-/

open BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The boundary circle of the planar disc at angle `s`. -/
def rimPath (s : ℝ) : planarDisc.carrier :=
  planarDisc.outCollar (Manifold.halfLineMk 0, (Circle.exp s : Circle))

theorem contMDiff_rimPath : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ rimPath := by
  have h : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞
      fun s : ℝ => (Manifold.halfLineMk 0, (Circle.exp s : Circle)) :=
    contMDiff_const.prodMk contMDiff_circleExp
  exact planarDisc.isLocalDiffeomorph_outCollar.contMDiff.comp h

theorem rimPath_mem_boundary (s : ℝ) : rimPath s ∈ (𝓡∂ 2).boundary planarDisc.carrier := by
  rw [planarDisc.boundary_eq]
  exact Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩

/-- The boundary of the planar disc is the rim. -/
theorem exists_of_mem_boundary {x : planarDisc.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary planarDisc.carrier) :
    ∃ z : Circle, x = planarDisc.outCollar (Manifold.halfLineMk 0, z) := by
  rw [planarDisc.boundary_eq] at hx
  rcases hx with ⟨⟨-, e⟩, -⟩ | ⟨⟨a, z⟩, ha, rfl⟩
  · exact isEmptyElim e
  · refine ⟨z, congrArg (fun a => planarDisc.outCollar (a, z)) ?_⟩
    exact Manifold.halfLine_ext ((show Manifold.halfLineCoord a = 0 from ha).trans
      (show (0 : ℝ) = Manifold.halfLineCoord (Manifold.halfLineMk 0) by simp))

theorem rimPath_eq_iff {s t : ℝ} :
    rimPath s = rimPath t ↔ ∃ m : ℤ, s = t + m * (2 * Real.pi) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ Circle.exp_eq_exp
  · exact congrArg Prod.snd (planarDisc.injective_outCollar h)
  · exact congrArg (fun z : Circle => planarDisc.outCollar (Manifold.halfLineMk 0, z)) h

/-- The planar disc has a point off its boundary. -/
theorem exists_interior_point : ∃ x : planarDisc.carrier, x ∈ (𝓡∂ 2).interior _ := by
  refine ⟨planarDisc.outCollar (Manifold.halfLineMk 1, (1 : Circle)), ?_⟩
  rw [← ModelWithCorners.compl_boundary]
  intro h
  obtain ⟨z, hz⟩ := exists_of_mem_boundary h
  have h1 := congrArg (fun p => Manifold.halfLineCoord p.1) (planarDisc.injective_outCollar hz)
  simp at h1

/-- The velocity of the rim, in the preferred chart. -/
def rimVel (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) rimPath s (1 : ℝ)

theorem hasMFDerivAt_rimPath (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) rimPath s
      (ContinuousLinearMap.toSpanSingleton ℝ (rimVel s)) := by
  have h := (contMDiff_rimPath s).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have e : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) rimPath s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      ContinuousLinearMap.toSpanSingleton ℝ (rimVel s) :=
    ContinuousLinearMap.ext_ring (one_smul ℝ (rimVel s)).symm
  exact e ▸ h

/-- The coordinates of the rim in the preferred chart at one of its points, as a function of the
angle, have the velocity as derivative. -/
theorem hasDerivAt_extChartAt_rimPath (s : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => extChartAt (𝓡∂ 2) (rimPath s) (rimPath t) i) (rimVel s i) s := by
  have h1 := (hasMFDerivAt_rimPath s).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id] at h1
  have h2 := ((EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp s h1.hasFDerivAt_of_univ).hasDerivAt
  exact h2.congr_deriv (by
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ((1 : ℝ) • rimVel s) = _
    simp)

theorem rimVel_zero (s : ℝ) : rimVel s 0 = 0 := by
  refine (hasDerivAt_extChartAt_rimPath s 0).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq ?_)
  have hsrc : ∀ᶠ t in 𝓝 s, rimPath t ∈ (chartAt (EuclideanHalfSpace 2) (rimPath s)).source :=
    contMDiff_rimPath.continuous.continuousAt.eventually
      ((chartAt (EuclideanHalfSpace 2) (rimPath s)).open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [hsrc] with t ht
  have hb := (ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := 𝓡∂ 2) (n := ∞) (by simp)
    (chart_mem_atlas _ (rimPath s)) ht).1 (rimPath_mem_boundary t)
  by_contra hne
  have hmem : extChartAt (𝓡∂ 2) (rimPath s) (rimPath t) ∈
      interior (extChartAt (𝓡∂ 2) (rimPath s)).target := by
    have htar : extChartAt (𝓡∂ 2) (rimPath s) (rimPath t) ∈
        (extChartAt (𝓡∂ 2) (rimPath s)).target :=
      (extChartAt (𝓡∂ 2) (rimPath s)).map_source (by rwa [extChartAt_source])
    rw [extChartAt_target, inter_comm, mem_inter_iff] at htar
    rw [extChartAt_target, inter_comm, interior_inter, mem_inter_iff,
      interior_range_modelWithCornersEuclideanHalfSpace,
      ((chartAt _ (rimPath s)).open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq]
    refine ⟨lt_of_le_of_ne ?_ (Ne.symm hne), htar.2⟩
    have h := htar.1
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  exact hb.2 hmem

/-- The velocity of the rim is not zero. -/
theorem rimVel_ne_zero (s : ℝ) : rimVel s ≠ 0 := by
  have h := planarDisc.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, (Circle.exp s : Circle))
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1))
      (fun t : ℝ => (Manifold.halfLineMk 0, (Circle.exp t : Circle))) s :=
    ((contMDiff_const.prodMk contMDiff_circleExp) s).mdifferentiableAt (n := ∞) (by simp)
  intro h0
  have h1 := mfderiv_comp_apply s (h.mdifferentiableAt (by simp)) hf (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1))
      (fun t : ℝ => (Manifold.halfLineMk 0, (Circle.exp t : Circle))) s (1 : ℝ) = 0 :=
    (h.mfderivToContinuousLinearEquiv (by simp)).injective
      ((h1.symm.trans h0).trans (map_zero _).symm)
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s :=
    Manifold.mdifferentiableAt_circleExp s
  rw [mfderiv_prodMk mdifferentiableAt_const hexp] at h2
  exact Manifold.circleExpVelocity_ne_zero s (congrArg Prod.snd h2 :)

theorem rimVel_one_ne_zero (s : ℝ) : rimVel s 1 ≠ 0 := fun h => rimVel_ne_zero s (by
  ext i
  fin_cases i
  · simpa using rimVel_zero s
  · simpa using h)

/-- Boundary points near a point of the rim are on the rim at nearby angles, on the side read
off by the second coordinate of the preferred chart. -/
theorem eventually_rimPath (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (rimPath s), x ∈ (𝓡∂ 2).boundary planarDisc.carrier → x ≠ rimPath s →
      ∃ u : ℝ, |u| < δ ∧ x = rimPath (s + u) ∧
        0 < (extChartAt (𝓡∂ 2) (rimPath s) x 1 -
          extChartAt (𝓡∂ 2) (rimPath s) (rimPath s) 1) * rimVel s 1 * u := by
  set g : ℝ → ℝ := fun t => extChartAt (𝓡∂ 2) (rimPath s) (rimPath t) 1 with hg
  have hd := hasDerivAt_extChartAt_rimPath s 1
  have hne := rimVel_one_ne_zero s
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → 0 < (g (s + u) - g s) * rimVel s 1 * u := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hd).eventually
      (Metric.ball_mem_nhds _ (abs_pos.2 hne))
    rw [eventually_nhdsWithin_iff] at h
    have hc : Tendsto (fun u => s + u) (𝓝 0) (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).add (tendsto_id (α := ℝ) (x := 𝓝 0))
    filter_upwards [hc.eventually h] with u hu hu0
    have h1 := hu (by simpa using hu0)
    simp only [slope_def_field, Real.dist_eq, show s + u - s = u by ring] at h1
    set q := (g (s + u) - g s) / u with hq
    have h2 : g (s + u) - g s = q * u := (div_mul_cancel₀ _ hu0).symm
    rw [h2]
    have h3 : 0 < q * rimVel s 1 := by
      obtain ⟨ha, hb⟩ := abs_lt.1 h1
      rcases lt_or_gt_of_ne hne with h' | h'
      · rw [abs_of_neg h'] at ha hb
        nlinarith
      · rw [abs_of_pos h'] at ha hb
        nlinarith
    nlinarith [mul_pos h3 (mul_self_pos.2 hu0)]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hemb : Topology.IsOpenEmbedding planarDisc.outCollar :=
    .of_continuous_injective_isOpenMap planarDisc.isLocalDiffeomorph_outCollar.contMDiff.continuous
      planarDisc.injective_outCollar planarDisc.isLocalDiffeomorph_outCollar.isOpenMap
  set z₀ : Circle := Circle.exp s
  have harg : ∀ᶠ z : Circle in 𝓝 z₀, |Complex.arg ((z / z₀ : Circle) : ℂ)| < min δ ε := by
    have hc : ContinuousAt (fun z : Circle => Complex.arg ((z / z₀ : Circle) : ℂ)) z₀ := by
      refine (Complex.continuousAt_arg ?_).comp (by fun_prop)
      simp [Complex.slitPlane]
    have h0 : Complex.arg ((z₀ / z₀ : Circle) : ℂ) = 0 := by simp
    have h := hc.tendsto.eventually (Metric.ball_mem_nhds _ (lt_min hδ hε))
    simpa [h0, Metric.mem_ball, Real.dist_eq] using h
  have hpair : ∀ᶠ q : EuclideanHalfSpace 1 × Circle in 𝓝 (Manifold.halfLineMk 0, z₀),
      |Complex.arg ((q.2 / z₀ : Circle) : ℂ)| < min δ ε :=
    (continuous_snd.tendsto (Manifold.halfLineMk 0, z₀)).eventually harg
  have himg : ∀ᶠ x in 𝓝 (rimPath s), ∃ q : EuclideanHalfSpace 1 × Circle,
      x = planarDisc.outCollar q ∧ |Complex.arg ((q.2 / z₀ : Circle) : ℂ)| < min δ ε := by
    rw [rimPath, ← hemb.map_nhds_eq, eventually_map]
    filter_upwards [hpair] with q hq using ⟨q, rfl, hq⟩
  filter_upwards [himg] with x ⟨q, hx, hq⟩ hb hx0
  obtain ⟨z, hz⟩ := exists_of_mem_boundary hb
  have hqz : q = (Manifold.halfLineMk 0, z) := planarDisc.injective_outCollar (hx.symm.trans hz)
  subst hqz
  set u := Complex.arg ((z / z₀ : Circle) : ℂ) with hu
  have hxu : x = rimPath (s + u) := by
    rw [hz, rimPath, Circle.exp_add, hu, Circle.exp_arg, mul_div_cancel]
  have hu0 : u ≠ 0 := fun h0 => hx0 (by rw [hxu, h0, add_zero])
  refine ⟨u, lt_of_lt_of_le hq (min_le_left _ _), hxu, ?_⟩
  rw [hxu]
  exact hball (by simpa [Real.dist_eq] using lt_of_lt_of_le hq (min_le_right _ _)) hu0

/-- The rim without one of its points is connected. -/
theorem isPreconnected_rim_sdiff :
    IsPreconnected ((𝓡∂ 2).boundary planarDisc.carrier \ {rimPath 0}) := by
  suffices h : (𝓡∂ 2).boundary planarDisc.carrier \ {rimPath 0} =
      rimPath '' Ioo 0 (2 * Real.pi) by
    rw [h]
    exact isPreconnected_Ioo.image _ contMDiff_rimPath.continuous.continuousOn
  ext x
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨z, rfl⟩ := exists_of_mem_boundary hx
    have hz : Circle.exp (Complex.arg z) = z := Circle.exp_arg z
    have h0 : Complex.arg z ≠ 0 := fun h => hne (by
      rw [mem_singleton_iff, rimPath, ← h, hz])
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
        by linarith⟩, by rw [rimPath, Circle.exp_add_two_pi, hz]⟩
    · exact ⟨Complex.arg z, ⟨h, by linarith [Complex.arg_le_pi (z : ℂ), Real.pi_pos]⟩,
        by rw [rimPath, hz]⟩
  · rintro ⟨t, ⟨ht0, ht⟩, rfl⟩
    refine ⟨rimPath_mem_boundary t, fun h => ?_⟩
    obtain ⟨m, hm⟩ := rimPath_eq_iff.1 (mem_singleton_iff.1 h)
    rw [zero_add] at hm
    have h1 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h3 : (0 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < (1 : ℤ) := by exact_mod_cast h2
    omega

end DefectTQFT.FRS

end
