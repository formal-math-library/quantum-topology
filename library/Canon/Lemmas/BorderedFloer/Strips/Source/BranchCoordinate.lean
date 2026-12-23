/-
The surface coordinate at a branch point of an embedded curve.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.RiemannSurface.Similarity.Composition
import Canon.Lemmas.RiemannSurface.HalfPlaneCharts
import Canon.Lemmas.BorderedFloer.Strips.Source.Matching
import Canon.Lemmas.BorderedFloer.Strips.Source.Data

/-!
# The coordinate of a branch disc read on the surface

At a branch point an embedded curve is immersed by its surface projection, so the coordinate of a
deformation disc with `v` the power is also, near the value, a coordinate of the surface.  The only
points of the curve with both projections near those of the branch point are those of the disc.

## Main results

* `BorderedFloer.Strips.exists_branchCoordinate`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric DiscBranchedCover EuclideanHalfSpace CauchyTransform

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {ι κ : Type*}

/-- A coordinate `ϑ` of the surface in the chart at the value of a branch point: on the disc of
radius `R` it is the surface projection in the coordinate of the deformation disc, it is smooth
with smooth inverse and follows the structures along the power, and the curve has no other points
with both projections as near. -/
structure IsBranchCoordinate (J : H.StructureFamily) (Pm Pp : Set X) (u : X → H.Surface)
    {v : X → ℂ} (D : DeformationData v ι κ) (i : ι) (ϑ : OpenPartialHomeomorph ℂ ℂ) (R ρ : ℝ) :
    Prop where
  /-- The radius is positive and inside the inner disc. -/
  radius : 0 < R ∧ R < (D.cut i).rIn ∧ closedBall 0 R ⊆ ϑ.source
  /-- The height is positive. -/
  height : 0 < ρ
  /-- The values are in the chart. -/
  target_subset : ϑ.target ⊆ (chartAt ℂ (u ((D.disc i).symm 0))).target
  /-- It is the surface projection in the coordinate of the disc. -/
  value : ∀ z ∈ ϑ.source, z ∈ (D.disc i).target ∧
    u ((D.disc i).symm z) ∈ (chartAt ℂ (u ((D.disc i).symm 0))).source ∧
    ϑ z = chartAt ℂ (u ((D.disc i).symm 0)) (u ((D.disc i).symm z))
  /-- It is smooth. -/
  smooth : ContDiffOn ℝ ∞ ϑ ϑ.source
  /-- So is its inverse. -/
  smooth_symm : ContDiffOn ℝ ∞ ϑ.symm ϑ.target
  /-- It follows the structures along the power. -/
  equation : ∀ z ∈ ϑ.source, (D.value i + z ^ D.order i).re ∈ Ioo (0 : ℝ) 1 ∧
    fderiv ℝ ϑ z Complex.I = PathCoefficients.coefficients J (u ((D.disc i).symm 0))
      ((D.value i + z ^ D.order i).re, ϑ z) (fderiv ℝ ϑ z 1)
  /-- The curve has no other points near. -/
  separated : ∀ q ∉ Pm ∪ Pp, ‖v q - D.value i‖ ≤ ρ →
    u q ∈ (chartAt ℂ (u ((D.disc i).symm 0))).source →
    chartAt ℂ (u ((D.disc i).symm 0)) (u q) ∈ ϑ '' closedBall 0 R →
      ∃ z ∈ closedBall (0 : ℂ) R, q = (D.disc i).symm z

/-- **The coordinate exists** at a branch point, of any small radius. -/
theorem exists_branchCoordinate {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (D : DeformationData v ι κ) {i : ι}
    (hi : 2 ≤ D.order i) : ∃ ϑ R ρ, IsBranchCoordinate J Pm Pp u D i ϑ R ρ := by
  have := h.source.1
  have := h.source.2
  set Φ := D.disc i
  set c₀ := D.value i
  set m := D.order i
  have h0t : (0 : ℂ) ∈ Φ.target := D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
  set q := Φ.symm 0
  have hqs : q ∈ Φ.source := Φ.map_target h0t
  have hqb : q ∉ (𝓡∂ 2).boundary X := D.inside i q hqs
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  have hqe : q ∈ e.source := mem_chart_source _ q
  set s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target}
  have hcurve := (isSimpleCurve_of_isCurve h).isSurfaceCurveOn_param hJ he
  -- the disc read in the coordinate of the source
  set t := Φ.target ∩ Φ.symm ⁻¹' e.source
  have ht : IsOpen t := Φ.isOpen_inter_preimage_symm e.open_source
  have h0 : (0 : ℂ) ∈ t := ⟨h0t, hqe⟩
  set φ := fun z => coord e (Φ.symm z)
  have hφs : MapsTo φ t s := fun z hz => by
    refine ⟨(coord_im_nonneg e _).lt_of_ne' fun h' => D.inside i _ (Φ.map_target hz.1)
      ((coord_im_eq_zero_iff he hz.2).1 h'), (coord_mem_half e hz.2).2⟩
  have hpφ : ∀ z ∈ t, param e (φ z) = Φ.symm z := fun z hz => param_coord e hz.2
  have hφc : ContinuousOn φ t := (continuousOn_coord e).comp
    (Φ.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2
  have hφd : ∀ z ∈ t, HasDerivAt φ (deriv (fun a => Φ (param e a)) (φ z))⁻¹ z := fun z hz => by
    obtain ⟨h1, h2⟩ := D.holomorphic i e he (φ z) (hφs hz).1 (hφs hz).2
      (by rw [hpφ z hz]; exact Φ.map_target hz.1)
    refine HasDerivAt.of_local_left_inverse (hφc.continuousAt (ht.mem_nhds hz))
      h1.hasDerivAt h2 ?_
    filter_upwards [ht.mem_nhds hz] with a ha
    rw [hpφ a ha]
    exact Φ.right_inv ha.1
  have hcomp := hcurve.comp_holomorphic ht
    (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt) hφs
  have hW : ∀ z ∈ t, v (param e (φ z)) = c₀ + z ^ m := fun z hz => by
    rw [hpφ z hz, D.eq_pow i _ (Φ.map_target hz.1), Φ.right_inv hz.1]
  have hU : ∀ z ∈ t, ((u ∘ param e) ∘ φ) z = u (Φ.symm z) := fun z hz =>
    congrArg u (hpφ z hz)
  set c := chartAt ℂ (u q)
  set f := fun z => c (u (Φ.symm z))
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (⇑c ∘ (u ∘ param e) ∘ φ) z = f z := by
    filter_upwards [ht.mem_nhds h0] with z hz
    exact congrArg c (hU z hz)
  have hat := isCurveAt_chart hcomp h0
  rw [hU 0 h0] at hat
  have hfd : fderiv ℝ (⇑c ∘ (u ∘ param e) ∘ φ) 0 = fderiv ℝ f 0 :=
    Filter.EventuallyEq.fderiv_eq hev
  -- the projection to the surface is immersed at the branch point
  have hne : fderiv ℝ f 0 1 ≠ 0 := by
    have hW0 : deriv (v ∘ param e) (φ 0) = 0 := by
      have hz0 := hφs h0
      obtain ⟨h1, -⟩ := D.holomorphic i e he (φ 0) hz0.1 hz0.2 (by rw [hpφ 0 h0]; exact hqs)
      have hv' : (v ∘ param e) =ᶠ[𝓝 (φ 0)] fun a => c₀ + Φ (param e a) ^ m := by
        filter_upwards [((continuousOn_param e).continuousAt
          ((isOpen_preimage_target e).mem_nhds hz0.2)).eventually
            (Φ.open_source.mem_nhds (by rw [hpφ 0 h0]; exact hqs))] with a ha
        exact D.eq_pow i _ ha
      rw [hv'.deriv_eq, deriv_const_add', deriv_fun_pow h1, hpφ 0 h0, Φ.right_inv h0t,
        zero_pow (by omega), mul_zero, zero_mul]
    have himm : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) (φ 0) (1 : ℂ) : ℂ) ≠ 0 :=
      ((h.holomorphic e he).2.2 (φ 0) (hφs h0)).2.resolve_right fun hne => hne hW0
    have hat' := isCurveAt_chart hcurve (hφs h0)
    have hq0 : (u ∘ param e) (φ 0) = u q := congrArg u (hpφ 0 h0)
    rw [hq0] at hat'
    have hd1 : fderiv ℝ (⇑c ∘ u ∘ param e) (φ 0) 1 ≠ 0 := by
      have hm : IsManifold 𝓘(ℝ, ℂ) 1 H.Surface :=
        IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
      have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) (φ 0) :=
        ((hcurve.smooth _ (hφs h0)).contMDiffAt
          (hcurve.isOpen.mem_nhds (hφs h0))).mdifferentiableAt (by simp)
      have hsrc : (u ∘ param e) (φ 0) ∈ c.source := hq0 ▸ mem_chart_source ℂ _
      rw [← mfderiv_eq_fderiv, show (⇑c ∘ u ∘ param e) = extChartAt 𝓘(ℝ, ℂ) (u q) ∘ (u ∘ param e)
        by simp [c], mfderiv_comp (φ 0) (mdifferentiableAt_extChartAt hsrc) hUd]
      show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (u q)) ((u ∘ param e) (φ 0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) (φ 0) (1 : ℂ)) : ℂ) ≠ 0
      intro h0'
      obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ))
        (x := u q) (y := (u ∘ param e) (φ 0)) (by rwa [extChartAt_source])
      rw [← hL] at h0'
      exact himm (L.injective (h0'.trans (map_zero L).symm))
    have hbij := (eventually_bijective_of_ne hat').self_of_nhds hd1
    have hd' := (hφd 0 h0)
    have hcd : fderiv ℝ f 0 = (fderiv ℝ (⇑c ∘ u ∘ param e) (φ 0)).comp
        (fderiv ℝ φ 0) := by
      rw [← hfd]
      exact fderiv_comp (𝕜 := ℝ) 0 (g := ⇑c ∘ u ∘ param e)
        (hat'.smooth.differentiableAt (by norm_num)) (hd'.differentiableAt.restrictScalars ℝ)
    rw [hcd, ContinuousLinearMap.comp_apply]
    intro h0'
    have h1 := hbij.1 (h0'.trans (map_zero (fderiv ℝ (⇑c ∘ u ∘ param e) (φ 0))).symm)
    rw [(hd'.hasFDerivAt.restrictScalars ℝ).fderiv] at h1
    obtain ⟨-, h2⟩ := D.holomorphic i e he (φ 0) (hφs h0).1 (hφs h0).2
      (by rw [hpφ 0 h0]; exact hqs)
    simp at h1
    exact h2 h1
  have hbij : Function.Bijective (fderiv ℝ f 0) := by
    have := (eventually_bijective_of_ne hat).self_of_nhds
    rw [hfd] at this
    exact this hne
  -- the local inverse
  set O := t ∩ (u ∘ Φ.symm) ⁻¹' c.source
  have hUc : ContinuousOn (u ∘ Φ.symm) t :=
    h.continuous.1.comp_continuousOn (Φ.continuousOn_symm.mono inter_subset_left)
  have hO : IsOpen O := hUc.isOpen_inter_preimage ht c.open_source
  have h0O : (0 : ℂ) ∈ O := ⟨h0, mem_chart_source ℂ _⟩
  have hfs : ContDiffOn ℝ ∞ f O := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (u q))).comp
      (hcomp.smooth.mono fun z hz => hz.1) fun z hz => by
        rw [mem_preimage, hU z hz.1]
        exact hz.2).congr fun z hz => (congrArg c (hU z hz.1)).symm
  have hWc : Continuous fun z : ℂ => (c₀ + z ^ m).re :=
    Complex.continuous_re.comp (continuous_const.add (continuous_pow m))
  have hstrip : (c₀ + (0 : ℂ) ^ m).re ∈ Ioo (0 : ℝ) 1 := by
    rw [← hW 0 h0, hpφ 0 h0]
    exact (isSimpleCurve_of_isCurve h).isStripMap.re_mem_Ioo hqb
  set O' := O ∩ (fun z : ℂ => (c₀ + z ^ m).re) ⁻¹' Ioo (0 : ℝ) 1
  have hO' : IsOpen O' := hO.inter (isOpen_Ioo.preimage hWc)
  have heqn : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ f z Complex.I =
      PathCoefficients.coefficients J (u q) ((c₀ + z ^ m).re, f z) (fderiv ℝ f z 1) := by
    have hev' : ∀ᶠ z in 𝓝 (0 : ℂ), (⇑c ∘ (u ∘ param e) ∘ φ) =ᶠ[𝓝 z] f :=
      hev.eventually_nhds
    filter_upwards [hat.equation, hev', ht.mem_nhds h0] with z hz hz' hzt
    rw [hz'.fderiv_eq, hz'.self_of_nhds] at hz
    rw [show (c₀ + z ^ m) = v (param e (φ z)) from (hW z hzt).symm]
    exact hz
  obtain ⟨O₁, hO₁, hO₁o, h0O₁⟩ := _root_.eventually_nhds_iff.1 heqn
  obtain ⟨Θ, h0Θ, hΘU, hΘf, hc1, hc2⟩ :=
    Complex.exists_openPartialHomeomorph_of_injective_fderiv (hO'.inter hO₁o)
      ⟨⟨h0O, hstrip⟩, h0O₁⟩ (hfs.mono (fun z hz => hz.1.1)) hbij.1
  have hΘev : ∀ z ∈ Θ.source, (Θ : ℂ → ℂ) =ᶠ[𝓝 z] f := fun z hz =>
    eventually_of_mem (Θ.open_source.mem_nhds hz) fun a ha => hΘf ha
  have hΘt : Θ.target ⊆ c.target := fun w hw => by
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Θ.source, Θ z = w := ⟨_, Θ.map_target hw, Θ.right_inv hw⟩
    rw [hΘf hz]
    exact c.map_source (hΘU hz).1.1.2
  -- the radii
  obtain ⟨R, hR, hRin, hRs⟩ : ∃ R > 0, R < (D.cut i).rIn ∧ closedBall (0 : ℂ) R ⊆ Θ.source := by
    obtain ⟨R₀, hR₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Θ.open_source.mem_nhds h0Θ)
    exact ⟨min R₀ ((D.cut i).rIn / 2), lt_min hR₀ (half_pos (D.cut i).rIn_pos),
      (min_le_right _ _).trans_lt (half_lt_self (D.cut i).rIn_pos),
      (closedBall_subset_closedBall (min_le_left _ _)).trans hsub⟩
  -- the other points are far
  set N := Φ.source ∩ Φ ⁻¹' ball 0 R
  have hN : IsOpen N := Φ.isOpen_inter_preimage isOpen_ball
  set f' := StripCover.completion v Pm Pp
  have hclosed : IsClosed ((fun r => (f' r, u r)) '' Nᶜ) :=
    (hN.isClosed_compl.isCompact.image
      ((isSimpleCurve_of_isCurve h).isStripMap.continuous_completion.prodMk
        h.continuous.1)).isClosed
  have hmiss : (f' q, u q) ∉ (fun r => (f' r, u r)) '' Nᶜ := by
    rintro ⟨r, hr, hrq⟩
    simp only [Prod.mk.injEq] at hrq
    have hE : q ∉ E := fun hE => hqb (h.punctures.2.1 (.inr hE))
    rw [← eq_of_completion_eq h hrq.2.symm hrq.1.symm hE] at hr
    exact hr ⟨hqs, by simp [q, Φ.right_inv h0t, hR]⟩
  obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := isOpen_prod_iff.1 hclosed.isOpen_compl _ _ hmiss
  have hqP : q ∉ Pm ∪ Pp := fun h' => hqb (h.punctures.2.1 (.inl h'))
  have htd : ContinuousAt StripCover.toDisc c₀ := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (StripCover.exp_add_I_ne_zero ?_)
    have := Ioo_subset_Icc_self hstrip
    rwa [zero_pow (by omega : m ≠ 0), add_zero] at this
  have hvq : v q = c₀ := by
    rw [show q = param e (φ 0) from (hpφ 0 h0).symm, hW 0 h0, zero_pow (by omega : m ≠ 0),
      add_zero]
  have hA' : StripCover.toDisc ⁻¹' A ∈ 𝓝 c₀ := htd.preimage_mem_nhds (hA.mem_nhds (by
    rw [← hvq, ← StripCover.IsStripMap.completion_of_notMem hqP]
    exact hqA))
  obtain ⟨ρ, hρ, hρA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA'
  obtain ⟨R', hR', hR'B⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((hUc.continuousAt (ht.mem_nhds h0)).preimage_mem_nhds (hB.mem_nhds hqB)))
  set R'' := min R R'
  refine ⟨Θ, R'', ρ, ⟨lt_min hR hR', (min_le_left _ _).trans_lt hRin,
    (closedBall_subset_closedBall (min_le_left _ _)).trans hRs⟩, hρ, hΘt,
    fun z hz => ⟨(hΘU hz).1.1.1.1, (hΘU hz).1.1.2, hΘf hz⟩, hc1, hc2,
    fun z hz => ⟨(hΘU hz).1.2, ?_⟩, ?_⟩
  · rw [(hΘev z hz).fderiv_eq, hΘf hz]
    exact hO₁ z (hΘU hz).2
  · rintro r hr hrv hrs ⟨z, hz, hzr⟩
    have hzs : z ∈ Θ.source := hRs (closedBall_subset_closedBall (min_le_left _ _) hz)
    have hur : u r = u (Φ.symm z) := c.injOn hrs (hΘU hzs).1.1.2 (hzr.symm.trans (hΘf hzs))
    have hrN : r ∈ N := by
      by_contra hrN
      refine hAB (mk_mem_prod ?_ ?_) ⟨r, hrN, rfl⟩
      · rw [show f' r = StripCover.toDisc (v r) from StripCover.IsStripMap.completion_of_notMem hr]
        exact hρA (by simpa [dist_eq_norm] using hrv)
      · rw [hur]
        exact hR'B (closedBall_subset_closedBall (min_le_right _ _) hz)
    refine ⟨z, hz, (Φ.left_inv hrN.1).symm.trans (congrArg Φ.symm ?_)⟩
    have hrs' : Φ r ∈ Θ.source := hRs (ball_subset_closedBall hrN.2)
    refine Θ.injOn hrs' hzs ?_
    rw [hΘf hrs', hzr]
    show c (u (Φ.symm (Φ r))) = _
    rw [Φ.left_inv hrN.1]

end BorderedFloer.Strips
