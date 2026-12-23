/-
Perturbed curves are embedded and immersed.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedReference
import Canon.Lemmas.BorderedFloer.CurveBootstrap.CurveLimit
import Canon.Lemmas.BorderedFloer.Strips.Source.Data

/-!
# Late terms of a perturbation are embedded and immersed

By compactness of the source it is enough to look near one point, for injectivity near a pair of
points.  Off the branch points of the deformation the deformed projections are injective nearby,
near a branch point the maps to the surface converge with their derivatives, and at two punctures
at east infinity of one height separation is assumed.

## Main results

* `BorderedFloer.Strips.IsPerturbationFamily.eventually_injOn`: late terms are embedded.
* `BorderedFloer.Strips.IsPerturbationFamily.eventually_immersed`: late terms are immersed.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

/-- A property that holds eventually near every point of a compact space holds eventually
everywhere. -/
theorem eventually_forall_of_compactSpace {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {Q : ℕ → Y → Prop} (h : ∀ y, ∀ᶠ a : ℕ × Y in atTop ×ˢ 𝓝 y, Q a.1 a.2) :
    ∀ᶠ n in atTop, ∀ y, Q n y := by
  choose pa hpa pb hpb hQ using fun y => eventually_prod_iff.1 (h y)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {z | pb y z}) fun y _ => hpb y
  filter_upwards [(eventually_all_finset t).2 fun y _ => hpa y] with n hn z
  obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  exact hQ y (hn y hy) hz

/-- Maps of the plane with uniformly close differentials on a ball are injective there, if these
are bounded below. -/
theorem injOn_of_fderiv_near {f : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s) (hso : IsOpen s)
    {L : ℂ →L[ℝ] ℂ} {c : ℝ} (hc : 0 < c) (hL : ∀ a, c * ‖a‖ ≤ ‖L a‖)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z) (hnear : ∀ z ∈ s, ‖fderiv ℝ f z - L‖ ≤ c / 2) :
    InjOn f s ∧ ∀ z ∈ s, Function.Injective (fderiv ℝ f z) := by
  refine ⟨fun a ha a' ha' h => ?_, fun z hz => (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  · have := hs.norm_image_sub_le_of_norm_fderivWithin_le' (φ := L)
      (fun z hz => (hd z hz).differentiableWithinAt)
      (fun z hz => by rw [fderivWithin_of_isOpen hso hz]; exact hnear z hz) ha ha'
    rw [h, sub_self, zero_sub, norm_neg] at this
    by_contra hne
    nlinarith [hL (a' - a), norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))]
  · by_contra hne
    have h1 := (fderiv ℝ f z - L).le_of_opNorm_le (hnear z hz) a
    rw [sub_apply, ha, zero_sub, norm_neg] at h1
    nlinarith [hL a, norm_pos_iff.2 hne]

/-- Differentials are as near as first iterated differentials. -/
theorem norm_fderiv_sub_le_iterated (f g : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z - fderiv ℝ g z‖ ≤ ‖iteratedFDeriv ℝ 1 f z - iteratedFDeriv ℝ 1 g z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  have := (iteratedFDeriv ℝ 1 f z - iteratedFDeriv ℝ 1 g z).le_opNorm (fun _ : Fin 1 => a)
  simpa [iteratedFDeriv_one_apply] using this

/-- A pair of vectors inducing the orientation spans a non-negative area. -/
theorem area_nonneg_of_pos {a w : ℂ} (h : 0 < ((starRingEnd ℂ) a * w).im) :
    0 ≤ CurveBootstrap.area a w := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
  simp only [CurveBootstrap.area]
  linarith

namespace IsPerturbationFamily

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X]
  {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbationFamily H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

omit [BorderedRiemannSurface X] in
/-- **Convergence with derivatives at a branch point**: near it late maps to the surface are
injective and immersed in the coordinate of the disc. -/
theorem exists_nhds_centre (hd : ∀ᶠ n in atTop, ∀ p ∈ D.inner, SolvesAt H D (P n) (b n) (U n) p)
    (i : ι) (hi : 2 ≤ D.order i) :
    ∃ δ > 0, δ ≤ (D.cut i).rIn ∧ ∀ᶠ n in atTop,
      InjOn (U n ∘ (D.disc i).symm) (ball 0 δ) ∧ ∀ ζ ∈ ball (0 : ℂ) δ,
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ (D.disc i).symm) ζ) := by
  have := hR.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set r := (D.cut i).rIn
  have hr : 0 < r := (D.cut i).rIn_pos
  set c₀ : ℂ := (r : ℂ) * Complex.I
  set O := ball c₀ r
  have hOim : ∀ z ∈ O, 0 < z.im := fun z hz => by
    have h1 := (Complex.abs_im_le_norm (z - c₀)).trans_lt (mem_ball_iff_norm.1 hz)
    have h2 : (z - c₀).im = z.im - r := by simp [c₀]
    linarith [(abs_lt.1 h1).1]
  have hOball : ∀ z ∈ O, z - c₀ ∈ ball (0 : ℂ) r := fun z hz =>
    mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hz)
  set T := D.disc i
  have hT : ∀ ζ ∈ ball (0 : ℂ) r, ζ ∈ T.target := fun ζ hζ => D.closedBall_subset i
    (closedBall_subset_closedBall (D.cut i).rIn_lt_rOut.le (ball_subset_closedBall hζ))
  have hb : Tendsto (fun n => (b n).1 i) atTop (𝓝 0) :=
    (((continuous_apply i).comp continuous_fst).tendsto' (0 : D.Parameter) 0 (by simp)).comp
      hU.tendsto_param
  -- late terms lie over the strip
  obtain ⟨N, hN₀⟩ := eventually_atTop.1
    ((hU.tendsto_param.eventually (D.eventually_re_deform_mem hR.isStripMap)).and hd)
  have hN := fun n hn => (hN₀ n hn).1
  have hsol : ∀ n, ∀ ζ ∈ ball (0 : ℂ) r, SolvesAt H D (P (n + N)) (b (n + N)) (U (n + N))
      (T.symm ζ) := fun n ζ hζ => (hN₀ (n + N) (by omega)).2 _ <| mem_iUnion.2
    ⟨i, T.map_target (hT ζ hζ), by rw [mem_preimage, T.right_inv (hT ζ hζ)]; exact hζ⟩
  set ψ : ℂ → ℂ := fun z => z - c₀
  have hψd : ∀ z, HasFDerivAt ψ (ContinuousLinearMap.id ℝ ℂ) z := fun z =>
    (hasFDerivAt_id z).sub_const c₀
  have hψ : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z := fun z =>
    (contDiff_id.sub contDiff_const).contDiffAt.contMDiffAt
  set Un : ℕ → ℂ → H.Surface := fun n => (U (n + N) ∘ T.symm) ∘ ψ
  set U₀ : ℂ → H.Surface := (u ∘ T.symm) ∘ ψ
  have hsm : ∀ n, ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Un n) z := fun n z hz =>
    ((hsol n _ (hOball z hz)).contMDiffAt_disc i (hOball z hz)).comp z (hψ z)
  have hjoint : ∀ z ∈ O, Tendsto (fun a : ℕ × ℂ => Un a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (U₀ z)) :=
    fun z hz => (hU.tendsto (T.symm (ψ z))).comp
      (((tendsto_add_atTop_nat N).comp tendsto_fst).prodMk
        ((ContinuousAt.comp (x := z) (f := ψ) (T.continuousAt_symm (hT _ (hOball z hz)))
          (hψ z).continuousAt).tendsto.comp
          tendsto_snd))
  have hc₀ : c₀ ∈ O := mem_ball_self hr
  set φ := chartAt ℂ (U₀ c₀)
  have hlimW : TendstoLocallyUniformlyOn
      (fun n z => D.value i + unfolding (D.cut i) (D.order i) ((b (n + N)).1 i) (ψ z))
      (fun z => D.value i + ψ z ^ D.order i) atTop O := by
    refine (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_).tendstoLocallyUniformlyOn
    filter_upwards [(hb.comp (tendsto_add_atTop_nat N)).eventually
      (eventually_dist_unfolding_le (D.cut i) (m := D.order i) (half_pos hε))] with n hn z _
    rw [dist_comm, dist_add_left]
    exact (hn _).trans_lt (half_lt_self hε)
  obtain ⟨ρ, hρ, hρO, hsrc₀, hsm₀, -, hsrc, hlim⟩ :=
    CurveBootstrap.exists_tendsto_derivs_halfPlane (O := O) (U := Un) (U₀ := U₀) (z₀ := c₀)
      (W := fun n z => D.value i + unfolding (D.cut i) (D.order i) ((b (n + N)).1 i) (ψ z))
      (P := fun n => P (n + N)) (φ := φ)
      (hU.tendsto_structure.comp (tendsto_add_atTop_nat N))
      (fun n => (hU.split.2.2 _).1) hU.split.2.1.1
      (fun n t ht a w => by
        rcases eq_or_ne w 0 with rfl | hw
        · simp [CurveBootstrap.area]
        · exact area_nonneg_of_pos (((hU.split.2.2 (n + N)).2 t ht).1 a w hw))
      isOpen_ball
      (fun n => (differentiableOn_const _).add ((differentiableOn_unfolding (D.cut i) _).comp
        (differentiableOn_id.sub_const c₀) fun z hz => hOball z hz))
      hlimW
      (fun n z hz _ => by
        have hmem := hT _ (hOball z hz)
        have := hN (n + N) (by omega) (T.symm (ψ z)) fun h =>
          D.inside i _ (T.map_target hmem) (hR.isStripMap.subset_boundary h)
        rwa [D.deform_of_mem _ (T.map_target hmem), T.right_inv hmem] at this)
      (fun n z hz => (hsm n z hz.1).contMDiffWithinAt)
      (fun n z hz _ => mfderiv_comp_equation
        (T := Complex.I • ContinuousLinearMap.id ℝ ℂ)
        (((hsol n _ (hOball z hz)).contMDiffAt_disc i (hOball z hz)).mdifferentiableAt (by simp))
        (hψd z).differentiableAt (fun a => by simp [(hψd z).fderiv])
        (fun w => by
          have hlin : ∀ A : ℂ →L[ℝ] ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I ∧
              A w = w.re • A 1 + w.im • A Complex.I := fun A => by
            have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
              simp [Complex.real_smul, Complex.re_add_im]
            refine ⟨hw, ?_⟩
            conv_lhs => rw [hw]
            rw [map_add, map_smul, map_smul]
          set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U (n + N) ∘ T.symm) (ψ z)
          have heq := (hsol n _ (hOball z hz)).equation_disc i (hOball z hz)
          set W := D.value i + unfolding (D.cut i) (D.order i) ((b (n + N)).1 i) (ψ z) with hW
          set A : ℂ →L[ℝ] ℂ := P (n + N) W.re (U (n + N) (T.symm (ψ z)))
          have hre : W.re ∈ Icc (0 : ℝ) 1 := by
            have hmem := hT _ (hOball z hz)
            have := hN (n + N) (by omega) (T.symm (ψ z)) fun h =>
              D.inside i _ (T.map_target hmem) (hR.isStripMap.subset_boundary h)
            rwa [D.deform_of_mem _ (T.map_target hmem), T.right_inv hmem] at this
          have hsq : ∀ a, A (A a) = -a := fun a => (hU.split.2.2 (n + N)).1.1 _ hre _ a
          show M (Complex.I * w) = A (M w)
          rw [(hlin M).2, map_add, map_smul, map_smul,
            show M Complex.I = A (M 1) from heq, hsq]
          conv_lhs => rw [(hlin M).1]
          rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, Complex.I_mul_I, map_add, map_smul,
            map_smul, map_neg, show M Complex.I = A (M 1) from heq]))
      (fun z hz _ => (hjoint z hz).comp (tendsto_id.prodMk tendsto_const_nhds))
      hc₀ (hOim c₀ hc₀).le
      ((hjoint c₀ hc₀).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds))
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
      (fun h => absurd h (hOim c₀ hc₀).ne')
  have hsub : ∀ z ∈ ball c₀ ρ, z ∈ O ∧ z ∈ ball c₀ ρ ∩ {z : ℂ | 0 ≤ z.im} ∧
      {z : ℂ | 0 ≤ z.im} ∈ 𝓝 z := fun z hz =>
    ⟨hρO hz, ⟨hz, (hOim z (hρO hz)).le⟩,
      mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (hOim z (hρO hz))) fun a (ha : 0 < a.im) => ha.le⟩
  -- the differential of the limit at the branch point
  have hU₀ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ c₀ ∧
      Function.Injective (fderiv ℝ (φ ∘ U₀) c₀) := by
    have hφd : DifferentiableAt ℝ (φ ∘ U₀) c₀ :=
      ((hsm₀ c₀ (hsub c₀ (mem_ball_self hρ)).2.1).contDiffAt
        (inter_mem (ball_mem_nhds _ hρ) (hsub c₀ (mem_ball_self hρ)).2.2)).differentiableAt
          (by simp)
    have hcont : ContinuousAt U₀ c₀ := ContinuousAt.comp (x := c₀) (f := ψ)
      (hR.continuous.continuousAt.comp (T.continuousAt_symm (hT _ (hOball c₀ hc₀))))
      (hψ c₀).continuousAt
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ c₀ := by
      refine (mdifferentiableAt_iff U₀ c₀).2 ⟨hcont, ?_⟩
      simpa [writtenInExtChartAt, φ, Function.comp_def, chartAt_self_eq] using
        hφd.differentiableWithinAt
    refine ⟨hmd, ?_⟩
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ c₀ = fderiv ℝ (φ ∘ U₀) c₀ := by
      rw [hmd.mfderiv]
      simp [writtenInExtChartAt, φ, Function.comp_def, chartAt_self_eq]
      rfl
    have hinner : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂ => a + c₀) (0 : ℂ) :=
      (differentiableAt_id.add_const c₀).mdifferentiableAt
    have h2 := hR.immersed_centre i hi
    have heq : u ∘ T.symm = U₀ ∘ fun a : ℂ => a + c₀ := by
      funext a; simp [U₀, ψ]
    rw [heq, mfderiv_comp (0 : ℂ) (by simpa using hmd) hinner, mfderiv_eq_fderiv] at h2
    intro a a' haa
    refine h2 ?_
    simp only [fderiv_add_const, fderiv_fun_id]
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ (0 + c₀) a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₀ (0 + c₀) a'
    rw [zero_add]
    exact (DFunLike.congr_fun h1 a).trans (haa.trans (DFunLike.congr_fun h1 a').symm)
  set L := fderiv ℝ (φ ∘ U₀) c₀
  obtain ⟨K, hK, hKL⟩ := LinearMap.exists_antilipschitzWith (L : ℂ →ₗ[ℝ] ℂ)
    (LinearMap.ker_eq_bot.2 hU₀.2)
  set c : ℝ := (K : ℝ)⁻¹
  have hK' : (0 : ℝ) < K := hK
  have hc : 0 < c := inv_pos.2 hK'
  have hL : ∀ a, c * ‖a‖ ≤ ‖L a‖ := fun a => by
    rw [inv_mul_le_iff₀ hK']
    simpa using hKL.le_mul_norm (f := (L : ℂ →ₗ[ℝ] ℂ)) (map_zero _) a
  obtain ⟨δ, hδ, hδρ, hδL⟩ : ∃ δ > 0, δ < ρ ∧
      ∀ z ∈ ball c₀ δ, ‖fderiv ℝ (φ ∘ U₀) z - L‖ ≤ c / 4 := by
    have hcont : ContinuousAt (fun z => fderiv ℝ (φ ∘ U₀) z) c₀ :=
      (((hsm₀ c₀ (hsub c₀ (mem_ball_self hρ)).2.1).contDiffAt
        (inter_mem (ball_mem_nhds _ hρ) (hsub c₀ (mem_ball_self hρ)).2.2)).fderiv_right
          (m := 0) (by simp)).continuousAt
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hcont (c / 4) (by positivity)
    refine ⟨min δ₁ (ρ / 2), lt_min hδ₁ (half_pos hρ),
      (min_le_right _ _).trans_lt (half_lt_self hρ), fun z hz => ?_⟩
    have := h1 (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  have hδr : δ ≤ r := by
    by_contra hlt
    have hmem : c₀ - c₀ ∈ ball c₀ ρ := by
      rw [mem_ball_iff_norm, sub_self, zero_sub, norm_neg, show ‖c₀‖ = r by
        simp [c₀, abs_of_pos hr]]
      linarith
    have := hOim _ (hρO hmem)
    simp at this
  have huni := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall c₀ δ)).1
      ((hlim 1).mono fun z hz => (hsub z (closedBall_subset_ball hδρ hz)).2.1))
    (c / 4) (by positivity)
  refine ⟨δ, hδ, hδr, ?_⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [huni, hsrc] with n hn hnsrc
  have hδmem : ∀ z ∈ ball c₀ δ, z ∈ O ∧ Un n z ∈ φ.source ∧ {z : ℂ | 0 ≤ z.im} ∈ 𝓝 z :=
    fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hsub z (ball_subset_ball hδρ.le hz)
      exact ⟨h1, hnsrc h2, h3⟩
  have hdiff : ∀ z ∈ ball c₀ δ, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (Un n z) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Un n) z := fun z hz =>
    ⟨mdifferentiableAt_atlas (chart_mem_atlas _ _) (hδmem z hz).2.1,
      (hsm n z (hδmem z hz).1).mdifferentiableAt (by simp)⟩
  obtain ⟨hinj, himm⟩ := injOn_of_fderiv_near (f := φ ∘ Un n) (convex_ball c₀ δ) isOpen_ball hc hL
    (fun z hz => mdifferentiableAt_iff_differentiableAt.1 ((hdiff z hz).1.comp z (hdiff z hz).2))
    fun z hz => by
      have h1 := hn z (ball_subset_closedBall hz)
      rw [dist_eq_norm, norm_sub_rev] at h1
      have hat : ∀ f : ℂ → ℂ, iteratedFDerivWithin ℝ 1 f {z : ℂ | 0 ≤ z.im} z =
          iteratedFDeriv ℝ 1 f z := fun f => by
        rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_inter (u := univ ∩ _)
          (s := univ) (by simpa using (hδmem z hz).2.2), univ_inter, univ_inter]
      rw [hat, hat] at h1
      linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (φ ∘ Un n) z)
        (fderiv ℝ (φ ∘ U₀) z) L, norm_fderiv_sub_le_iterated (φ ∘ Un n) (φ ∘ U₀) z, hδL z hz]
  have hz : ∀ ζ ∈ ball (0 : ℂ) δ, ζ + c₀ ∈ ball c₀ δ ∧ ψ (ζ + c₀) = ζ := fun ζ hζ =>
    ⟨by simpa [mem_ball_iff_norm] using hζ, by simp [ψ]⟩
  refine ⟨fun a ha a' ha' h => add_right_cancel (hinj (hz a ha).1 (hz a' ha').1 ?_),
    fun ζ hζ => ?_⟩
  · show φ (U (n + N) (T.symm (ψ (a + c₀)))) = φ (U (n + N) (T.symm (ψ (a' + c₀))))
    rw [(hz a ha).2, (hz a' ha').2]
    exact congrArg φ h
  · obtain ⟨hz1, hz2⟩ := hz ζ hζ
    have h2 := himm _ hz1
    have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U (n + N) ∘ T.symm) (ψ (ζ + c₀)) :=
      ((hsol n _ (hOball _ (hδmem _ hz1).1)).contMDiffAt_disc i
        (hOball _ (hδmem _ hz1).1)).mdifferentiableAt (by simp)
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hdiff _ hz1).1 (hdiff _ hz1).2,
      mfderiv_comp _ hTd (hψd _).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      (hψd _).fderiv, hz2] at h2
    exact Function.Injective.of_comp h2

omit [BorderedRiemannSurface X] in
/-- At the ends the heights of late deformed projections are large. -/
theorem eventually_height {p : X} :
    (p ∈ Pm → ∀ R : ℝ, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∉ Pm ∪ Pp →
        (D.deform (b a.1) a.2).im < R) ∧
    (p ∈ Pp → ∀ R : ℝ, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∉ Pm ∪ Pp →
        R < (D.deform (b a.1) a.2).im) := by
  have hdist := hU.tendsto_param.eventually (D.eventually_dist_deform_le one_pos)
  have him : ∀ {a : ℕ × X}, (∀ p, dist (D.deform (b a.1) p) (v p) ≤ 1) →
      |(D.deform (b a.1) a.2).im - (v a.2).im| ≤ 1 := fun {a} h => by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact h a.2)
  constructor
  · intro hp R
    filter_upwards [tendsto_fst.eventually hdist, tendsto_snd.eventually
      (eventually_nhdsWithin_iff.1 ((hR.isStripMap.tendsto_bot p hp).eventually_lt_atBot (R - 1)))]
      with a ha hlow hn
    linarith [(abs_le.1 (him ha)).2, hlow fun h => hn (Or.inl (h ▸ hp))]
  · intro hp R
    filter_upwards [tendsto_fst.eventually hdist, tendsto_snd.eventually
      (eventually_nhdsWithin_iff.1 ((hR.isStripMap.tendsto_top p hp).eventually_gt_atTop (R + 1)))]
      with a ha hhigh hn
    linarith [(abs_le.1 (him ha)).1, hhigh fun h => hn (Or.inr (h ▸ hp))]

/-- Near every point late deformed projections are injective or late maps to the surface are. -/
theorem exists_nhds_injOn (hd : ∀ᶠ n in atTop, ∀ q ∈ D.inner, SolvesAt H D (P n) (b n) (U n) q)
    (p : X) : ∃ N ∈ 𝓝 p, ∀ᶠ n in atTop,
    InjOn (D.deform (b n)) (N \ (Pm ∪ Pp)) ∨ InjOn (U n) N ∧
      ∃ i, N ⊆ (D.disc i).source ∩ D.disc i ⁻¹' ball 0 (D.cut i).rIn ∧
        ∀ r ∈ N, Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ (D.disc i).symm) (D.disc i r)) := by
  by_cases h : ∀ i, p ∈ (D.disc i).source → D.disc i p = 0 → D.order i = 1
  · obtain ⟨N, hN, hev⟩ := D.exists_injOn_deform hR.isStripMap h
    exact ⟨N, hN, (hU.tendsto_param.eventually hev).mono fun n hn => .inl hn⟩
  · push Not at h
    obtain ⟨i, hp, hp0, hi⟩ := h
    obtain ⟨δ, hδ, hδr, hev⟩ := hU.exists_nhds_centre hR hd i (by
      have := D.order_pos i
      omega)
    refine ⟨(D.disc i).source ∩ D.disc i ⁻¹' ball 0 δ, inter_mem
      ((D.disc i).open_source.mem_nhds hp) (((D.disc i).continuousAt hp).preimage_mem_nhds
        (by rw [hp0]; exact ball_mem_nhds _ hδ)), hev.mono fun n hn => .inr ⟨?_, i,
      fun r hr => ⟨hr.1, ball_subset_ball hδr hr.2⟩, fun r hr => hn.2 _ hr.2⟩⟩
    intro a ha a' ha' heq
    exact (D.disc i).injOn ha.1 ha'.1 (hn.1 ha.2 ha'.2 (by
      simpa [Function.comp_apply, (D.disc i).left_inv ha.1, (D.disc i).left_inv ha'.1] using heq))

/-- **Late terms are embedded**, if they separate the points near two punctures at east infinity
of one height. -/
theorem eventually_injOn (hd : ∀ᶠ n in atTop, ∀ q ∈ D.inner, SolvesAt H D (P n) (b n) (U n) q)
    (hsep : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → v q = v q' →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E' a.1 → a.2.2 ∉ E' a.1 →
        D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 → U a.1 a.2.1 ≠ U a.1 a.2.2) :
    ∀ᶠ n in atTop, InjOn (fun q => (U n q, D.deform (b n) q)) (Pm ∪ Pp ∪ E' n)ᶜ := by
  have := hR.source.1
  have : T2Space H.Surface := RiemannSurface.toT2Space
  suffices ∀ᶠ n in atTop, ∀ a : X × X, a.1 ∉ Pm ∪ Pp ∪ E' n → a.2 ∉ Pm ∪ Pp ∪ E' n →
      U n a.1 = U n a.2 → D.deform (b n) a.1 = D.deform (b n) a.2 → a.1 = a.2 from
    this.mono fun n hn a ha a' ha' h => hn (a, a') ha ha' (congrArg Prod.fst h)
      (congrArg Prod.snd h)
  refine eventually_forall_of_compactSpace fun ⟨p, p'⟩ => ?_
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (p, p'))
      (atTop ×ˢ 𝓝 p) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (p, p') p rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (p, p'))
      (atTop ×ˢ 𝓝 p') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (p, p') p' rfl).comp tendsto_snd)
  by_cases hpp : p = p'
  · obtain rfl := hpp
    obtain ⟨N, hN, hev⟩ := hU.exists_nhds_injOn hR hd p
    filter_upwards [tendsto_fst.eventually hev, tendsto_snd.eventually
      (prod_mem_nhds hN hN)] with a ha hmem h1 h2 hu hd
    rcases ha with ha | ha
    · exact ha ⟨hmem.1, fun h => h1 (.inl h)⟩ ⟨hmem.2, fun h => h2 (.inl h)⟩ hd
    · exact ha.1 hmem.1 hmem.2 hu
  by_cases hu : u p = u p'
  swap
  · filter_upwards [(((hU.tendsto p).comp hfst).prodMk_nhds
      ((hU.tendsto p').comp hsnd)).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hu)] with a ha _ _ h _
    exact absurd h ha
  -- the values agree
  by_cases hP : p ∈ Pm ∪ Pp ∨ p' ∈ Pm ∪ Pp
  · have hE : p ∉ E ∧ p' ∉ E := by
      constructor <;> intro h <;> rcases hP with hP | hP
      · exact disjoint_left.1 hR.punctures.2.2.2 hP h
      · exact disjoint_left.1 hR.punctures.2.2.2 hP
          ((hR.eq_puncture_iff p').1 (hu ▸ (hR.eq_puncture_iff p).2 h))
      · exact disjoint_left.1 hR.punctures.2.2.2 hP
          ((hR.eq_puncture_iff p).1 (hu.trans ((hR.eq_puncture_iff p').2 h)))
      · exact disjoint_left.1 hR.punctures.2.2.2 hP h
    obtain ⟨hinjm, hinjp⟩ : InjOn u Pm ∧ InjOn u Pp := ⟨hR.asymptotic.1.1, hR.asymptotic.2.1⟩
    -- one of them is an end; the heights differ
    obtain ⟨R, hR1, hR2⟩ | ⟨R, hR1, hR2⟩ : (∃ R : ℝ,
        (∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∉ Pm ∪ Pp → (D.deform (b a.1) a.2).im < R) ∧
        ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p', a.2 ∉ Pm ∪ Pp → R < (D.deform (b a.1) a.2).im) ∨
      ∃ R : ℝ,
        (∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∉ Pm ∪ Pp → R < (D.deform (b a.1) a.2).im) ∧
        ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p', a.2 ∉ Pm ∪ Pp → (D.deform (b a.1) a.2).im < R := by
      have hbd : ∀ {q : X}, q ∉ Pm ∪ Pp →
          (∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, (D.deform (b a.1) a.2).im < (v q).im + 1) ∧
          ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, (v q).im - 1 < (D.deform (b a.1) a.2).im :=
        fun {q} hq =>
          let h := (Complex.continuous_im.tendsto _).comp
            (D.tendsto_deform hR.isStripMap hU.tendsto_param hq)
          ⟨h.eventually (eventually_lt_nhds (lt_add_one _)),
            h.eventually (eventually_gt_nhds (sub_one_lt _))⟩
      obtain ⟨low, high⟩ := hU.eventually_height hR (p := p)
      obtain ⟨low', high'⟩ := hU.eventually_height hR (p := p')
      rcases em (p ∈ Pm) with h1 | h1
      · refine .inl ?_
        rcases em (p' ∈ Pm) with h2 | h2
        · exact absurd (hinjm h1 h2 hu) hpp
        · rcases em (p' ∈ Pp) with h3 | h3
          · exact ⟨0, low h1 0, high' h3 0⟩
          · exact ⟨(v p').im - 1, low h1 _, (hbd fun h => h.elim h2 h3).2.mono fun a h _ => h⟩
      · rcases em (p ∈ Pp) with h1' | h1'
        · refine .inr ?_
          rcases em (p' ∈ Pp) with h2 | h2
          · exact absurd (hinjp h1' h2 hu) hpp
          · rcases em (p' ∈ Pm) with h3 | h3
            · exact ⟨0, high h1' 0, low' h3 0⟩
            · exact ⟨(v p').im + 1, high h1' _,
                (hbd fun h => h.elim h3 h2).1.mono fun a h _ => h⟩
        · rcases hP.resolve_left (fun h => h.elim h1 h1') with h2 | h2
          · exact .inr ⟨(v p).im - 1, (hbd fun h => h.elim h1 h1').2.mono fun a h _ => h,
              low' h2 _⟩
          · exact .inl ⟨(v p).im + 1, (hbd fun h => h.elim h1 h1').1.mono fun a h _ => h,
              high' h2 _⟩
    all_goals
      filter_upwards [hfst.eventually hR1, hsnd.eventually hR2] with a h1 h2 hn1 hn2 _ hd
      exact absurd (congrArg Complex.im hd) (by
        linarith [h1 fun h => hn1 (Or.inl h), h2 fun h => hn2 (Or.inl h)])
  push Not at hP
  by_cases hv : v p = v p'
  swap
  · filter_upwards [(((D.tendsto_deform hR.isStripMap hU.tendsto_param hP.1).comp hfst).prodMk_nhds
      ((D.tendsto_deform hR.isStripMap hU.tendsto_param hP.2).comp hsnd)).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hv)] with a ha _ _ _ h
    exact absurd h ha
  have hE : p ∈ E ↔ p' ∈ E := by rw [← hR.eq_puncture_iff, ← hR.eq_puncture_iff, hu]
  by_cases hpE : p ∈ E
  swap
  · exact absurd (hR.embedded (fun h => h.elim hP.1 hpE) (fun h => h.elim hP.2 (hE.not.1 hpE))
      (Prod.ext hu hv)) hpp
  filter_upwards [hsep p hpE p' (hE.1 hpE) hpp hv] with a ha h1 h2 hUU hd
  exact absurd hUU (ha (fun h => h1 (.inr h)) (fun h => h2 (.inr h)) hd)

omit hU in
/-- Where the deformed projection is injective nearby or the map to the surface is immersed in
the coordinate of a disc, the curve is immersed in an adapted chart. -/
theorem immersed_of_local {n : ℕ} (hreg : D.IsRegular (b n))
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp)
    {e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he' : e' ∈ C.atlas) {z : ℂ}
    (hz : 0 < z.im) (ht : ofComplex z ∈ e'.target)
    (hsol : SolvesAt H D (P n) (b n) (U n) (param e' z))
    (hn : ∀ r : X, r ∉ Pm ∪ Pp →
      (∃ N ∈ 𝓝 r, InjOn (D.deform (b n)) N) ∨ ∃ i, r ∈ (D.disc i).source ∧
        D.disc i r ∈ ball (0 : ℂ) (D.cut i).rIn ∧
        Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ (D.disc i).symm) (D.disc i r))) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e') z (1 : ℂ) : ℂ) ≠ 0 ∨
      deriv (fun a => D.deform (b n) (param e' a)) z ≠ 0 := by
  have hmax : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := hC.subset_maximalAtlas he'
  have hnb : param e' z ∉ (𝓡∂ 2).boundary X := fun h => by
    have := (coord_im_eq_zero_iff_of_mem_maximalAtlas hmax (e'.map_target ht)).2 h
    rw [show coord e' (e'.symm (ofComplex z)) = z from coord_param e' ⟨hz.le, ht⟩] at this
    exact hz.ne' this
  have hnP : param e' z ∉ Pm ∪ Pp := fun h => hnb (hR.isStripMap.subset_boundary h)
  rcases hn _ hnP with ⟨N, hN, hinj⟩ | ⟨i, hmem, hball, himm⟩
  · exact .inr (@StripCover.IsStripMap.deriv_ne_zero_of_injOn X _ C hC.surface _ _ _ hvC e' he' z
      hz ht N hN hinj)
  refine .inl fun h0 => ?_
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e') z
  have hMI : M Complex.I = 0 := by
    rw [show M Complex.I = _ from hsol.equation_adapted hR.isStripMap hreg hC he' hz ht]
    exact (congrArg _ h0).trans (map_zero _)
  have hM : M = 0 := ContinuousLinearMap.ext fun w => by
    rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.real_smul, Complex.re_add_im],
      map_add, map_smul, map_smul, show M 1 = 0 from h0, hMI]
    simp
  obtain ⟨e, he, z₁, hz₁, ht₁, hp₁, hc₁, hψ, -, hev⟩ :=
    IsPerturbation.exists_disc_change (H := H) (D := D) i hball
  rw [(D.disc i).left_inv hmem] at hp₁ hc₁
  have hsrc : ofComplex z₁ ∈ (e.symm ≫ₕ e').source := ⟨ht₁, by
    show param e z₁ ∈ e'.source
    rw [hp₁]
    exact e'.map_target ht⟩
  set T := {a : ℂ | 0 < a.im ∧ ofComplex a ∈ (e.symm ≫ₕ e').source}
  have hTn : T ∈ 𝓝 z₁ := (isOpen_inner e e').mem_nhds ⟨hz₁, hsrc⟩
  have hχ : DifferentiableAt ℝ (fun a => coord e' (param e a)) z₁ :=
    ((contDiffOn_change (IsManifold.subset_maximalAtlas he) hmax).contDiffAt hTn).differentiableAt
      (by simp)
  set ψ := fun a => coord e ((D.disc i).symm a)
  set χ := fun a => coord e' (param e a)
  have hζ : χ (ψ (D.disc i (param e' z))) = z := by
    show coord e' (param e (coord e ((D.disc i).symm (D.disc i (param e' z))))) = z
    rw [(D.disc i).left_inv hmem, hc₁, hp₁, coord_param e' ⟨hz.le, ht⟩]
  have hψ1 : ψ (D.disc i (param e' z)) = z₁ := by
    show coord e ((D.disc i).symm (D.disc i (param e' z))) = z₁
    rw [(D.disc i).left_inv hmem, hc₁]
  have hfac : U n ∘ (D.disc i).symm =ᶠ[𝓝 (D.disc i (param e' z))]
      (U n ∘ param e') ∘ (χ ∘ ψ) := by
    refine (hev (U n)).trans ?_
    filter_upwards [hψ.continuousAt.eventually_mem (show T ∈ 𝓝 (ψ _) by rw [hψ1]; exact hTn)]
      with a ha
    show U n (param e (ψ a)) = U n (param e' (coord e' (param e (ψ a))))
    rw [param_coord e' (show param e (ψ a) ∈ e'.source from ha.2.2)]
  have hχψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (χ ∘ ψ) (D.disc i (param e' z)) :=
    (DifferentiableAt.comp _ (by rw [hψ1]; exact hχ)
      (hψ.differentiableAt (by simp))).mdifferentiableAt
  have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e')
      ((χ ∘ ψ) (D.disc i (param e' z))) := by
    rw [Function.comp_apply, hζ]
    exact (hsol.contMDiffAt_adapted hC he' hz ht).mdifferentiableAt (by simp)
  have hz0 : ∀ a, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ (D.disc i).symm) (D.disc i (param e' z)) a =
      0 := fun a => by
    rw [hfac.mfderiv_eq, mfderiv_comp _ hUd hχψ]
    have hM' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e') ((χ ∘ ψ) (D.disc i (param e' z))) = 0 := by
      rw [Function.comp_apply, hζ]
      exact hM
    rw [hM']
    rfl
  exact one_ne_zero (α := ℂ) (himm ((hz0 (1 : ℂ)).trans (hz0 (0 : ℂ)).symm))

/-- **Late terms are immersed** where they solve the equation. -/
theorem eventually_immersed
    (hd : ∀ᶠ n in atTop, ∀ q ∈ D.inner, SolvesAt H D (P n) (b n) (U n) q) :
    ∀ᶠ n in atTop, ∀ C : ChartedSpace (EuclideanHalfSpace 2) X,
    IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)) →
    @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp →
    ∀ e' ∈ C.atlas, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e'.target →
      @SolvesAt k Z H X _ cs v ι κ _ D (P n) (b n) (U n) (param e' z) →
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e') z (1 : ℂ) : ℂ) ≠ 0 ∨
        deriv (fun a => @DeformationData.deform X _ cs v ι κ _ D (b n) (param e' a)) z ≠ 0 := by
  have := hR.source.1
  have h1 : ∀ᶠ n in atTop, ∀ r : X, r ∉ Pm ∪ Pp →
      (∃ N ∈ 𝓝 r, InjOn (D.deform (b n)) N) ∨ ∃ i, r ∈ (D.disc i).source ∧
        D.disc i r ∈ ball (0 : ℂ) (D.cut i).rIn ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ (D.disc i).symm) (D.disc i r)) := by
    refine eventually_forall_of_compactSpace fun p => ?_
    obtain ⟨N, hN, hev⟩ := hU.exists_nhds_injOn hR hd p
    filter_upwards [tendsto_fst.eventually hev,
      tendsto_snd.eventually (eventually_eventually_nhds.2 hN)] with a ha hNr hP
    rcases ha with ha | ⟨-, i, hsub, himm⟩
    · exact .inl ⟨_, inter_mem hNr (hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hP), ha⟩
    · exact .inr ⟨i, (hsub hNr.self_of_nhds).1, (hsub hNr.self_of_nhds).2,
        himm _ hNr.self_of_nhds⟩
  filter_upwards [h1, hU.tendsto_param.eventually D.eventually_regular]
    with n hn hreg C hC hvC e' he' z hz ht hsol
  exact @immersed_of_local k Z H X _ C cs _ v ι κ _ _ D u Pm Pp E P b U x y ρs hR n hreg
    hC hvC e' he' z hz ht hsol hn

end IsPerturbationFamily

end BorderedFloer.Strips
