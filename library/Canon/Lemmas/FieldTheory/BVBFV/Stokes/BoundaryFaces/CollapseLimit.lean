/-
A collapse at the boundary in the chart at its own point, at scale zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Limit
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Sectors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.MovingForms
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The factors of a collapse at scale zero

In the chart at the point of collapse the normalised configuration of a collapse has the scale
itself as first coordinate, so its differential has a limit at scale zero, given by the second
derivative of the change to that chart.  So each point of the collapse tends with its differential
to the point of collapse moving along the boundary, and each factor of the collapsing subgraph has
a limit.

## Main results

* `BVBFV.exists_tendsto_fderiv_normalise`: the differential of the normalised configuration.
* `BVBFV.tendstoWithDeriv_collapse`: the points and their differentials.
* `BVBFV.exists_contDiffOn_tendsto_actualForm`: the factors of the collapsing subgraph.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m : ℕ}

/-- In finite dimension linear maps tend to a limit if their values do. -/
theorem tendsto_clm_of_apply {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {l : Filter α} {f : α → E →L[ℝ] F} {g : E →L[ℝ] F}
    (h : ∀ x, Tendsto (fun t => f t x) l (𝓝 (g x))) : Tendsto f l (𝓝 g) := by
  let b := Module.finBasis ℝ E
  let ev : (E →L[ℝ] F) →ₗ[ℝ] Fin (finrank ℝ E) → F :=
    LinearMap.pi fun i => (ContinuousLinearMap.apply ℝ F (b i)).toLinearMap
  have hinj : LinearMap.ker ev = ⊥ := LinearMap.ker_eq_bot'.2 fun φ hφ =>
    ContinuousLinearMap.coe_injective (b.ext fun i => congrFun hφ i)
  exact (LinearMap.isClosedEmbedding_of_injective hinj).isInducing.tendsto_nhds_iff.2
    (tendsto_pi_nhds.2 fun i => h (b i))

/-- The normalised configuration of points given by coordinates of a collapse. -/
theorem normalise_masterPoint {W : Type*} (X : W → ℝ × FaceSpace n k' m) {w : W}
    (h : (X w).1 ≠ 0) : normalise (fun a w => masterPoint a (X w)) w = X w := by
  have h0 : masterPoint (Sum.inl (0 : Fin (k' + 1))) (X w) =
      horizontalLift n (X w).2.1 + (X w).1 • EuclideanSpace.single 0 1 := by
    simp [masterPoint, pointPosition, boundaryRelative]
  have hh : horizontalPart (horizontalLift n (X w).2.1 +
      (X w).1 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) = (X w).2.1 := by
    ext i
    simp [horizontalPart, Fin.succ_ne_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun v => ?_) (funext fun b => ?_)))
  · simp [normalise, h0]
  · simp only [normalise, h0, hh]
  · simp [normalise, hh, masterPoint, pointPosition, boundaryRelative, h]
  · have hb : horizontalPart (masterPoint (Sum.inr b) (X w)) =
        (X w).2.1 + (X w).1 • (X w).2.2.2 b := by
      rw [masterPoint_inr, horizontalPart_horizontalLift]
      rfl
    simp [normalise, h0, hh, hb, h]

variable {P : PolarisedManifold n} {y : P.N} {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl)
  {u : ConfigurationVector n k' m} (hu : ∀ v, 0 < u.1 v 0)

variable (P) in
/-- The foot of a moved base point in the chart at the point of collapse. -/
abbrev footCoord (y : P.N) (h : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  boundaryCoord P y (collapseBase y h)

/-- The foot is smooth, with differential the frame of the chart. -/
theorem contDiffAt_footCoord :
    ContDiffAt ℝ ∞ (footCoord P y) 0 ∧ fderiv ℝ (footCoord P y) 0 = boundaryFrame P y y := by
  obtain ⟨h1, h2⟩ := contDiffAt_boundaryCoord_symm (P := P) (y := y) (y₀ := y)
    (mem_extChartAt_source _)
  rw [← add_zero (extChartAt (𝓡 n) y y)] at h1 h2
  refine ⟨h1.comp 0 (contDiffAt_const.add contDiffAt_id), ?_⟩
  exact ((hasFDerivAt_comp_add_left _).2 (h1.differentiableAt (by simp)).hasFDerivAt).fderiv.trans h2

include hincl hu

/-- The points of a collapse in the chart at its own point, near positive small scales. -/
theorem eventually_collapseCoord_eq :
    ∀ᶠ x in 𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, (0, u)),
      ∀ a, collapseCoord y y G x.1 a x.2 = masterPoint a
        (x.1, (footCoord P y x.2.1, (fun v => collapseLift P y (x.2.2.1 v),
          fun b => x.1⁻¹ • (footCoord P y (x.2.1 + x.1 • x.2.2.2 b) - footCoord P y x.2.1)))) := by
  have hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := mem_extChartAt_source _
  have hc : ContinuousAt (fun h => P.incl (collapseBase y h)) (0 : EuclideanSpace ℝ (Fin n)) :=
    P.smooth_incl.continuous.continuousAt.comp continuousAt_collapseBase
  have hs : ∀ᶠ x in 𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, (0, u)),
      P.incl (collapseBase y x.2.1) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := by
    refine (((continuous_fst.comp continuous_snd).tendsto
      ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), u))).mono_left nhdsWithin_le_nhds).eventually
        (hc.preimage_mem_nhds ?_)
    rw [collapseBase_zero]
    exact extChartAt_source_mem_nhds _
  filter_upwards [eventually_collapse (y₀ := y) (G := G) hy hincl hu, hs, self_mem_nhdsWithin]
    with x hx hsx (ht : 0 < x.1)
  rintro (v | b)
  · rw [collapseCoord, collapseMap_inl hincl,
      (extChartAt (𝓡∂ (n + 1)) (P.incl y)).right_inv (hx.2 v).1, bulkCoord, extChartAt_incl hsx]
    obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
    · have he : collapseLift P y (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
        have : horizontalPart (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 0 := by
          ext i; simp [horizontalPart, Fin.succ_ne_zero]
        simp [collapseLift, this]
      simp [masterPoint, pointPosition, boundaryRelative, he]
    · simp [masterPoint, pointPosition, boundaryRelative]
  · have hs' : P.incl (collapseBase y (x.2.1 + x.1 • x.2.2.2 b)) ∈
        (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := hx.1 (Sum.inr b)
    rw [collapseCoord, collapseMap_inr, extChartAt_incl hs', masterPoint_inr]
    simp [boundaryPosition, ht.ne', footCoord]

omit hu in
/-- **The differential of the normalised configuration has a limit at scale zero**, smooth in the
relative positions. -/
theorem exists_tendsto_fderiv_normalise :
    ∃ D : ConfigurationVector n k' m → FaceSpace n k' m →L[ℝ] ℝ × FaceSpace n k' m,
      ContDiff ℝ ∞ D ∧ ∀ u : ConfigurationVector n k' m, (∀ v, 0 < u.1 v 0) →
        Tendsto (fun t => fderiv ℝ (normalise (collapseCoord y y G t))
          ((0 : EuclideanSpace ℝ (Fin n)), u)) (𝓝[>] 0) (𝓝 (D u)) ∧
        (∀ b, (D u b).1 = 0 ∧ (D u b).2.1 = boundaryFrame P y y b.1) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (normalise (collapseCoord y y G t))
          ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  obtain ⟨hf, hf0⟩ := contDiffAt_footCoord (P := P) (y := y)
  set f := footCoord P y
  set T := boundaryFrame P y y
  have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) 0 :=
    ((hf.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  set D2 := fderiv ℝ (fderiv ℝ f) 0
  let π : Fin m → FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin n) := fun b =>
    ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let rel : FaceSpace n k' m →L[ℝ] (Fin k' → EuclideanSpace ℝ (Fin (n + 1))) :=
    ContinuousLinearMap.pi fun v => (collapseLift P y).comp
      (((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  let D : ConfigurationVector n k' m → FaceSpace n k' m →L[ℝ] ℝ × FaceSpace n k' m := fun u =>
    (0 : FaceSpace n k' m →L[ℝ] ℝ).prod
      ((T.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (rel.prod (ContinuousLinearMap.pi fun b =>
        (D2 (u.2 b)).comp (ContinuousLinearMap.fst ℝ _ _) + T.comp (π b))))
  have hD : ContDiff ℝ ∞ D := contDiff_clm_apply_iff.2 fun x =>
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_pi.2 fun b =>
      (((D2.contDiff.comp ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) b).comp
        contDiff_snd)).clm_apply contDiff_const).add contDiff_const))))
  refine ⟨D, hD, fun u hu => ?_⟩
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  -- the formula near positive small scales
  let Ξ : ℝ → FaceSpace n k' m → ℝ × FaceSpace n k' m := fun t z =>
    (t, (f z.1, (fun v => collapseLift P y (z.2.1 v),
      fun b => t⁻¹ • (f (z.1 + t • z.2.2 b) - f z.1))))
  have hline : Tendsto (fun t : ℝ => (t, w)) (𝓝[>] 0)
      (𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, w)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hnorm : ∀ᶠ t in 𝓝[>] (0 : ℝ), normalise (collapseCoord y y G t) =ᶠ[𝓝 w] Ξ t := by
    filter_upwards [hline.eventually ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen
      (isOpen_lt continuous_const continuous_fst)).2 (eventually_collapseCoord_eq (y := y) hincl hu)),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    filter_upwards [(Continuous.tendsto' (continuous_const.prodMk continuous_id) w (t, w)
      rfl).eventually ht] with z hz
    rw [← normalise_masterPoint (Ξ t) (w := z) ht0.ne']
    simp only [id] at hz
    simp only [normalise, hz, Ξ, f]
  -- the differential of the formula
  let Dt : ℝ → FaceSpace n k' m →L[ℝ] ℝ × FaceSpace n k' m := fun t =>
    (0 : FaceSpace n k' m →L[ℝ] ℝ).prod
      (((fderiv ℝ f 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (rel.prod (ContinuousLinearMap.pi fun b => t⁻¹ •
        ((fderiv ℝ f (t • u.2 b)).comp (ContinuousLinearMap.fst ℝ _ _ + t • π b) -
          (fderiv ℝ f 0).comp (ContinuousLinearMap.fst ℝ _ _)))))
  have hsmall : ∀ b, Tendsto (fun t : ℝ => t • u.2 b) (𝓝[>] 0) (𝓝 0) := fun b =>
    (Continuous.tendsto' (continuous_id.smul continuous_const) _ _ (zero_smul ℝ _)).mono_left
      nhdsWithin_le_nhds
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasFDerivAt (Ξ t) (Dt t) w := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b, DifferentiableAt ℝ f (t • u.2 b) :=
      eventually_all.2 fun b => (hsmall b).eventually
        (((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun z hz =>
          hz.differentiableAt one_ne_zero)
    filter_upwards [h1] with t ht
    have hfst : HasFDerivAt (fun z : FaceSpace n k' m => f z.1)
        ((fderiv ℝ f 0).comp (ContinuousLinearMap.fst ℝ _ _)) w :=
      HasFDerivAt.comp (f := Prod.fst) (g := f) w (hf.differentiableAt (by simp)).hasFDerivAt
        hasFDerivAt_fst
    refine (hasFDerivAt_const t w).prodMk (hfst.prodMk (rel.hasFDerivAt.prodMk
      (hasFDerivAt_pi.2 fun b => ?_)))
    have hb : HasFDerivAt (fun z : FaceSpace n k' m => f (z.1 + t • z.2.2 b))
        ((fderiv ℝ f (t • u.2 b)).comp (ContinuousLinearMap.fst ℝ _ _ + t • π b)) w := by
      have hg : HasFDerivAt f (fderiv ℝ f (t • u.2 b))
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (ConfigurationVector n k' m) +
            t • π b) w) := by
        simpa [w, π] using (ht b).hasFDerivAt
      exact hg.comp w (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (ConfigurationVector n k' m) + t • π b).hasFDerivAt
    exact (hb.sub hfst).const_smul t⁻¹
  have hlim : Tendsto Dt (𝓝[>] 0) (𝓝 (D u)) := by
    refine tendsto_clm_of_apply fun x => ?_
    simp only [Dt, D, ContinuousLinearMap.prod_apply, zero_apply, hf0,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', Function.comp_apply]
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun b => ?_)))
    have hD2 : Tendsto (fun t : ℝ => t⁻¹ • (fderiv ℝ f (t • u.2 b) - fderiv ℝ f 0) x.1)
        (𝓝[>] 0) (𝓝 (D2 (u.2 b) x.1)) := by
      have hl : HasDerivAt (fun t : ℝ => t • u.2 b) (u.2 b) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (u.2 b)
      have h2 := (hf'.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).tendsto_slope.mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
      refine (((ContinuousLinearMap.apply ℝ _ x.1).continuous.tendsto _).comp h2).congr' ?_
      filter_upwards with t
      simp [slope_def_module]
    have hT : Tendsto (fun t : ℝ => fderiv ℝ f (t • u.2 b) (π b x)) (𝓝[>] 0)
        (𝓝 (T (π b x))) := by
      have hc : ContinuousAt (fun z => fderiv ℝ f z (π b x)) 0 :=
        (hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
      rw [← hf0]
      exact hc.tendsto.comp (hsmall b)
    refine (hD2.add hT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [hf0, smul_sub, smul_add, smul_smul, ht.ne', π]
    abel
  refine ⟨hlim.congr' ?_, fun b => ⟨by simp [D], by simp [D]⟩, ?_⟩
  · filter_upwards [hnorm, hd] with t h1 h2
    rw [h1.fderiv_eq, h2.fderiv]
  · filter_upwards [hnorm, hd] with t h1 h2
    exact (h2.congr_of_eventuallyEq h1).differentiableAt

/-- Near small positive scales a point of a collapse is given by the normalised configuration. -/
theorem eventually_collapseMap_eq :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), u),
      masterPoint a (normalise (collapseCoord y y G t) z) ∈
          (extChartAt (𝓡∂ (n + 1)) (P.incl y)).target ∧
        collapseMap y G t a z = (extChartAt (𝓡∂ (n + 1)) (P.incl y)).symm
          (masterPoint a (normalise (collapseCoord y y G t) z)) := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  have hline : Tendsto (fun t : ℝ => (t, w)) (𝓝[>] 0)
      (𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, w)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  filter_upwards [hline.eventually ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen
    (isOpen_lt continuous_const continuous_fst)).2 ((eventually_collapse (y₀ := y) (y := y) (G := G)
      (mem_extChartAt_source _) hincl hu).and (eventually_collapseCoord_eq (y := y) hincl hu))),
    self_mem_nhdsWithin] with t ht (ht0 : 0 < t) a
  filter_upwards [(Continuous.tendsto' (continuous_const.prodMk continuous_id) w (t, w)
    rfl).eventually ht] with z ⟨hz, hz'⟩
  simp only [id] at hz hz'
  have hn : masterPoint a (normalise (collapseCoord y y G t) z) = collapseCoord y y G t a z := by
    refine masterPoint_normalise ?_ (fun b => ?_) a
    · rw [hz']
      simp [masterPoint, pointPosition, boundaryRelative, ht0.ne']
    · rw [hz', masterPoint_inr, horizontalLift_apply_zero]
  rw [hn]
  exact ⟨(extChartAt _ _).map_source (hz.1 a), ((extChartAt _ _).left_inv (hz.1 a)).symm⟩

/-- **A point of a collapse tends with its differential** to the point of collapse moving along
the boundary. -/
theorem tendstoWithDeriv_collapse (a : FacePoint k' m) :
    TendstoWithDeriv (𝓡∂ (n + 1)) (𝓝[>] (0 : ℝ))
      (fun t => collapseMap y G t a ((0 : EuclideanSpace ℝ (Fin n)), u))
      (fun t => (show FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, FaceSpace n k' m) (𝓡∂ (n + 1)) (collapseMap y G t a)
          ((0 : EuclideanSpace ℝ (Fin n)), u)))
      (P.incl y) ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _)) := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  have hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := mem_extChartAt_source _
  set c := extChartAt (𝓡∂ (n + 1)) (P.incl y)
  set g : ℝ → FaceSpace n k' m → EuclideanSpace ℝ (Fin (n + 1)) := fun t z =>
    masterPoint a (normalise (collapseCoord y y G t) z)
  obtain ⟨D, -, hD⟩ := exists_tendsto_fderiv_normalise (k' := k') (m := m) (y := y) hincl
  obtain ⟨hD, hDb, hdiff⟩ := hD u hu
  have hΞ := tendsto_normalise_collapse (y₀ := y) hy hincl hu
  set x0 : ℝ × FaceSpace n k' m := (0, (boundaryCoord P y y, collapseAction P y y u))
  have hm := eventually_collapseMap_eq (y := y) hincl hu
  have hg : Tendsto (fun t => g t w) (𝓝[>] 0) (𝓝[c.target] c (P.incl y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hm.mono fun t ht => (ht a).self_of_nhds.1⟩
    have : masterPoint a x0 = c (P.incl y) := by
      rw [extChartAt_incl hy]; simp [x0, masterPoint]
    rw [← this]
    exact ((contDiff_masterPoint (r := 1) a).continuous.tendsto x0).comp hΞ
  refine ⟨?_, fun t => fderiv ℝ (g t) w, ?_, ?_⟩
  · have h := ((continuousOn_extChartAt_symm (P.incl y) _ (mem_extChartAt_target _)).tendsto).comp
      hg
    rw [extChartAt_to_inv] at h
    exact h.congr' (hm.mono fun t ht => (ht a).self_of_nhds.2.symm)
  · have hlim := ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := FaceSpace n k' m)
      (F := ℝ × FaceSpace n k' m) (G := EuclideanSpace ℝ (Fin (n + 1)))).continuous.tendsto
        (fderiv ℝ (masterPoint a) x0, D u)).comp
      ((((contDiff_masterPoint (r := 1) a).continuous_fderiv one_ne_zero).tendsto x0).comp
        hΞ |>.prodMk_nhds hD)
    have hx0 : (fderiv ℝ (masterPoint a) x0).comp (D u) =
        (inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _) := by
      have hder : HasFDerivAt (masterPoint (n := n) a)
          ((horizontalLift n).comp ((ContinuousLinearMap.fst ℝ _ _).comp
              (ContinuousLinearMap.snd ℝ ℝ _)) +
            ((0 : ℝ) • (pointLinear a).comp ((ContinuousLinearMap.snd ℝ _ _).comp
                (ContinuousLinearMap.snd ℝ ℝ (FaceSpace n k' m))) +
              (ContinuousLinearMap.fst ℝ ℝ (FaceSpace n k' m)).smulRight
                (pointPosition a x0.2.2))) x0 :=
        ((horizontalLift n).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ ℝ (FaceSpace n k' m)))).hasFDerivAt.add
          (hasFDerivAt_fst.smul ((hasFDerivAt_pointPosition a _).comp x0
            ((ContinuousLinearMap.snd ℝ _ _).comp
              (ContinuousLinearMap.snd ℝ ℝ (FaceSpace n k' m))).hasFDerivAt))
      rw [hder.fderiv]
      refine ContinuousLinearMap.ext fun b => ?_
      simp [(hDb b).1, (hDb b).2, horizontalLift_boundaryFrame_self]
    rw [← hx0]
    refine hlim.congr' ?_
    filter_upwards [hdiff] with t ht
    exact (fderiv_comp w ((contDiff_masterPoint (r := 1) a).differentiable one_ne_zero _)
      ht).symm
  · filter_upwards [hdiff, hm] with t ht hmt
    have h := (mfderiv_eq_of_eventuallyEq (I := 𝓡∂ (n + 1)) (f := collapseMap y G t a)
      (g := g t) (x₀ := P.incl y)
      (((contDiff_masterPoint (r := 1) a).differentiable one_ne_zero _).comp w ht)
      ((hmt a).mono fun _ h => h.1) ((hmt a).mono fun _ h => h.2)).2
    exact h

omit hincl hu in
/-- The factors in the coordinates of the collapse are smooth up to scale zero. -/
theorem FaceGraph.contDiffOn_modelForm (Γ : FaceGraph k' m P)
    {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}
    (hF : Γ.IsExtension F y) (j : Γ.Index) :
    ContDiffOn ℝ ∞ (Γ.modelForm y F j) (Γ.region y) := by
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
      {g : E → E [⋀^Fin q]→L[ℝ] ℝ} {f : ℝ × FaceSpace n k' m → E} {s : Set E},
      ContDiffOn ℝ ∞ g s → ContDiff ℝ ∞ f → MapsTo f (Γ.region y) s →
      ContDiffOn ℝ ∞ (fun x => (g (f x)).compContinuousLinearMap (fderiv ℝ f x)) (Γ.region y) :=
    fun hg hf hs => contDiffOn_compContinuousLinearMap (hg.comp hf.contDiffOn hs)
      (hf.fderiv_right (by simp)).contDiffOn
  rcases j with v | b | e
  · exact key (Γ.smooth_coeff v (P.incl y)) (contDiff_masterPoint _) fun x hx => hx.2.2 _
  · exact key (contDiffOn_paramForm P y (Γ.smooth_field b)) (contDiff_boundaryPosition b)
      fun x hx => Γ.boundaryPosition_mem hx b
  · exact key (hF e).1 (contDiff_masterPair _ _) fun x hx => Γ.masterPair_mem hx e

omit hu in
/-- **The factors of a collapsing subgraph have limits at scale zero**, smooth in the relative
positions. -/
theorem exists_contDiffOn_tendsto_actualForm (Γ : FaceGraph k' m P)
    {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}
    (hF : Γ.IsExtension F y) (j : Γ.Index) :
    ∃ a₀ : ConfigurationVector n k' m → FaceSpace n k' m [⋀^Fin (Γ.degree j)]→L[ℝ] ℝ,
      let s := {u : ConfigurationVector n k' m | (∀ v, 0 < u.1 v 0) ∧
        ∀ e, pointPosition (Γ.ends e).1 u ≠ pointPosition (Γ.ends e).2 u}
      ContDiffOn ℝ ∞ a₀ s ∧ ∀ u ∈ s,
        Tendsto (fun t => Γ.actualForm (fun v z => (collapsePoints G y t z).1 v)
          (fun b z => (collapsePoints G y t z).2 b) j ((0 : EuclideanSpace ℝ (Fin n)), u))
          (𝓝[>] 0) (𝓝 (a₀ u)) := by
  have hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := mem_extChartAt_source _
  obtain ⟨D, hDs, hD⟩ := exists_tendsto_fderiv_normalise (k' := k') (m := m) (y := y) hincl
  have hmodel := Γ.contDiffOn_modelForm hF j
  have hreg := fun u (hu : u ∈ {u : ConfigurationVector n k' m | (∀ v, 0 < u.1 v 0) ∧
      ∀ e, pointPosition (Γ.ends e).1 u ≠ pointPosition (Γ.ends e).2 u}) =>
    eventually_normalise_collapse (y₀ := y) hy hincl hu.1 Γ hu.2
  have hact : ContDiff ℝ ∞ fun u : ConfigurationVector n k' m =>
      ((0 : ℝ), (boundaryCoord P y y, collapseAction P y y u)) :=
    contDiff_const.prodMk (contDiff_const.prodMk
      ((relativeLinear k' m _ _ _).contDiff.add contDiff_const))
  refine ⟨fun u => (Γ.modelForm y F j (0, (boundaryCoord P y y, collapseAction P y y u))
    ).compContinuousLinearMap (D u), ?_, fun u hu => ?_⟩
  · exact contDiffOn_compContinuousLinearMap
      (hmodel.comp hact.contDiffOn fun u hu => (hreg u hu).1) hDs.contDiffOn
  · obtain ⟨hDu, -, hdiff⟩ := hD u hu.1
    refine (tendsto_compContinuousLinearMap ((hmodel.continuousOn _ (hreg u hu).1).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_normalise_collapse (y₀ := y) hy hincl hu.1,
        (hreg u hu).2⟩)) hDu).congr' ?_
    filter_upwards [hdiff, (hreg u hu).2, eventually_collapseScale_pos (y₀ := y) hy hincl hu.1,
      eventually_collapseMap_eq (y := y) hincl hu.1] with t ht hr hs hm
    exact (Γ.actualForm_eq _ _ hF ht hr hs hm j).symm

/-- The factors of a collapsing subgraph have limits at scale zero. -/
theorem exists_tendsto_actualForm (Γ : FaceGraph k' m P)
    {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}
    (hF : Γ.IsExtension F y)
    (hedge : ∀ e, pointPosition (Γ.ends e).1 u ≠ pointPosition (Γ.ends e).2 u) (j : Γ.Index) :
    ∃ a₀, Tendsto (fun t => Γ.actualForm (fun v z => (collapsePoints G y t z).1 v)
      (fun b z => (collapsePoints G y t z).2 b) j ((0 : EuclideanSpace ℝ (Fin n)), u))
      (𝓝[>] 0) (𝓝 a₀) :=
  let ⟨a₀, h⟩ := exists_contDiffOn_tendsto_actualForm hincl Γ hF j
  ⟨a₀ u, h.2 u ⟨hu, hedge⟩⟩

end BVBFV
