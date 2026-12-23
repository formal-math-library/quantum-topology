/-
The energy of a tame map in holomorphic coordinates of its domain.
-/
import Canon.Lemmas.BareCurves.AreaMeasure
import Canon.Lemmas.BareCurves.LimitInterior
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.ImageSlices

/-!
# The energy in coordinates

In holomorphic coordinates of a part of its domain the energy of a tame map is bounded by its area,
also with a continuous weight.

## Main definitions

* `BareCurves.IsConformalAt g z`: the coordinates `g` of a surface have a complex linear derivative
  at `z`.

## Main results

* `BareCurves.IsTameMap.setLIntegral_sq_norm_le`: the weighted energy in coordinates.
* `BareCurves.isConformalAt_comp_edgePoint`: the composite of a chart with a holomorphic embedding.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Manifold MeasureTheory Module Set SkeinCount
open Topology
open FurtherProofs.OoguriVafa
open TopologicalSpace (Opens)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The coordinates `g` of the surface `S` have a complex linear derivative at `z`. -/
def IsConformalAt (g : ℝ × ℝ → S) (z : ℝ × ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g z ∧ ∃ a b : ℝ, ∀ w : ℝ × ℝ,
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g z w = edgeVector (a * w.1 - b * w.2, b * w.1 + a * w.2)

/-- The derivatives of a map in holomorphic coordinates. -/
theorem IsConformalAt.exists_sq_norm_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → S} {z : ℝ × ℝ} (h : IsConformalAt g z) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ, (∀ y, L y = (y 0, y 1)) →
      |((show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g z).comp L).det| = c) ∧
      ∀ f : S → V, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f (g z) →
        ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ‖fderiv ℝ (f ∘ g) z v‖ ^ 2 ≤
          c * (‖partialDeriv f 0 (g z)‖ ^ 2 + ‖partialDeriv f 1 (g z)‖ ^ 2) := by
  obtain ⟨hg, a, b, hab⟩ := h
  have hv (x y : ℝ) : edgeVector (x, y) =
      x • EuclideanSpace.single 0 (1 : ℝ) - y • EuclideanSpace.single 1 (1 : ℝ) := rfl
  refine ⟨a ^ 2 + b ^ 2, by positivity, fun L hL => ?_, fun f hf v hv' => ?_⟩
  · set T := (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g z).comp L
    have h0 (y) : T y = edgeVector (a * y 0 - b * y 1, b * y 0 + a * y 1) := by
      refine (hab (L y)).trans ?_
      rw [hL]
    rw [det_eq, h0, h0, hv, hv, ← abs_neg, abs_of_nonneg] <;> simp <;>
      nlinarith [sq_nonneg a, sq_nonneg b]
  · let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f (g z)
    have h1 : fderiv ℝ (f ∘ g) z v = T (edgeVector (a * v.1 - b * v.2, b * v.1 + a * v.2)) := by
      rw [← hab v, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply z hf hg v
    have h2 (x y : ℝ) : ‖T (edgeVector (x, y))‖ ^ 2 ≤ (x ^ 2 + y ^ 2) *
        (‖partialDeriv f 0 (g z)‖ ^ 2 + ‖partialDeriv f 1 (g z)‖ ^ 2) := by
      rw [hv, map_sub, map_smul, map_smul]
      have h3 := norm_sub_le (x • partialDeriv f 0 (g z)) (y • partialDeriv f 1 (g z))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h3
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      nlinarith [sq_abs x, sq_abs y,
        sq_nonneg (|x| * ‖partialDeriv f 1 (g z)‖ - |y| * ‖partialDeriv f 0 (g z)‖)]
    rw [h1]
    rcases hv' with rfl | rfl
    · simpa using h2 a b
    · simpa [add_comm] using h2 (-b) a

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {w : X → V} {C : ℝ}

/-- **The energy in coordinates**, with a continuous weight, is bounded by the area. -/
theorem IsTameMap.setLIntegral_sq_norm_le (h : IsTameMap σ u w C)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hC : 0 ≤ C) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) {g : ℝ × ℝ → u.carrier} {U K : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hg : ∀ z ∈ U, IsConformalAt g z) (hi : InjOn g U)
    (hgU : IsOpen (g '' U)) {f : u.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ p, 0 ≤ f p)
    {v : ℝ × ℝ} (hv : v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ))) :
    ∫⁻ z in K, ENNReal.ofReal (f (g z) * ‖fderiv ℝ (w ∘ u.toFun ∘ g) z v‖ ^ 2) ≤
      ENNReal.ofReal (C * ∫ p, f p ∂μ) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have heL : ⇑e = L := funext fun y => rfl
  have hvol : planeBasis.addHaar = volume := by
    rw [planeBasis, ← OrthonormalBasis.reindex_toBasis]
    exact OrthonormalBasis.addHaar_eq_volume _
  -- a cut-off function
  have hgc : ContinuousOn g U := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hgU.isClosed_compl
    (hK.image_of_continuousOn (hgc.mono hKU)).isClosed (disjoint_left.2 fun p hp hpK =>
      hp (image_mono hKU hpK))
  let φ : u.carrier → ℝ := fun p => χ p * f p
  have hφ : Continuous φ := χ.continuous.mul hf
  have hφ0 (p) : 0 ≤ φ p := mul_nonneg (hχ p).1 (hf0 p)
  let α : (p : u.carrier) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    φ p • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p
  have hα : ContinuousInCharts (𝓡∂ 2) α := fun c v =>
    hφ.continuousOn.smul (h.isSmoothForm.continuousInCharts _ c v)
  have hα0 (p) : 0 ≤ density α p := mul_nonneg (hφ0 p) (h.density_nonneg p)
  -- the area in the coordinates
  have hg' (y) (hy : L y ∈ U) := (hg (L y) hy).1.hasMFDerivAt.comp y L.hasFDerivAt.hasMFDerivAt
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  let D (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    |(show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (g ∘ L) y).det|
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  have h1 : ∫ p, φ p ∂μ = ∫ y in L ⁻¹' U, D y * density α (g (L y)) := by
    rw [hμ.2 φ hφ]
    refine (integral_eq_setIntegral_of_null (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      hα hk planeBasis hU'.measurableSet (g := g ∘ L) (fun y hy => (hg' y hy).mdifferentiableAt)
      (hi.comp (fun y _ y' _ hyy => ?_) fun y hy => hy) fun x => ?_).trans ?_
    · rw [← heL] at hyy
      exact e.injective hyy
    · refine measure_mono_null (fun y hy => hy.2.1 ?_) measure_empty
      have h2 : (extChartAt (𝓡∂ 2) x).symm y ∉ g '' U := fun ⟨z, hz, hzy⟩ => hy.2.2
        ⟨e.symm z, by rwa [mem_preimage, ← heL, e.apply_symm_apply], by
          rw [Function.comp_apply, ← heL, e.apply_symm_apply, hzy]⟩
      simp only [α, φ, show χ _ = 0 from hχ0 h2, zero_mul, zero_smul]
    · rw [hvol]
      refine setIntegral_congr_fun hU'.measurableSet fun y hy => ?_
      refine (frameSign_smul_apply_comp (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier) α hk
        planeBasis (g (L y)) (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (g ∘ L) y).toLinearMap).trans ?_
      rw [formDensity_planeBasis]
      rfl
  have h2 : IntegrableOn (fun y => D y * density α (g (L y))) (L ⁻¹' U) := by
    by_contra hn
    have h3 : ∀ p, density α p = 0 := fun p => by
      by_contra hp
      refine (integral_pos_of_nonneg hα hα0 ((hα0 p).lt_of_ne' hp)).ne' ?_
      rw [← hμ.2 φ hφ, h1]
      exact integral_undef hn
    exact hn (by simp [h3])
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding, heL]
  calc _ ≤ ∫⁻ y in L ⁻¹' K, ENNReal.ofReal (C * (D y * density α (g (L y)))) := by
        refine setLIntegral_mono' (hK.isClosed.preimage L.continuous).measurableSet fun y hy =>
          ENNReal.ofReal_le_ofReal ?_
        obtain ⟨c, hc, hcD, hcw⟩ := (hg (L y) (hKU hy)).exists_sq_norm_le (V := V)
        have h3 : D y = c := by
          rw [← hcD L fun y => rfl]
          exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
            |T.det|) (hg' y (hKU hy)).mfderiv
        have h4 : density α (g (L y)) = f (g (L y)) * areaDensity σ u (g (L y)) := by
          change χ _ * _ * _ = _
          rw [show χ (g (L y)) = 1 from hχ1 (mem_image_of_mem g hy), one_mul]
          rfl
        have h5 := hcw (w ∘ u.toFun) ((hw.comp h.contMDiff).mdifferentiableAt (by simp)) v hv
        rw [h3, h4]
        refine (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (h.sq_norm_le _) hc))
          (hf0 _)).trans_eq ?_
        ring
    _ ≤ ∫⁻ y in L ⁻¹' U, ENNReal.ofReal (C * (D y * density α (g (L y)))) :=
        lintegral_mono_set (preimage_mono hKU)
    _ = ENNReal.ofReal (C * ∫ p, φ p ∂μ) := by
        rw [h1, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h2.const_mul C)
          (.of_forall fun y => mul_nonneg hC (mul_nonneg (abs_nonneg _) (hα0 _)))]
    _ ≤ _ := by
        have := hμ.1
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (integral_mono
          (hφ.integrable_of_hasCompactSupport (.of_compactSpace _))
          (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) fun p =>
            mul_le_of_le_one_left (hf0 p) (hχ p).2) hC)

/-- **The composite of a chart with a holomorphic embedding** gives holomorphic coordinates. -/
theorem isConformalAt_comp_edgePoint {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] {ψ : S → T} {O : Opens S}
    {p : S} (hψ : IsHolomorphic fun p : O => ψ p) (hi : InjOn ψ O) (hp : p ∈ O)
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c = chartAt (EuclideanHalfSpace 2) p)
    {z : ℝ × ℝ} (hz : z ∈ edgeDomain c) (hz0 : 0 < z.1) (hzO : edgePoint c z ∈ O) :
    IsConformalAt (ψ ∘ edgePoint c) z := by
  subst hc
  set c := chartAt (EuclideanHalfSpace 2) p
  set c' := chartAt (EuclideanHalfSpace 2) (ψ (edgePoint c z))
  have h0 (z : ℝ × ℝ) : insideParam c (edgeNumber z) = edgePoint c z := by
    rw [edgeNumber_apply]
    rfl
  obtain ⟨F, hF, hFc, hev⟩ := exists_insideParam_comp hψ hi hp (ζ := edgeNumber z)
    (edgeNumber_apply z ▸ ⟨hz0, hz.2⟩) (h0 z ▸ hzO) (chart_mem_atlas _ (ψ (edgePoint c z)))
    (h0 z ▸ mem_chart_source _ _)
  let l : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod (-Complex.reCLM)
  set f := deriv F (edgeNumber z)
  have h1 : (ψ ∘ edgePoint c) =ᶠ[𝓝 z] edgePoint c' ∘ fun y => l (F (edgeNumber y)) := by
    filter_upwards [(edgeNumber.continuous.tendsto z).eventually hev] with y hy
    rw [Function.comp_apply, ← h0, hy]
    exact (edgePoint_im_neg_re c' _).symm
  have h2 : l (F (edgeNumber z)) ∈ edgeDomain c' := ⟨hFc.1.le, by simpa [l] using hFc.2⟩
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => l (F (edgeNumber y))) z
      (l.comp ((f • (1 : ℂ →L[ℝ] ℂ)).comp edgeNumber)) :=
    (l.hasFDerivAt.comp z (hF.differentiableAt.hasDerivAt.complexToReal_fderiv.comp z
      edgeNumber.hasFDerivAt)).hasMFDerivAt
  have h4 := (((contMDiffOn_edgePoint (IsManifold.subset_maximalAtlas
    (chart_mem_atlas _ (ψ (edgePoint c z))))).contMDiffAt
      (edgeDomain_mem_nhds h2 hFc.1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h3
  obtain ⟨a, b, -, hab⟩ := exists_mfderiv_edgePoint (chart_mem_atlas _ (ψ (edgePoint c z))) h2 hFc.1
  have h5 := h4.congr_of_eventuallyEq h1
  refine ⟨h5.mdifferentiableAt, a * f.re - b * f.im, a * f.im + b * f.re, fun w => ?_⟩
  have h6 : (l.comp ((f • (1 : ℂ →L[ℝ] ℂ)).comp edgeNumber)) w =
      ((f * edgeNumber w).im, -(f * edgeNumber w).re) := rfl
  rw [h5.mfderiv]
  refine (hab _).trans ((congrArg (fun x : ℝ × ℝ => edgeVector
    (a * x.1 - b * x.2, b * x.1 + a * x.2)) h6).trans (congrArg edgeVector ?_))
  rw [edgeNumber_apply]
  ext <;> simp <;> ring

/-- **The energy in a chart** of a surface with a holomorphic embedding into the domain of a tame
map, with a continuous weight, is bounded by the area. -/
theorem IsTameMap.setLIntegral_edgePoint_le (h : IsTameMap σ u w C)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hC : 0 ≤ C) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) {ψ : S → u.carrier} {O : Opens S}
    (hO : IsOpenEmbedding fun p : O => ψ p) (hψ : IsHolomorphic fun p : O => ψ p) {p : S}
    (hp : p ∈ O) {U K : Set (ℝ × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hUp : ∀ z ∈ U, 0 < z.1 ∧ z ∈ edgeDomain (chartAt (EuclideanHalfSpace 2) p) ∧
      edgePoint (chartAt (EuclideanHalfSpace 2) p) z ∈ O) {f : u.carrier → ℝ} (hf : Continuous f)
    (hf0 : ∀ p, 0 ≤ f p) {v : ℝ × ℝ} (hv : v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ))) :
    ∫⁻ z in K, ENNReal.ofReal (f (ψ (edgePoint (chartAt (EuclideanHalfSpace 2) p) z)) * ‖fderiv ℝ
      (fun z => w (u.toFun (ψ (edgePoint (chartAt (EuclideanHalfSpace 2) p) z)))) z v‖ ^ 2) ≤
        ENNReal.ofReal (C * ∫ p, f p ∂μ) := by
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  have h0 : edgePoint c = insideParam c ∘ edgeNumber := funext fun z => by
    rw [Function.comp_apply, edgeNumber_apply]
    rfl
  have hi : InjOn ψ O := fun q hq q' hq' hqq =>
    congrArg Subtype.val (hO.injective (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩) hqq)
  have h1 (z) (hz : z ∈ U) : edgeNumber z ∈ insideTarget c :=
    edgeNumber_apply z ▸ ⟨(hUp z hz).1, (hUp z hz).2.1.2⟩
  let l : ℂ → ℝ × ℝ := fun ζ => (ζ.im, -ζ.re)
  have hl (z) : l (edgeNumber z) = z := by
    rw [edgeNumber_apply]
    simp [l]
  have hl' (ζ) : edgeNumber (l ζ) = ζ := by
    rw [edgeNumber_apply]
    simp [l]
  have h2 : IsOpenMap edgeNumber := edgeNumber.isOpenMap fun ζ => ⟨l ζ, hl' ζ⟩
  refine h.setLIntegral_sq_norm_le hw hC hμ hU hK hKU (g := ψ ∘ edgePoint c) (fun z hz =>
    isConformalAt_comp_edgePoint hψ hi hp hc (hUp z hz).2.1 (hUp z hz).1 (hUp z hz).2.2)
      (fun z hz z' hz' hzz => ?_) (isOpen_iff_mem_nhds.2 ?_) hf hf0 hv
  · have h3 := hi (hUp z hz).2.2 (hUp z' hz').2.2 hzz
    rw [h0, Function.comp_apply, Function.comp_apply] at h3
    rw [← hl z, ← hl z', ← toComplex_insideParam (h1 z hz), ← toComplex_insideParam (h1 z' hz'), h3]
  · rintro _ ⟨z, hz, rfl⟩
    have h3 : map (edgePoint c) (𝓝 z) = 𝓝 (edgePoint c z) := by
      rw [h0, ← map_map, h2.map_nhds_eq edgeNumber.continuous.continuousAt,
        map_insideParam_nhds (h1 z hz), Function.comp_apply]
    have h4 : map (ψ ∘ edgePoint c) (𝓝 z) = 𝓝 ((ψ ∘ edgePoint c) z) := by
      rw [← map_map, h3, ← O.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq
        ⟨edgePoint c z, (hUp z hz).2.2⟩, map_map]
      exact hO.map_nhds_eq _
    exact h4 ▸ image_mem_map (hU.mem_nhds hz)

end BareCurves
