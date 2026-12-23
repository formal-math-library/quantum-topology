/-
Holomorphic embeddings of surfaces with boundary are smooth at the boundary.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.Linear.Turn
import Canon.Lemmas.Manifold.LeftCancellation
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# Holomorphic embeddings

A holomorphic map of Riemann surfaces with boundary is only asked to be continuous at the boundary.
If it is an open embedding, it is smooth there, too.

## Main results

* `BareCurves.mem_boundary_iff_of_isOpenEmbedding`: open embeddings respect the boundary.
* `BareCurves.contMDiffOn_of_isHolomorphic`: holomorphic embeddings are smooth, and their
  derivatives are injective and complex linear.
* `BareCurves.exists_leftInverse_of_isHolomorphic`: so are their inverses.
-/

open EuclideanHalfSpace Filter Set SkeinCount TopologicalSpace Topology
open BorderedRiemannSurface (IsHolomorphic)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

open Double

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {f : S → T}

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- Open embeddings respect the boundary. -/
theorem mem_boundary_iff_of_isOpenEmbedding (hi : IsOpenEmbedding f) (p : S) :
    f p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary S := by
  simpa only [TopManifold.boundary_eq_modelBoundary] using
    TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) hi p

/-- In charts a holomorphic embedding extends across the real line. -/
private theorem exists_extension (hf : IsHolomorphic f) (hi : IsOpenEmbedding f)
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    {d : OpenPartialHomeomorph T (EuclideanHalfSpace 2)}
    (hd : d ∈ atlas (EuclideanHalfSpace 2) T) :
    ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ DifferentiableOn ℂ F U ∧ InjOn F U ∧
      ∀ p ∈ c.source, f p ∈ d.source →
        toComplex (c p) ∈ U ∧ F (toComplex (c p)) = toComplex (d (f p)) := by
  set V := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
  have hV : IsOpen V := c.isOpen_inter_preimage_symm (d.open_source.preimage hf.1)
  set τ : ℂ → ℂ := toComplex ∘ (d ∘ f ∘ c.symm) ∘ ofComplex
  set U : Set ℂ := up ⁻¹' V
  have hU : IsOpen U := hV.preimage continuous_up
  have hUv {z : ℂ} (hz : z ∈ U) (h0 : 0 ≤ z.im) : ofComplex z ∈ V := up_of_nonneg h0 ▸ hz
  have hUc {z : ℂ} (hz : z ∈ U) : conj z ∈ U := by rwa [mem_preimage, up_conj]
  have hb {z : ℂ} (hz : z ∈ U) (h0 : 0 ≤ z.im) : (τ z).im = 0 ↔ z.im = 0 := by
    have h1 := hUv hz h0
    have h2 := im_toComplex_eq_zero hc (c.map_target h1.1)
    rw [c.right_inv h1.1, toComplex_ofComplex h0] at h2
    rw [h2, ← mem_boundary_iff_of_isOpenEmbedding hi, ← im_toComplex_eq_zero hd h1.2]
    rfl
  obtain ⟨F, hF, hFτ, hFc⟩ := RealLineReflection.exists_symmetric_extension (f := τ) hU
    (fun z hz => hUc hz)
    (continuous_toComplex.comp_continuousOn (ContinuousOn.comp (t := V) (d.continuousOn.comp
      (hf.1.comp_continuousOn (c.continuousOn_symm.mono inter_subset_left)) fun v hv => hv.2)
        continuous_ofComplex.continuousOn fun z hz => hUv hz.1 hz.2))
    (fun z hz h0 => (hf.2 c hc d hd).differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_im).inter
        (hV.preimage continuous_ofComplex)).mem_nhds ⟨h0, hUv hz h0.le⟩))
    fun z hz h0 => (hb hz h0.ge).2 h0
  have hinj {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (hz0 : 0 ≤ z.im) (hw0 : 0 ≤ w.im)
      (h : F z = F w) : z = w := by
    rw [hFτ ⟨hz, hz0⟩, hFτ ⟨hw, hw0⟩] at h
    have h1 := d.injOn (hUv hz hz0).2 (hUv hw hw0).2 (Function.LeftInverse.injective
      ofComplex_toComplex h)
    have h2 := congrArg toComplex (c.symm.injOn (hUv hz hz0).1 (hUv hw hw0).1 (hi.injective h1))
    rwa [toComplex_ofComplex hz0, toComplex_ofComplex hw0] at h2
  have hpos {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (hz0 : 0 ≤ z.im) (hw0 : w.im < 0) :
      F z ≠ F w := fun h => by
    have h1 : F (conj w) = conj (F z) := by rw [hFc w hw, h]
    have h2 : 0 ≤ (conj w).im := by simpa using hw0.le
    have h3 := congrArg Complex.im h1
    rw [hFτ ⟨hUc hw, h2⟩, hFτ ⟨hz, hz0⟩, Complex.conj_im] at h3
    have h4 : 0 ≤ (τ (conj w)).im := ((d ∘ f ∘ c.symm) (ofComplex (conj w))).2
    have h5 : 0 ≤ (τ z).im := ((d ∘ f ∘ c.symm) (ofComplex z)).2
    have h6 := (hb (hUc hw) h2).1 (by linarith)
    simp [hw0.ne] at h6
  refine ⟨F, U, hU, hF, fun z hz w hw h => ?_, fun p hp hfp => ?_⟩
  · rcases le_or_gt 0 z.im with hz0 | hz0 <;> rcases le_or_gt 0 w.im with hw0 | hw0
    · exact hinj hz hw hz0 hw0 h
    · exact absurd h (hpos hz hw hz0 hw0)
    · exact absurd h.symm (hpos hw hz hw0 hz0)
    · refine (starRingEnd ℂ).injective (hinj (hUc hz) (hUc hw) ?_ ?_ ?_)
      · simpa using hz0.le
      · simpa using hw0.le
      · rw [hFc z hz, hFc w hw, h]
  · have h1 : toComplex (c p) ∈ U := by
      rw [mem_preimage, up_toComplex]
      exact ⟨c.map_source hp, by rwa [mem_preimage, c.left_inv hp]⟩
    refine ⟨h1, (hFτ ⟨h1, (c p).2⟩).trans ?_⟩
    show toComplex (d (f (c.symm (ofComplex (toComplex (c p)))))) = _
    rw [ofComplex_toComplex, c.left_inv hp]

/-- A holomorphic embedding is smooth, also at the boundary, and its derivative is the
multiplication by a number that is not zero. -/
private theorem contMDiffAt_and_surfaceDeriv (hf : IsHolomorphic f) (hi : IsOpenEmbedding f)
    (p : S) : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p ∧
      ∃ a : ℂ, a ≠ 0 ∧ ∀ v, planeEquiv (surfaceDeriv f p v) = a * planeEquiv v := by
  set c := chartAt (EuclideanHalfSpace 2) p
  set d := chartAt (EuclideanHalfSpace 2) (f p)
  obtain ⟨F, U, hU, hF, hFi, h1⟩ := exists_extension hf hi (chart_mem_atlas _ p)
    (chart_mem_atlas _ (f p))
  have hp := h1 p (mem_chart_source _ p) (mem_chart_source _ (f p))
  set x : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  have hx : planeEquiv x = toComplex (c p) := rfl
  have hW : writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f =ᶠ[𝓝[range (𝓡∂ 2)] x]
      planeEquiv.symm ∘ F ∘ planeEquiv := by
    have h2 : f ⁻¹' d.source ∈ 𝓝 ((extChartAt (𝓡∂ 2) p).symm x) := by
      rw [extChartAt_to_inv]
      exact hf.1.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p,
      nhdsWithin_le_nhds ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds h2)]
      with y hy hfy
    set q := (extChartAt (𝓡∂ 2) p).symm y
    have hq : q ∈ c.source := by
      rw [← extChartAt_source (𝓡∂ 2) p]
      exact (extChartAt (𝓡∂ 2) p).map_target hy
    have h3 : planeEquiv y = toComplex (c q) :=
      congrArg planeEquiv ((extChartAt (𝓡∂ 2) p).right_inv hy).symm
    rw [Function.comp_apply, Function.comp_apply, h3, (h1 q hq hfy).2]
    exact (planeEquiv.symm_apply_apply _).symm
  have hFd : DifferentiableAt ℂ F (planeEquiv x) := hF.differentiableAt (hU.mem_nhds hp.1)
  have hFs : ContDiffAt ℝ ∞ F (planeEquiv x) :=
    ((hF.contDiffOn hU).contDiffAt (hU.mem_nhds hp.1)).restrict_scalars ℝ
  have hx0 : x ∈ range (𝓡∂ 2) := mem_range_self _
  refine ⟨contMDiffAt_iff.2 ⟨hf.1.continuousAt, ?_⟩, deriv F (planeEquiv x),
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hF hFi hp.1, fun v => ?_⟩
  · exact ((planeEquiv.symm.contDiff.contDiffAt.comp x (hFs.comp x
      planeEquiv.contDiff.contDiffAt)).contDiffWithinAt).congr_of_eventuallyEq hW
        (hW.self_of_nhdsWithin hx0)
  · have hD := (planeEquiv.symm.hasFDerivAt.comp _
      (hFd.hasFDerivAt.restrictScalars ℝ)).comp x planeEquiv.hasFDerivAt
    have hm : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) f p _ := ⟨hf.1.continuousAt,
      (hD.hasFDerivWithinAt (s := range (𝓡∂ 2))).congr_of_eventuallyEq hW
        (hW.self_of_nhdsWithin hx0)⟩
    have h2 : surfaceDeriv f p = _ := hm.mfderiv
    rw [h2]
    simp [mul_comm]

/-- **Holomorphic embeddings** of an open part of a surface are smooth, also at the boundary, and
their derivatives are injective and complex linear. -/
theorem contMDiffOn_of_isHolomorphic {O : Opens S} (hi : IsOpenEmbedding fun p : O => f p)
    (hf : IsHolomorphic fun p : O => f p) : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f O ∧
      ∀ p ∈ O, (f p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary S) ∧
        Function.Injective (surfaceDeriv f p) ∧
          ∀ v, surfaceDeriv f p (turn v) = turn (surfaceDeriv f p v) := by
  have := borderedRiemannSurface_opens O
  have h1 (p : O) : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p :=
    contMDiffAt_subtype_iff.1 (contMDiffAt_and_surfaceDeriv hf hi p).1
  refine ⟨fun p hp => (h1 ⟨p, hp⟩).contMDiffWithinAt, fun p hp => ⟨?_, ?_⟩⟩
  · rw [mem_boundary_iff_of_isOpenEmbedding hi ⟨p, hp⟩,
      ← mem_boundary_iff_of_isOpenEmbedding O.isOpenEmbedding' ⟨p, hp⟩]
  · obtain ⟨a, ha, h2⟩ := (contMDiffAt_and_surfaceDeriv hf hi ⟨p, hp⟩).2
    have h3 : surfaceDeriv (fun p : O => f p) ⟨p, hp⟩ = surfaceDeriv f p := by
      have h4 := mfderiv_comp (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2) (⟨p, hp⟩ : O) (g := f)
        (f := Subtype.val) ((h1 ⟨p, hp⟩).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      rw [Manifold.mfderiv_opens_subtype_val] at h4
      exact h4
    rw [h3] at h2
    refine ⟨fun v w h => planeEquiv.injective (mul_left_cancel₀ ha ?_), fun v =>
      planeEquiv.injective ?_⟩
    · rw [← h2, ← h2, h]
    · rw [h2, planeEquiv_turn, planeEquiv_turn, h2, mul_left_comm]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] in
/-- A map that is an open embedding on `O` takes open parts of `O` to open sets. -/
theorem isOpen_image_of_isOpenEmbedding {O V : Set S} (hf : IsOpenEmbedding fun p : O => f p)
    (hV : IsOpen V) (hVO : V ⊆ O) : IsOpen (f '' V) := by
  convert! hf.isOpenMap _ (hV.preimage continuous_subtype_val) using 1
  ext y
  simp only [mem_image, mem_preimage, Subtype.exists]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hVO hp, hp, h⟩, fun ⟨p, _, hp, h⟩ => ⟨p, hp, h⟩⟩

/-- The inverse of a holomorphic embedding is smooth, and its derivatives are complex linear. -/
theorem exists_leftInverse_of_isHolomorphic [Nonempty S] {O : Opens S}
    (hi : IsOpenEmbedding fun p : O => f p) (hf : IsHolomorphic fun p : O => f p) :
    ∃ g : T → S, (∀ p ∈ O, g (f p) = p) ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g (f '' O) ∧
      ∀ y ∈ f '' O, ∀ v, surfaceDeriv g y (turn v) = turn (surfaceDeriv g y v) := by
  obtain ⟨h1, h2⟩ := contMDiffOn_of_isHolomorphic hi hf
  have hO : IsOpen (f '' O) := isOpen_image_of_isOpenEmbedding hi O.isOpen subset_rfl
  set g := Function.invFunOn f O
  have hg : ∀ p ∈ O, g (f p) = p := (injOn_iff_injective.2 hi.injective).leftInvOn_invFunOn
  have hfg : ∀ y ∈ f '' O, f (g y) = y := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hg p hp]
  have hgO : MapsTo g (f '' O) O := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hg p hp]
  have hgs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g (f '' O) := by
    refine Manifold.contMDiffOn_of_comp_left hO O.isOpen h1 (fun p hp =>
      Manifold.isInvertible_of_injective_of_finrank_eq (D := surfaceDeriv f p) (h2 p hp).2.1 rfl)
      ((continuousOn_open_iff hO).2 fun V hV => ?_) hgO (contMDiffOn_id.congr hfg)
    convert! isOpen_image_of_isOpenEmbedding hi (O.isOpen.inter hV) inter_subset_left using 1
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h3⟩
      exact ⟨p, ⟨hp, hg p hp ▸ h3⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, by rw [mem_preimage, hg p hp.1]; exact hp.2⟩
  refine ⟨g, hg, hgs, fun y hy v => (h2 _ (hgO hy)).2.1 ?_⟩
  have h3 : f ∘ g =ᶠ[𝓝 y] id := by
    filter_upwards [hO.mem_nhds hy] with z hz using hfg z hz
  have h4 (w) : surfaceDeriv f (g y) (surfaceDeriv g y w) = w := by
    have h5 := mfderiv_comp y ((h1.contMDiffAt (O.isOpen.mem_nhds (hgO hy))).mdifferentiableAt
      (by simp)) ((hgs.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [h3.mfderiv_eq, mfderiv_id] at h5
    exact (DFunLike.congr_fun h5 w).symm
  rw [h4, (h2 _ (hgO hy)).2.2, h4]

end BareCurves
