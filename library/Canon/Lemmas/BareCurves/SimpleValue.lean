/-
Proper holomorphic functions that take one value once.
-/
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceForms
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Holomorphic functions with a simple value

A proper holomorphic function from a part of a surface to a connected part of the plane, or of the
closed half plane if it is real along the boundary, takes each value equally often.  Here this is
proved for functions that take one value once.

## Main results

* `BareCurves.exists_extension`: holomorphic functions that are real along the boundary, in charts.
* `BareCurves.bijOn_of_proper`: a proper holomorphic function with a simple value is bijective and
  has no critical points.
-/

open Complex DiscBranchedCover EuclideanHalfSpace Filter Manifold Metric Set Topology
open FurtherProofs.OoguriVafa
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {f : S → ℂ}

/-- A function with a complex linear derivative is holomorphic in the coordinates inside. -/
theorem differentiableAt_param {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) S) {ζ : ℂ} (hζ : ζ ∈ half c) (h0 : 0 < ζ.im)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (param c ζ))
    (hd : partialDeriv f 0 (param c ζ) = I * partialDeriv f 1 (param c ζ)) :
    DifferentiableAt ℂ (fun z => f (param c z)) ζ := by
  let L : ℂ →L[ℝ] ℝ × ℝ := imCLM.prod (-reCLM)
  have hL (z : ℂ) : edgePoint c (L z) = param c z := by simp [L, edgePoint, param]
  have hLζ : L ζ ∈ edgeDomain c := ⟨hζ.1, by simpa [L] using hζ.2⟩
  obtain ⟨a, b, -, hD⟩ := exists_mfderiv_edgePoint hc hLζ h0
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (edgePoint c) (L ζ) :=
    ((contMDiffOn_edgePoint (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (edgeDomain_mem_nhds hLζ h0)).mdifferentiableAt (by simp)
  rw [← hL] at hf hd
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (edgePoint c (L ζ))
  obtain ⟨D, h1, h2⟩ : ∃ D : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (fun z => f (edgePoint c z)) D (L ζ) ∧
      ∀ w : ℝ × ℝ, D w = T (edgeVector (a * w.1 - b * w.2, b * w.1 + a * w.2)) :=
    ⟨_, (hf.comp (L ζ) hm).hasMFDerivAt.hasFDerivAt, fun w =>
      (DFunLike.congr_fun (mfderiv_comp (L ζ) hf hm) w).trans (congrArg T (hD w))⟩
  have h3 (x y : ℝ) : T (edgeVector (x, y)) =
      x * partialDeriv f 0 (edgePoint c (L ζ)) - y * partialDeriv f 1 (edgePoint c (L ζ)) := by
    rw [← real_smul, ← real_smul]
    exact (map_sub T _ _).trans (congrArg₂ _ (map_smul T _ _) (map_smul T _ _))
  have h4 : HasFDerivAt (fun z => f (param c z)) (D.comp L) ζ :=
    (h1.comp ζ L.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun z => congrArg f (hL z).symm)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4.differentiableAt, ?_⟩
  rw [h4.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, h2, h3, h3, hd]
  generalize partialDeriv f 1 (edgePoint c (L ζ)) = d
  simp only [L, ContinuousLinearMap.prod_apply, imCLM_apply, neg_apply, reCLM_apply, I_re, I_im,
    one_re, one_im]
  push_cast
  simp only [smul_eq_mul]
  linear_combination -b * d * I_mul_I

/-- Near each of its points a holomorphic function that is real along the boundary is, in the
coordinates, a holomorphic function of the plane, which at boundary points commutes with the
conjugation. -/
theorem exists_extension {O : Set S} (hO : IsOpen O) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f O)
    (hd : ∀ p ∈ O, partialDeriv f 0 p = I * partialDeriv f 1 p)
    (hr : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → (f p).im = 0) {p : S} (hp : p ∈ O) {N : Set S}
    (hN : N ∈ 𝓝 p) {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : c = chartAt (EuclideanHalfSpace 2) p) :
    ∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (coord c p) r) ∧
      deriv F (coord c p) = partialDeriv f 1 p ∧
      (∀ z ∈ ball (coord c p) r, 0 ≤ z.im → z ∈ half c ∧ param c z ∈ N ∧ F z = f (param c z)) ∧
      (p ∈ (𝓡∂ 2).boundary S →
        ∀ z ∈ ball (coord c p) r, conj z ∈ ball (coord c p) r ∧ F (conj z) = conj (F z)) ∧
      (p ∉ (𝓡∂ 2).boundary S → ∀ z ∈ ball (coord c p) r, 0 < z.im) := by
  have hca : c ∈ atlas (EuclideanHalfSpace 2) S := hc ▸ chart_mem_atlas _ p
  have hpc : p ∈ c.source := hc ▸ mem_chart_source _ p
  obtain ⟨r, hr0, h⟩ := exists_half_disc c hpc (inter_mem hN (hO.mem_nhds hp))
  set g : ℂ → ℂ := fun z => f (param c z) with hg
  have hgc : ContinuousOn g (ball (coord c p) r ∩ {z | 0 ≤ z.im}) := fun z hz => by
    obtain ⟨h1, -, h2⟩ := h z hz.1 hz.2
    exact (ContinuousAt.comp (f := param c) (hf.continuousOn.continuousAt (hO.mem_nhds h2))
      ((continuousOn_param c).continuousAt
        ((isOpen_preimage_target c).mem_nhds h1.2))).continuousWithinAt
  have hgd : ∀ z ∈ ball (coord c p) r, 0 < z.im → DifferentiableAt ℂ g z := fun z hz hi => by
    obtain ⟨h1, -, h2⟩ := h z hz hi.le
    exact differentiableAt_param hca h1 hi ((hf.contMDiffAt (hO.mem_nhds h2)).mdifferentiableAt
      (by simp)) (hd _ h2)
  have hdF {F : ℂ → ℂ} {r' : ℝ} (hr' : 0 < r') (hF : DifferentiableOn ℂ F (ball (coord c p) r'))
      (hFg : ∀ z ∈ ball (coord c p) r', 0 ≤ z.im → F z = g z) :
      deriv F (coord c p) = partialDeriv f 1 p := by
    let L : ℂ →L[ℝ] ℝ × ℝ := imCLM.prod (-reCLM)
    have h1 : edgeVector (L (coord c p)) = extChartAt (𝓡∂ 2) p p := by
      rw [edgeVector_apply, hc]
      ext i
      fin_cases i <;> simp [L, coord, toComplex]
    have h2 := ((hf.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [← h1] at h2
    have h3 : HasDerivAt (fun t : ℝ => coord c p + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (coord c p)
    have h4 : HasDerivAt (fun t : ℝ => edgeVector (L (coord c p + t))) (edgeVector (L 1)) 0 :=
      (edgeVector.comp L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    have h5 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h4 (.of_forall fun t => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      simpa [edgeVector_apply, L] using coord_im_nonneg c p) (by simp)
    have h6 : HasDerivAt (fun t : ℝ => F (coord c p + t)) (deriv F (coord c p)) 0 :=
      (HasDerivAt.comp_const_add (coord c p) ((0 : ℝ) : ℂ) (by
        simpa using (hF.differentiableAt (ball_mem_nhds _ hr')).hasDerivAt)).comp_ofReal
    have h7 : edgeVector (L 1) = EuclideanSpace.single 1 (1 : ℝ) := by
      rw [edgeVector_apply]
      ext i
      fin_cases i <;> simp [L]
    rw [h7] at h5
    refine h6.unique (h5.congr_of_eventuallyEq ?_)
    filter_upwards [(h3.continuousAt.preimage_mem_nhds (by
      simpa using ball_mem_nhds (coord c p) hr'))] with t ht
    rw [hFg _ ht (by simpa using coord_im_nonneg c p)]
    have h8 (z : ℂ) : edgePoint c (L z) = param c z := by simp [L, edgePoint, param]
    refine (congrArg f (h8 _).symm).trans ?_
    rw [edgePoint_eq, hc]
    rfl
  by_cases hb : p ∈ (𝓡∂ 2).boundary S
  · have hx : (coord c p).im = 0 := (coord_im_eq_zero_iff hca hpc).2 hb
    have hsym : ∀ z ∈ ball (coord c p) r, conj z ∈ ball (coord c p) r := fun z hz => by
      rw [mem_ball_iff_norm] at hz ⊢
      rwa [← conj_eq_iff_im.2 hx, ← map_sub, norm_conj]
    have hgr : ∀ z ∈ ball (coord c p) r, z.im = 0 → (g z).im = 0 := fun z hz hi => by
      obtain ⟨h1, -, h2⟩ := h z hz hi.ge
      exact hr _ h2 ((coord_im_eq_zero_iff hca (param_mem_source c h1)).1
        (by rw [coord_param c h1]; exact hi))
    obtain ⟨F, hF, hFg, hFc⟩ :=
      RealLineReflection.exists_symmetric_extension isOpen_ball hsym hgc hgd hgr
    exact ⟨r, hr0, F, hF, hdF hr0 hF fun z hz hi => hFg ⟨hz, hi⟩,
      fun z hz hi => ⟨(h z hz hi).1, (h z hz hi).2.1, hFg ⟨hz, hi⟩⟩, 
      fun _ z hz => ⟨hsym z hz, hFc z hz⟩, fun h => absurd hb h⟩
  · have hpos : 0 < (coord c p).im := (coord_im_nonneg c p).lt_of_ne
      fun h => hb ((coord_im_eq_zero_iff hca hpc).1 h.symm)
    obtain ⟨r', hr', h'⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (coord c p) hr0)
      ((isOpen_lt continuous_const continuous_im).mem_nhds hpos))
    have hF : DifferentiableOn ℂ g (ball (coord c p) r') := fun z hz =>
      (hgd z (h' hz).1 (h' hz).2).differentiableWithinAt
    exact ⟨r', hr', g, hF, hdF hr' hF fun _ _ _ => rfl,
      fun z hz hi => ⟨(h z (h' hz).1 hi).1, (h z (h' hz).1 hi).2.1, rfl⟩, fun h => absurd h hb,
      fun _ z hz => (h' hz).2⟩

section Local

variable {O : Set S} (hO : IsOpen O) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f O)
  (hd : ∀ p ∈ O, partialDeriv f 0 p = I * partialDeriv f 1 p)
  (hc : ∀ p ∈ O, ∃ᶠ q in 𝓝 p, f q ≠ f p) {H : Set ℂ} (hH : H = univ ∨ H = {z | 0 ≤ z.im})
  (hm : MapsTo f O H) (hb : MapsTo f (O ∩ (𝓡∂ 2).boundary S) (frontier H))
include hO hf hd hc hH hm hb

/-- The values of a holomorphic function near a point `p`: all near values of the plane or half
plane are taken near `p`; they are taken twice if the derivative is zero, and otherwise at most
once. -/
private theorem values_near {p : S} (hp : p ∈ O) {N : Set S} (hN : N ∈ 𝓝 p) :
    (p ∉ (𝓡∂ 2).boundary S → H ∈ 𝓝 (f p)) ∧ (∀ᶠ w in 𝓝 (f p), w ∈ H → ∃ q ∈ N, f q = w) ∧
      (partialDeriv f 1 p ≠ 0 → ∃ U ∈ 𝓝 p, InjOn f U) ∧
      (partialDeriv f 1 p = 0 → ∀ᶠ w in 𝓝[≠] f p,
        ∃ q ∈ N, ∃ q' ∈ N, f q = w ∧ f q' = w ∧ q ≠ q') := by
  have hH' : frontier H ⊆ {z | z.im = 0} := by
    rcases hH with rfl | rfl
    · simp
    · rw [frontier_setOfPred_le_im]
  obtain ⟨r, hr, F, hF, hFd, hFf, hFc, hFi⟩ := exists_extension hO hf hd
    (fun q hq hqb => hH' (hb ⟨hq, hqb⟩)) hp (inter_mem hN (hO.mem_nhds hp)) rfl
  set c := chartAt (EuclideanHalfSpace 2) p
  have hca : c ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hB := ball_mem_nhds (coord c p) hr
  have hFa : AnalyticAt ℂ F (coord c p) := hF.analyticAt hB
  have hFp : F (coord c p) = f p := by
    rw [(hFf _ (mem_ball_self hr) (coord_im_nonneg c p)).2.2, param_coord c hpc]
  have hpB : ∀ᶠ q in 𝓝 p, q ∈ c.source ∧ coord c q ∈ ball (coord c p) r :=
    (c.open_source.eventually_mem hpc).and (((continuousOn_coord c).continuousAt
      (c.open_source.mem_nhds hpc)).eventually hB)
  have hFq {q : S} (hq : q ∈ c.source ∧ coord c q ∈ ball (coord c p) r) : F (coord c q) = f q := by
    rw [(hFf _ hq.2 (coord_im_nonneg c q)).2.2, param_coord c hq.1]
  have hne : ¬ ∀ᶠ z in 𝓝 (coord c p), F z = F (coord c p) := fun h => by
    obtain ⟨q, hq, hq', hqB⟩ := ((hc p hp).and_eventually ((((continuousOn_coord c).continuousAt
      (c.open_source.mem_nhds hpc)).eventually h).and hpB)).exists
    exact hq (by rw [← hFq hqB, hq', hFp])
  have ho := (hFa.eventually_constant_or_nhds_le_map_nhds).resolve_left hne
  rw [hFp] at ho
  refine ⟨fun hpb => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · filter_upwards [ho (image_mem_map hB)] with w hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨-, h2, h3⟩ := hFf z hz (hFi hpb z hz).le
    exact h3 ▸ hm h2.2
  · filter_upwards [ho (image_mem_map hB)] with w hw hwH
    obtain ⟨z, hz, rfl⟩ := hw
    rcases le_or_gt 0 z.im with h0 | h0
    · obtain ⟨-, h2, h3⟩ := hFf z hz h0
      exact ⟨_, h2.1, h3.symm⟩
    · have hpb : p ∈ (𝓡∂ 2).boundary S := by_contra fun h => h0.not_gt (hFi h z hz)
      obtain ⟨hz', hFz⟩ := hFc hpb z hz
      obtain ⟨-, h2, h3⟩ := hFf _ hz' (by simpa using h0.le)
      have h4 := h3 ▸ hm h2.2
      refine ⟨_, h2.1, h3.symm.trans (hFz.trans (conj_eq_iff_im.2 ?_))⟩
      rcases hH with rfl | rfl
      · simpa using hb ⟨hp, hpb⟩
      · rw [hFz] at h4
        exact le_antisymm (by simpa using h4) hwH
  · obtain ⟨U, hU, hi⟩ := HolomorphicLocalFibres.exists_injOn_of_deriv_ne_zero hFa (hFd.symm ▸ h)
    refine ⟨_, (((continuousOn_coord c).continuousAt
      (c.open_source.mem_nhds hpc)).eventually hU).and hpB, fun q hq q' hq' h1 => ?_⟩
    rw [← param_coord c hq.2.1, ← param_coord c hq'.2.1]
    exact congrArg _ (hi hq.1 hq'.1 (by rw [hFq hq.2, hFq hq'.2, h1]))
  · obtain ⟨n, hn0, hn⟩ := HolomorphicLocalFibres.exists_fibres hFa hne
    obtain ⟨U, hUB, hU, hpU, -, hi, hw⟩ := hn _ hB
    have hpb : p ∉ (𝓡∂ 2).boundary S := fun hpb => by
      have h0 : ((coord c p).re : ℂ) = coord c p :=
        Complex.ext rfl ((coord_im_eq_zero_iff hca hpc).2 hpb).symm
      have hHi : H = {z | 0 ≤ z.im} := hH.resolve_left fun h => by simpa [h] using hb ⟨hp, hpb⟩
      rw [← h0] at hFa hne hB hFd
      obtain ⟨a, ha, hFa'⟩ := RealLineReflection.deriv_pos_of_mapsTo hFa
        (by rw [h0, hFp]; exact hH' (hb ⟨hp, hpb⟩)) (by
          filter_upwards [hB] with z hz hz0
          obtain ⟨-, h2, h3⟩ := hFf z (h0 ▸ hz) hz0
          simpa [hHi, h3] using hm h2.2) hne
      rw [hFa'.deriv, h] at hFd
      exact ha.ne' (ofReal_eq_zero.1 hFd)
    have hn1 : n ≠ 1 := fun h1 => StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU
      (hF.mono hUB) (hi h1) hpU (hFd.trans h)
    rw [eventually_nhdsWithin_iff]
    rw [hFp] at hw
    filter_upwards [hw] with w hw hwp
    obtain ⟨h1, -⟩ := hw hwp
    obtain ⟨z, z', hz, hz', hzz⟩ := (one_lt_ncard_iff (finite_of_ncard_ne_zero
      (h1.trans_ne hn0.ne'))).1 (h1 ▸ lt_of_le_of_ne hn0 hn1.symm)
    obtain ⟨h2, h3, h4⟩ := hFf z (hUB hz.1) (hFi hpb z (hUB hz.1)).le
    obtain ⟨h2', h3', h4'⟩ := hFf z' (hUB hz'.1) (hFi hpb z' (hUB hz'.1)).le
    exact ⟨_, h3.1, _, h3'.1, h4.symm.trans hz.2, h4'.symm.trans hz'.2, fun h => hzz (by
      rw [← coord_param c h2, h, coord_param c h2'])⟩

end Local

/-- **A proper holomorphic function** to a part of the plane or half plane is bijective and without
critical points, if it takes one value once and not at a critical point. -/
theorem bijOn_of_proper {O : Set S} (hO : IsOpen O) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f O)
    (hd : ∀ p ∈ O, partialDeriv f 0 p = I * partialDeriv f 1 p)
    (hc : ∀ p ∈ O, ∃ᶠ q in 𝓝 p, f q ≠ f p) {H D : Set ℂ} (hH : H = univ ∨ H = {z | 0 ≤ z.im})
    (hD : IsOpen D) (hDc : IsPreconnected (D ∩ H)) (hm : MapsTo f O (D ∩ H))
    (hb : MapsTo f (O ∩ (𝓡∂ 2).boundary S) (frontier H))
    (hK : ∀ K ⊆ D ∩ H, IsCompact K → IsCompact (O ∩ f ⁻¹' K))
    (h1 : ∃ p ∈ O, partialDeriv f 1 p ≠ 0 ∧ ∀ q ∈ O, f q = f p → q = p) :
    BijOn f O (D ∩ H) ∧ ∀ p ∈ O, partialDeriv f 1 p ≠ 0 ∧
      (p ∈ (𝓡∂ 2).boundary S ↔ f p ∈ frontier H) := by
  have hv {p : S} (hp : p ∈ O) {N : Set S} (hN : N ∈ 𝓝 p) :=
    values_near hO hf hd hc hH (fun p hp => (hm hp).2) hb hp hN
  have hHc : IsClosed H := by
    rcases hH with rfl | rfl
    · exact isClosed_univ
    · exact isClosed_le continuous_const continuous_im
  -- preimages of near values are near preimages
  have hn {w : ℂ} (hw : w ∈ D ∩ H) {V : Set S} (hV : IsOpen V) (h : ∀ q ∈ O, f q = w → q ∈ V) :
      ∀ᶠ w' in 𝓝[D ∩ H] w, ∀ q ∈ O, f q = w' → q ∈ V := by
    obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hw.1)
    have h2 := ((hK (closedBall w r ∩ H) (inter_subset_inter_left _ hrD)
      ((isCompact_closedBall w r).inter_right hHc)).diff hV).image_of_continuousOn
        (hf.continuousOn.mono fun q hq => hq.1.1)
    have h3 : w ∉ f '' ((O ∩ f ⁻¹' (closedBall w r ∩ H)) \ V) := by
      rintro ⟨q, hq, hqw⟩
      exact hq.2 (h q hq.1.1 hqw)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds w hr),
      nhdsWithin_le_nhds (h2.isClosed.isOpen_compl.mem_nhds h3)] with w' hw' hwr hwc q hq hqw
    by_contra hqV
    exact hwc ⟨q, ⟨⟨hq, by rw [mem_preimage, hqw]; exact ⟨hwr, hw'.2⟩⟩, hqV⟩, hqw⟩
  let A (w : ℂ) : Prop := ∃ p ∈ O, f p = w ∧ (∀ q ∈ O, f q = w → q = p) ∧ ∃ U ∈ 𝓝 p, InjOn f U
  have hA : ∀ w ∈ D ∩ H, ∀ᶠ w' in 𝓝[D ∩ H] w, A w ↔ A w' := fun w hw => by
    by_cases h : A w
    · obtain ⟨p, hp, rfl, hr, U, hU, hi⟩ := id h
      filter_upwards [self_mem_nhdsWithin, hn hw isOpen_interior fun q hq hqw =>
          (hr q hq hqw).symm ▸ mem_interior_iff_mem_nhds.2 hU,
        nhdsWithin_le_nhds (hv hp (hO.mem_nhds hp)).2.1] with w' hw' h2 h3
      obtain ⟨q, hq, hqw⟩ := h3 hw'.2
      exact iff_of_true h ⟨q, hq, hqw, fun q' hq' hqw' => hi (interior_subset (h2 q' hq' hqw'))
        (interior_subset (h2 q hq hqw)) (hqw'.trans hqw.symm), U,
        mem_interior_iff_mem_nhds.1 (h2 q hq hqw), hi⟩
    by_cases h2 : ∃ p ∈ O, f p = w
    · obtain ⟨p, hp, rfl⟩ := h2
      by_cases h3 : ∀ q ∈ O, f q = f p → q = p
      · have h4 := (hv hp (hO.mem_nhds hp)).2.2.2 (by_contra fun h4 =>
          h ⟨p, hp, rfl, h3, (hv hp univ_mem).2.2.1 h4⟩)
        filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 h4)] with w' h5
        by_cases h6 : w' = f p
        · rw [h6]
        · obtain ⟨q, hq, q', hq', hqw, hqw', hqq⟩ := h5 h6
          exact iff_of_false h fun ⟨r, _, _, hr, _⟩ =>
            hqq ((hr q hq hqw).trans (hr q' hq' hqw').symm)
      · push Not at h3
        obtain ⟨q, hq, hqp, hne⟩ := h3
        obtain ⟨u, v, hu, hv', hqu, hpv, huv⟩ := t2_separation hne
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hv hp (inter_mem (hv'.mem_nhds hpv) (hO.mem_nhds hp))).2.1,
          nhdsWithin_le_nhds (hqp ▸ (hv hq (inter_mem (hu.mem_nhds hqu) (hO.mem_nhds hq))).2.1)]
          with w' hw' h4 h5
        obtain ⟨p', hp', hpw⟩ := h4 hw'.2
        obtain ⟨q', hq', hqw⟩ := h5 hw'.2
        exact iff_of_false h fun ⟨r, _, _, hr, _⟩ => huv.ne_of_mem hq'.1 hp'.1
          ((hr q' hq'.2 hqw).trans (hr p' hp'.2 hpw).symm)
    · filter_upwards [hn hw isOpen_empty fun q hq hqw => h2 ⟨q, hq, hqw⟩] with w' h3
      exact iff_of_false h fun ⟨r, hr, hrw, _⟩ => h3 r hr hrw
  have hA' : ∀ w ∈ D ∩ H, A w := by
    obtain ⟨p, hp, hp1, hp2⟩ := h1
    exact fun w hw => (hDc.induction₂ (fun w w' => A w ↔ A w') hA
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (hm hp) hw).1
      ⟨p, hp, rfl, hp2, (hv hp univ_mem).2.2.1 hp1⟩
  refine ⟨⟨hm, fun p hp q hq h => ?_, fun w hw => ?_⟩, fun p hp => ⟨fun h => ?_,
    fun h => hb ⟨hp, h⟩, fun h => by_contra fun h' => ?_⟩⟩
  · obtain ⟨r, -, -, hr, -⟩ := hA' _ (hm hp)
    rw [hr p hp rfl, hr q hq h.symm]
  · obtain ⟨p, hp, hpw, -⟩ := hA' w hw
    exact ⟨p, hp, hpw⟩
  · obtain ⟨r, -, -, hr, U, hU, hi⟩ := hA' _ (hm hp)
    rw [← hr p hp rfl] at hU
    obtain ⟨w, q, hq, q', hq', hqw, hqw', hqq⟩ := ((hv hp hU).2.2.2 h).exists
    exact hqq (hi hq hq' (hqw.trans hqw'.symm))
  · exact h.2 (mem_interior_iff_mem_nhds.2 ((hv hp univ_mem).1 h'))

end BareCurves
