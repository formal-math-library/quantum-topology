/-
Square integrable weak images of first order systems are limits of images of mollifications.
-/
import Canon.Lemmas.Analysis.DiracSystem.OperatorCommutator

/-!
# Weak images are strong images

Let a first order system with smooth coefficients carry a square integrable function with compact
support, weakly, to a square integrable function. Then the images of its mollifications converge to
this function in square mean. No ellipticity is used.

## Main results

* `DiracSystem.IsWeakImage.tendsto_image_mollify`: the convergence.
* `DiracSystem.exists_contDiff_of_weak_image`: smooth functions with images near a weak image.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {v : ι → E} {a : ι → E → F →L[ℝ] F} {K : Set E} {w w' f f' : E → F}

omit [FiniteDimensional ℝ E] in
/-- The weak image of a difference. -/
theorem IsWeakImage.sub (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : IsWeakImage μ v a w f) (h' : IsWeakImage μ v a w' f') (hw : MemLp w 2 μ)
    (hw0 : ∀ x ∉ K, w x = 0) (hw' : MemLp w' 2 μ) (hw0' : ∀ x ∉ K, w' x = 0) (hf : MemLp f 2 μ)
    (hf' : MemLp f' 2 μ) : IsWeakImage μ v a (fun x => w x - w' x) fun x => f x - f' x := by
  intro ψ hψ hs
  have hi : ∀ {u : E → F}, MemLp u 2 μ → (∀ x ∉ K, u x = 0) → ∀ i, Integrable (fun x =>
      ⟪fderiv ℝ ψ x (v i), a i x (u x)⟫ + ⟪ψ x, fderiv ℝ (a i) x (v i) (u x)⟫) μ :=
    fun hu hu0 i => (integrable_inner_test (contDiff_fderiv_apply hψ _).continuous
      (hs.fderiv_apply ℝ _) (memLp_clm_apply hK (ha i).continuous hu hu0)).add
        (integrable_inner_test hψ.continuous hs
          (memLp_clm_apply hK (contDiff_fderiv_apply (ha i) _).continuous hu hu0))
  simp only [inner_sub_right, map_sub]
  rw [integral_sub (integrable_inner_test hψ.continuous hs hf)
    (integrable_inner_test hψ.continuous hs hf'), h ψ hψ hs, h' ψ hψ hs, ← neg_sub',
    ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← integral_sub (hi hw hw0 i) (hi hw' hw0' i)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- The images of the mollifications converge to the weak image in square mean. -/
theorem IsWeakImage.tendsto_image_mollify (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : IsWeakImage μ v a w f) (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) (hf : MemLp f 2 μ) :
    Tendsto (fun ε : ℝ => ∫ x, ‖applySystem v a (mollify μ ε w) x - f x‖ ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hK' : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨C, hC, hCb⟩ := exists_commutator_sq_le (μ := μ) (v := v) hK' ha
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun ε =>
    hb.trans_le (integral_nonneg fun _ => sq_nonneg _), fun b hb => ?_⟩
  -- a smooth function near `w`
  obtain ⟨r, hr, hr1, hrb⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      2 * C * ∫ x, ‖w x - mollify μ r w x‖ ^ 2 ∂μ < b / 2 := by
    have h1 := (tendsto_integral_norm_sq_mollify_sub hw).const_mul (2 * C)
    rw [mul_zero] at h1
    obtain ⟨r, hr, hr'⟩ := ((h1.eventually_lt_const (half_pos hb)).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact ⟨r, hr'.1, hr'.2, by simpa only [norm_sub_rev] using hr⟩
  set u := mollify μ r w
  have hu : ContDiff ℝ ∞ u := contDiff_mollify hr (hw.locallyIntegrable one_le_two)
  have hu0 : ∀ x ∉ cthickening 1 K, u x = 0 := fun x hx => mollify_eq_zero_of_notMem hr hr1 hw0 hx
  have hus : HasCompactSupport u := HasCompactSupport.intro hK' hu0
  have hu2 : MemLp u 2 μ := (memLp_mollify hr hw).1
  set g := applySystem v a u
  have hg2 : MemLp g 2 μ := (contDiff_applySystem ha hu).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_applySystem hus)
  have hw0' : ∀ x ∉ cthickening 1 K, w x = 0 := fun x hx => hw0 x fun h =>
    hx (self_subset_cthickening K h)
  have hwu : MemLp (fun x => w x - u x) 2 μ := hw.sub hu2
  have hfg : MemLp (fun x => f x - g x) 2 μ := hf.sub hg2
  have hd : IsWeakImage μ v a (fun x => w x - u x) fun x => f x - g x :=
    h.sub hK' ha (isWeakImage_applySystem ha hu hus) hw hw0' hu2 hu0 hf hg2
  have hlim := ((tendsto_applySystem_mollify (μ := μ) (v := v) ha hu hus).const_mul 4).add
    ((tendsto_integral_norm_sq_mollify_sub hfg).const_mul 4)
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (half_pos hb), Ioc_mem_nhdsGT zero_lt_one] with ε he hε
  obtain ⟨h1, h1'⟩ := hCb _ _ hd hwu (fun x hx => by simp [hw0' x hx, hu0 x hx]) hfg ε hε.1 hε.2
  have hs : ∀ {k : E → F}, MemLp k 2 μ → ContDiff ℝ ∞ (mollify μ ε k) := fun hk =>
    contDiff_mollify hε.1 (hk.locallyIntegrable one_le_two)
  have hi : ∀ {k : E → F}, MemLp k 2 μ → ∀ x,
      Integrable (fun t => mollifier μ ε t • k (x - t)) μ := fun hk x =>
    (hasCompactSupport_mollifier hε.1).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_mollifier ε).continuous (hk.locallyIntegrable one_le_two) x
  have hm : mollify μ ε w = mollify μ ε (fun y => w y - u y) + mollify μ ε u := funext fun x => by
    simp [mollify_sub_apply (hi hw x) (hi hu2 x)]
  have h2 : MemLp (fun x => applySystem v a (mollify μ ε u) x - g x) 2 μ :=
    ((contDiff_applySystem ha (hs hu2)).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_applySystem (HasCompactSupport.intro hK'.cthickening fun x hx =>
        mollify_eq_zero_of_notMem hε.1 hε.2 hu0 hx))).sub hg2
  have h3 : MemLp (fun x => mollify μ ε (fun y => f y - g y) x - (f x - g x)) 2 μ :=
    (memLp_mollify hε.1 hfg).1.sub hfg
  have hsplit : ∀ x, applySystem v a (mollify μ ε w) x - f x =
      (applySystem v a (mollify μ ε fun y => w y - u y) x - mollify μ ε (fun y => f y - g y) x) +
      ((applySystem v a (mollify μ ε u) x - g x) +
        (mollify μ ε (fun y => f y - g y) x - (f x - g x))) := fun x => by
    have e : applySystem v a (mollify μ ε w) x =
        applySystem v a (mollify μ ε fun y => w y - u y) x + applySystem v a (mollify μ ε u) x := by
      simp only [applySystem]
      rw [hm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_add ((hs hwu).differentiable (by simp) x)
        ((hs hu2).differentiable (by simp) x), add_apply, map_add]
    rw [e]
    abel
  simp only [hsplit]
  have e1 := integral_norm_sq_add_le h1 (h2.add h3)
  have e2 := integral_norm_sq_add_le h2 h3
  simp only [Pi.add_apply] at e1
  linarith

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

omit [FiniteDimensional ℝ F] in
/-- `exists_contDiff_of_weak_image` from a space `G` that contains the two spaces. -/
private theorem exists_contDiff_of_weak_image_aux {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {p : G →L[ℝ] F} {q : G →L[ℝ] F'} {j : F →L[ℝ] G}
    {j' : F' →L[ℝ] G} (hp : ∀ y, ‖p y‖ ≤ ‖y‖) (hq : ∀ y, ‖q y‖ ≤ ‖y‖)
    (hj' : ∀ y z, ⟪y, j' z⟫ = ⟪q y, z⟫) (hpj : ∀ z, p (j z) = z) (hqj : ∀ z, q (j' z) = z)
    (hj : ∀ z, ‖j z‖ = ‖z‖) {U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {a : ι → E → F →L[ℝ] F'} (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hw : MemLp w 2 μ)
    (hw0 : ∀ x ∉ K, w x = 0) {f : E → F'} (hf : MemLp f 2 μ)
    (h : ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, ⟪ψ x, f x⟫ ∂μ =
      -∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ +
        ⟪ψ x, fderiv ℝ (a i) x (v i) (w x)⟫) ∂μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∫ x, ‖u x‖ ^ 2 ∂μ ≤ ∫ x, ‖w x‖ ^ 2 ∂μ ∧ ∫ x, ‖u x - w x‖ ^ 2 ∂μ ≤ δ ∧
        ∫ x, ‖∑ i, a i x (fderiv ℝ u x (v i)) - f x‖ ^ 2 ∂μ ≤ δ := by
  let L : (F →L[ℝ] F') →L[ℝ] G →L[ℝ] G := (ContinuousLinearMap.postcomp _ j') ∘L
    (ContinuousLinearMap.precomp F' p)
  have hLa : ∀ i, ContDiff ℝ ∞ fun x => L (a i x) := fun i => L.contDiff.comp (ha i)
  have hL : ∀ i x e, fderiv ℝ (fun x => L (a i x)) x e = L (fderiv ℝ (a i) x e) := fun i x e =>
    DFunLike.congr_fun (L.hasFDerivAt.comp x
      ((ha i).differentiable (by simp) x).hasFDerivAt).fderiv e
  have hLz : ∀ A z, L A z = j' (A (p z)) := fun A z => rfl
  have hweak : IsWeakImage μ v (fun i x => L (a i x)) (fun x => j (w x)) fun x => j' (f x) := by
    intro ψ hψ hψs
    have hd : ∀ x e, fderiv ℝ (fun x => q (ψ x)) x e = q (fderiv ℝ ψ x e) := fun x e =>
      DFunLike.congr_fun (q.hasFDerivAt.comp x
        (hψ.differentiable (by simp) x).hasFDerivAt).fderiv e
    have := h (fun x => q (ψ x)) (q.contDiff.comp hψ) (hψs.comp_left (map_zero q))
    simpa only [hL, hj', hLz, hpj, hd] using this
  have hjw : MemLp (fun x => j (w x)) 2 μ := j.comp_memLp' hw
  have hjf : MemLp (fun x => j' (f x)) 2 μ := j'.comp_memLp' hf
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨ε, ⟨h1, h2⟩, hε, hε'⟩ := (((hweak.tendsto_image_mollify hK hLa hjw
    (fun x hx => by rw [hw0 x hx, map_zero]) hjf).eventually_lt_const hδ).and
      ((tendsto_integral_norm_sq_mollify_sub hjw).eventually_lt_const hδ)).and
        (Ioc_mem_nhdsGT (lt_min zero_lt_one hr)) |>.exists
  set m := mollify μ ε fun x => j (w x)
  have hm : ContDiff ℝ ∞ m := contDiff_mollify hε (hjw.locallyIntegrable one_le_two)
  have hm0 : ∀ x ∉ cthickening r K, m x = 0 := fun x hx => mollify_eq_zero hε fun y hy => by
    rw [hw0 y fun hyK => hx (mem_cthickening_of_dist_le x y r K hyK (by
      rw [dist_eq_norm]; exact hy.le.trans (hε'.trans (min_le_right _ _)))), map_zero]
  have hu0 : tsupport (fun x => p (m x)) ⊆ cthickening r K :=
    closure_minimal (fun x hx => by_contra fun hn => hx (by simp [hm0 x hn])) isClosed_cthickening
  have hm2 := memLp_mollify hε hjw
  refine ⟨fun x => p (m x), p.contDiff.comp hm, hK.cthickening.of_isClosed_subset
    (isClosed_tsupport _) hu0, hu0.trans hrU, ?_, ?_, ?_⟩
  · simp only [hj] at hm2
    refine le_trans ?_ hm2.2
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hm2.1.norm.integrable_sq
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hp _) 2)
  · refine le_trans ?_ h2.le
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hm2.1.sub hjw).norm.integrable_sq
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    simpa [hpj] using hp (m x - j (w x))
  · refine le_trans ?_ h1.le
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (MemLp.sub ?_ hjf).norm.integrable_sq
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    · exact (contDiff_applySystem hLa hm).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_applySystem (HasCompactSupport.intro hK.cthickening hm0))
    · have hd : ∀ e, fderiv ℝ (fun x => p (m x)) x e = p (fderiv ℝ m x e) := fun e =>
        DFunLike.congr_fun (p.hasFDerivAt.comp x
          (hm.differentiable (by simp) x).hasFDerivAt).fderiv e
      simpa [hqj, applySystem, hLz, hd] using
        hq (applySystem v (fun i x => L (a i x)) m x - j' (f x))

/-- A square integrable function with compact support and a square integrable weak image under a
system between two spaces is near smooth functions with images near its own. -/
theorem exists_contDiff_of_weak_image [FiniteDimensional ℝ F'] {U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {a : ι → E → F →L[ℝ] F'} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) {f : E → F'} (hf : MemLp f 2 μ)
    (h : ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, ⟪ψ x, f x⟫ ∂μ =
      -∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ +
        ⟪ψ x, fderiv ℝ (a i) x (v i) (w x)⟫) ∂μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∫ x, ‖u x‖ ^ 2 ∂μ ≤ ∫ x, ‖w x‖ ^ 2 ∂μ ∧ ∫ x, ‖u x - w x‖ ^ 2 ∂μ ≤ δ ∧
        ∫ x, ‖∑ i, a i x (fderiv ℝ u x (v i)) - f x‖ ^ 2 ∂μ ≤ δ :=
  exists_contDiff_of_weak_image_aux (p := WithLp.fstL 2 ℝ F F') (q := WithLp.sndL 2 ℝ F F')
    (j := (WithLp.prodContinuousLinearEquiv 2 ℝ F F').symm ∘L ContinuousLinearMap.inl ℝ F F')
    (j' := (WithLp.prodContinuousLinearEquiv 2 ℝ F F').symm ∘L ContinuousLinearMap.inr ℝ F F')
    (fun y => by simpa using WithLp.norm_fst_le F y)
    (fun y => by simpa using WithLp.norm_snd_le F y)
    (fun y z => by simp [WithLp.prod_inner_apply]) (fun z => by simp) (fun z => by simp)
    (fun z => by simp) hK hU hKU ha hw hw0 hf h hδ

end DiracSystem
