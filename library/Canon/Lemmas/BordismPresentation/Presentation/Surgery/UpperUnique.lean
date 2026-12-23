/-
The upper circle and the index at a nondegenerate critical point.
-/
import Canon.Lemmas.Analysis.SecondOrder
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Family
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpDiscGerm

/-!
# Uniqueness of the upper circle

In the preferred chart at an interior critical point a disc is an up disc as soon as the second
derivative is positive on its linear part, and the linear part of every up disc is positive.
Hence the dimensions of up discs give the index, and, in dimension three and index one, the
small circles of any two up discs of dimension two are the same above the critical level.

## Main results

* `BordismPresentation.Surgery.exists_hasIndexAt`: the index of a nondegenerate critical point.
* `BordismPresentation.Surgery.HasIndexAt.add_le`: the dimensions of an up disc and of a down
  disc, with the consequences `BordismPresentation.Surgery.HasIndexAt.unique` and
  `BordismPresentation.Surgery.HasIndexAt.morseIndexB_eq`.
* `BordismPresentation.Surgery.isUpDisc_of_fderiv_fderiv_pos`: discs along which the second
  derivative is positive.
* `BordismPresentation.Surgery.eventually_sameCircleOn_upDiscs`: small circles of two up discs.
* `BordismPresentation.Surgery.IsUpperCircle.sameCircleOn`: the upper circle is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BordismPresentation.Surgery

/-- At a critical point a function differs from half its second derivative by little against the
square of the distance. -/
theorem eventually_abs_sub_half_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {c : E} (hg : ContDiffAt ℝ 2 g c) (h0 : fderiv ℝ g c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 0,
      |g (c + w) - g c - 2⁻¹ * fderiv ℝ (fderiv ℝ g) c w w| ≤ ε * ‖w‖ ^ 2 := by
  have hG : ContDiffAt ℝ 2 (fun q : ℝ × E => g q.2) ((0 : ℝ), c) := hg.snd'
  have h1 : derivSnd (fun q : ℝ × E => g q.2) ((0 : ℝ), c) = 0 := by
    rw [← (eventually_hasFDerivAt_slice hG).self_of_nhds.fderiv, h0]
  have ht : Tendsto (fun w => (((0 : ℝ), c), c + w)) (𝓝 0) (𝓝 (((0 : ℝ), c), c)) :=
    (continuous_const.prodMk (continuous_const.add continuous_id)).tendsto' _ _ (by simp)
  filter_upwards [ht.eventually (eventually_taylor_two hG hε)] with w hw
  simpa [h1, derivSndSnd_eq hG, sq, mul_assoc] using hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {f : W → ℝ} {p : W} {n : ℕ}

/-- The function read in the preferred chart at an interior critical point. -/
private theorem chart_data (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I p).symm) (extChartAt I p p) ∧
      fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) = 0 ∧
      (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
  have hcU : extChartAt I p p ∈ interior (extChartAt I p).target :=
    ModelWithCorners.isInteriorPoint_iff.1 hp
  refine ⟨((Manifold.contDiffOn_comp_extChartAt_symm hf p).contDiffAt
    (isOpen_interior.mem_nhds hcU)).of_le (by decide), ?_, mem_interior_iff_mem_nhds.1 hcU⟩
  refine (Manifold.isCriticalPoint_extChartAt_symm_iff hf p hcU).1 ?_
  rwa [(extChartAt I p).left_inv (mem_extChartAt_source p)]

/-- An up disc read in the chart is differentiable at its centre. -/
private theorem hasFDerivAt_chart {δ : EuclideanSpace ℝ (Fin n) → W} (hδ : IsUpDisc I f p δ) :
    HasFDerivAt (extChartAt I p ∘ δ) (fderiv ℝ (extChartAt I p ∘ δ) 0) 0 := by
  refine (mdifferentiableAt_iff_differentiableAt.1 ?_).hasFDerivAt
  refine MDifferentiableAt.comp 0 (mdifferentiableAt_extChartAt ?_) hδ.mdifferentiableAt
  rw [hδ.apply_zero]
  exact mem_chart_source H p

/-- The second derivative is positive on the linear part of an up disc. -/
theorem IsUpDisc.hessian_pos {δ : EuclideanSpace ℝ (Fin n) → W} (hδ : IsUpDisc I f p δ)
    (hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I p).symm) (extChartAt I p p))
    (h0 : fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) = 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p)
      (fderiv ℝ (extChartAt I p ∘ δ) 0 v) (fderiv ℝ (extChartAt I p ∘ δ) 0 v) := by
  obtain ⟨U, hU, hpU, hGU⟩ : ∃ U : Set E, IsOpen U ∧ extChartAt I p p ∈ U ∧
      ContDiffOn ℝ 2 (f ∘ (extChartAt I p).symm) U := by
    obtain ⟨U, hU, hcd⟩ := hg.contDiffOn le_rfl (by simp)
    exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, hcd.mono interior_subset⟩
  obtain ⟨κ, hκ, hgrow⟩ := hδ.exists_growth
  refine pos_fderiv_fderiv_of_growth hU hGU hpU h0 (hasFDerivAt_chart hδ)
    (by rw [Function.comp_apply, hδ.apply_zero]) hκ ?_ hv
  filter_upwards [hgrow, hδ.tendsto.eventually (extChartAt_source_mem_nhds (I := I) p)]
    with w hw hws
  show f _ + _ ≤ f _
  rwa [Function.comp_apply, (extChartAt I p).left_inv hws,
    (extChartAt I p).left_inv (mem_extChartAt_source p)]

/-- In the chart a linear map into the positive cone gives an up disc. -/
theorem isUpDisc_chart [FiniteDimensional ℝ E]
    (hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I p).symm) (extChartAt I p p))
    (h0 : fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) = 0)
    (ht : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (hA : ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p)
      (A v) (A v)) :
    IsUpDisc I f p (fun v => (extChartAt I p).symm (extChartAt I p p + A v)) := by
  set φ := extChartAt I p
  set c := φ p
  set g := f ∘ φ.symm
  set Q := fderiv ℝ (fderiv ℝ g) c
  have hcp : φ.symm c = p := φ.left_inv (mem_extChartAt_source p)
  have hlim : Tendsto (fun v => c + A v) (𝓝 0) (𝓝 c) :=
    (continuous_const.add A.continuous).tendsto' _ _ (by simp [-extChartAt, c])
  have hev : ∀ᶠ v in 𝓝 0, φ.target ∈ 𝓝 (c + A v) :=
    hlim.eventually (eventually_mem_nhds_iff.2 ht)
  refine ⟨by simp [-extChartAt, hcp], hev.mono fun v hv =>
    (((contMDiffOn_extChartAt_symm (n := ∞) p).continuousOn).continuousAt hv).comp
      (f := fun v => c + A v) (continuousAt_const.add A.continuous.continuousAt), ?_, ?_⟩
  · refine MDifferentiableAt.comp (g := φ.symm) (f := fun v => c + A v) 0 ?_
      ((A.differentiableAt.const_add c).mdifferentiableAt)
    rw [map_zero, add_zero]
    exact ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt ht).mdifferentiableAt (by simp)
  obtain ⟨m, hm, hmS⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_forall_le'
    (f := fun v => Q (A v) (A v))
    ((Q.continuous₂.comp (A.continuous.prodMk A.continuous)).continuousOn)
    (a := 0) fun v hv => hA v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  have hquad : ∀ v, m * ‖v‖ ^ 2 ≤ Q (A v) (A v) := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h := hmS (‖v‖⁻¹ • v) (by simp [norm_smul, hn])
      simp only [map_smul, smul_apply, smul_eq_mul] at h
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
      refine h'.trans_eq ?_
      field_simp
  refine ⟨m / 4, by positivity, ?_⟩
  filter_upwards [(A.continuous.tendsto' 0 0 (map_zero A)).eventually
    (eventually_abs_sub_half_le hg h0 (ε := m / (4 * (‖A‖ ^ 2 + 1))) (by positivity))] with v hv
  show f p + _ ≤ g (c + A v)
  have hgc : g c = f p := congrArg f hcp
  have h1 : m / (4 * (‖A‖ ^ 2 + 1)) * ‖A v‖ ^ 2 ≤ m / 4 * ‖v‖ ^ 2 := by
    have h2 : ‖A v‖ ^ 2 ≤ (‖A‖ ^ 2 + 1) * ‖v‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2).trans ?_
      rw [mul_pow]
      gcongr
      linarith
    calc _ ≤ m / (4 * (‖A‖ ^ 2 + 1)) * ((‖A‖ ^ 2 + 1) * ‖v‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  linarith [(abs_le.1 hv).1, hquad v]

omit [IsManifold I ∞ W] in
/-- A disc through a critical point along which the second derivative of the function is
positive is an up disc. -/
theorem isUpDisc_of_fderiv_fderiv_pos {δ : EuclideanSpace ℝ (Fin n) → W} (h0 : δ 0 = p)
    (hc : Manifold.IsCriticalPoint I f p) (hδ : ∀ᶠ v in 𝓝 0, ContinuousAt δ v)
    (hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I δ 0)
    (h2 : ContDiffAt ℝ 2 (f ∘ δ) 0)
    (hpos : ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (f ∘ δ)) 0 v v) : IsUpDisc I f p δ := by
  have h1 : fderiv ℝ (f ∘ δ) 0 = 0 := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp 0 (h0.symm ▸ hc.1) hd, h0, hc.2]
    ext v
    rfl
  set Q := fderiv ℝ (fderiv ℝ (f ∘ δ)) 0
  obtain ⟨m, hm, hmS⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_forall_le'
    (f := fun v => Q v v) (Q.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
    (a := 0) fun v hv => hpos v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  refine ⟨h0, hδ, hd, m / 4, by positivity, ?_⟩
  filter_upwards [eventually_abs_sub_half_le h2 h1 (show 0 < m / 4 by positivity)] with v hv
  rcases eq_or_ne v 0 with rfl | hne
  · simp [h0]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have h := hmS (‖v‖⁻¹ • v) (by simp [norm_smul, hn])
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  have h' : m * ‖v‖ ^ 2 ≤ Q v v := by
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)).trans_eq ?_
    field_simp
  simp only [zero_add, Function.comp_apply, h0] at hv
  linarith [(abs_le.1 hv).1]

/-- The second derivative of the opposite function. -/
private theorem fderiv_fderiv_neg (g : E → ℝ) (c : E) :
    fderiv ℝ (fderiv ℝ fun y => -g y) c = -fderiv ℝ (fderiv ℝ g) c := by
  rw [show (fderiv ℝ fun y => -g y) = fun y => -fderiv ℝ g y from funext fun y => fderiv_fun_neg,
    fderiv_fun_neg]

/-- The derivative of the opposite function vanishes with that of the function. -/
private theorem fderiv_neg_eq_zero {g : E → ℝ} {c : E} (h0 : fderiv ℝ g c = 0) :
    fderiv ℝ (fun y => -g y) c = 0 := by
  rw [fderiv_fun_neg, h0, neg_zero]

variable [FiniteDimensional ℝ E]

/-- A nondegenerate critical point has an index. -/
theorem exists_hasIndexAt (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hp : Manifold.IsNondegenerateCriticalPointB I f p) :
    ∃ k l, k + l = Module.finrank ℝ E ∧ HasIndexAt I f p k l := by
  obtain ⟨hg, h0, ht⟩ := chart_data hf hp.1 hp.2.1
  obtain ⟨-, hnd⟩ := (Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hf p
    (ModelWithCorners.isInteriorPoint_iff.1 hp.1)).1
    (by rwa [(extChartAt I p).left_inv (mem_extChartAt_source p)])
  set g := f ∘ (extChartAt I p).symm
  set Q := fderiv ℝ (fderiv ℝ g) (extChartAt I p p)
  have hQi : Function.Injective Q := (injective_iff_map_eq_zero _).2 fun u hu => by_contra
    fun hne => (hnd u hne).elim fun v hv => hv (DFunLike.congr_fun hu v)
  obtain ⟨k, l, B, hkl, hB⟩ := exists_equiv_quad (hg.isSymmSndFDerivAt (by simp)).eq hQi
  refine ⟨k, l, hkl,
    ⟨_, isUpDisc_chart hg h0 ht
      (B.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) fun v hv => ?_⟩,
    ⟨_, isUpDisc_chart (f := fun x => -f x) hg.neg (fderiv_neg_eq_zero h0) ht
      (B.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)) fun v hv => ?_⟩⟩
  · have h := hB (B.symm (0, v))
    simp [-extChartAt, Handle.quad] at h
    show 0 < Q (B.symm (0, v)) (B.symm (0, v))
    have := pow_pos (norm_pos_iff.2 hv) 2
    linarith
  · have h := hB (B.symm (v, 0))
    simp [-extChartAt, Handle.quad] at h
    show 0 < fderiv ℝ (fderiv ℝ fun y => -g y) _ (B.symm (v, 0)) (B.symm (v, 0))
    rw [fderiv_fderiv_neg]
    show 0 < -Q (B.symm (v, 0)) (B.symm (v, 0))
    have := pow_pos (norm_pos_iff.2 hv) 2
    linarith

/-- The dimensions of an up disc and of a down disc at a critical point add up to at most the
dimension of the space. -/
theorem HasIndexAt.add_le (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) {k k' l l' : ℕ} (h : HasIndexAt I f p k l)
    (h' : HasIndexAt I f p k' l') : k + l' ≤ Module.finrank ℝ E := by
  obtain ⟨hg, h0, -⟩ := chart_data hf hp hc
  obtain ⟨δ, hδ⟩ := h'.1
  obtain ⟨δ', hδ'⟩ := h.2
  set A := fderiv ℝ (extChartAt I p ∘ δ) 0
  set B := fderiv ℝ (extChartAt I p ∘ δ') 0
  set Q := fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p)
  have hB : ∀ v, v ≠ 0 → Q (B v) (B v) < 0 := fun v hv => by
    have h1 : 0 < fderiv ℝ (fderiv ℝ fun y => -(f ∘ (extChartAt I p).symm) y)
        (extChartAt I p p) (B v) (B v) :=
      hδ'.hessian_pos hg.neg (fderiv_neg_eq_zero h0) hv
    rw [fderiv_fderiv_neg] at h1
    exact neg_pos.1 h1
  have hinj : Function.Injective (B.toLinearMap.coprod A.toLinearMap) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨x, y⟩ hxy => ?_
    have hxy' : B x = A (-y) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hxy
    rcases eq_or_ne y 0 with rfl | hy
    · rcases eq_or_ne x 0 with rfl | hx
      · rfl
      · exact absurd (hB x hx) (by simp [hxy'])
    · rcases eq_or_ne x 0 with rfl | hx
      · have h1 : 0 < Q (A (-y)) (A (-y)) := hδ.hessian_pos hg h0 (neg_ne_zero.2 hy)
        rw [← hxy'] at h1
        simp at h1
      · have h1 := hB x hx
        rw [hxy'] at h1
        exact absurd (hδ.hessian_pos hg h0 (neg_ne_zero.2 hy)) h1.not_gt
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The index of a critical point is unique. -/
theorem HasIndexAt.unique (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) {k k' l l' : ℕ} (h : HasIndexAt I f p k l)
    (h' : HasIndexAt I f p k' l') (hkl : k + l = Module.finrank ℝ E)
    (hkl' : k' + l' = Module.finrank ℝ E) : k = k' ∧ l = l' := by
  have h1 := h.add_le hf hp hc h'
  have h2 := h'.add_le hf hp hc h
  omega

/-- With full sum of the dimensions the index is the Morse index. -/
theorem HasIndexAt.morseIndexB_eq (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) {k l : ℕ} (h : HasIndexAt I f p k l)
    (hkl : k + l = Module.finrank ℝ E) : Manifold.morseIndexB I f p = k := by
  obtain ⟨hg, h0, -⟩ := chart_data hf hp hc
  rw [Manifold.morseIndex_eq_sSup_of_isInteriorPoint f hp,
    Manifold.chartHessian_eq_of_eventuallyEq hg EventuallyEq.rfl]
  obtain ⟨⟨δ, hδ⟩, δ', hδ'⟩ := h
  set A := fderiv ℝ (extChartAt I p ∘ δ) 0
  set B := fderiv ℝ (extChartAt I p ∘ δ') 0
  set Q := fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p)
  have hA : ∀ v, v ≠ 0 → 0 < Q (A v) (A v) := fun v hv => hδ.hessian_pos hg h0 hv
  have hB : ∀ v, v ≠ 0 → Q (B v) (B v) < 0 := fun v hv => by
    have h1 : 0 < fderiv ℝ (fderiv ℝ fun y => -(f ∘ (extChartAt I p).symm) y)
        (extChartAt I p p) (B v) (B v) :=
      hδ'.hessian_pos hg.neg (fderiv_neg_eq_zero h0) hv
    rw [fderiv_fderiv_neg] at h1
    exact neg_pos.1 h1
  have hBi : Function.Injective B.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv =>
    by_contra fun hne => (hB v hne).ne (by simp [show B v = 0 from hv])
  refine IsGreatest.csSup_eq ⟨⟨by omega, LinearMap.range B.toLinearMap, ?_, ?_⟩, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hBi, finrank_euclideanSpace_fin]
  · rintro _ ⟨v, rfl⟩ hv
    exact hB v fun h => hv (by rw [h, map_zero])
  · rintro n ⟨-, V, rfl, hV⟩
    have hinj : Function.Injective (V.subtype.coprod A.toLinearMap) := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨x, y⟩ hxy => ?_
      have hxy' : (x : E) = A (-y) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hxy
      rcases eq_or_ne y 0 with rfl | hy
      · exact Prod.ext (Subtype.ext (by simpa using hxy')) rfl
      · have h1 := hV x x.2
        rw [hxy'] at h1
        have h2 := hA (-y) (neg_ne_zero.2 hy)
        exact absurd (h1 fun h3 => h2.ne' (by simp [h3])) h2.not_gt
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, finrank_euclideanSpace_fin] at h1
    omega

omit [FiniteDimensional ℝ E] in
/-- Small scalings of a compact part of the positive cone lie above the critical level. -/
private theorem exists_radius {g : E → ℝ} {c : E} (hg : ContDiffAt ℝ 2 g c)
    (h0 : fderiv ℝ g c = 0) {U : Set E} (hU : U ∈ 𝓝 c) {K : Set E} (hK : IsCompact K)
    (hpos : ∀ v ∈ K, 0 < fderiv ℝ (fderiv ℝ g) c v v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ K, c + r • v ∈ U ∧ g c < g (c + r • v) := by
  set Q := fderiv ℝ (fderiv ℝ g) c
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (f := fun v => Q v v)
    (Q.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn (a := 0) hpos
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((eventually_abs_sub_half_le hg h0 (ε := m / (4 * (M ^ 2 + 1))) (by positivity))).and
      (((continuous_const.add continuous_id).tendsto' (0 : E) c (add_zero c)).eventually hU))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / (|M| + 1) by positivity)] with r hr v hv
  have hn : ‖r • v‖ ≤ r * M := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    exact mul_le_mul_of_nonneg_left (hM v hv) hr.1.le
  obtain ⟨he, hin⟩ := hball (r • v) (mem_ball_zero_iff.2 (hn.trans_lt (by
    have := (lt_div_iff₀ (by positivity)).1 hr.2
    nlinarith [le_abs_self M, hr.1])))
  refine ⟨hin, ?_⟩
  have h1 : m / (4 * (M ^ 2 + 1)) * ‖r • v‖ ^ 2 ≤ m / 4 * r ^ 2 := by
    calc _ ≤ m / (4 * (M ^ 2 + 1)) * ((M ^ 2 + 1) * r ^ 2) := by
          gcongr
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg r]
      _ = _ := by field_simp
  simp only [map_smul, smul_apply, smul_eq_mul] at he
  nlinarith [(abs_le.1 he).1, mul_le_mul_of_nonneg_left (hmK v hv) (sq_nonneg r),
    mul_pos hm (pow_pos hr.1 2)]

omit [FiniteDimensional ℝ E] in
/-- The small circles of an up disc of dimension two are, above the critical level, the small
circles of its linear part, as soon as these lie in a given neighbourhood in the cone. -/
private theorem eventually_sameCircleOn_linear
    {δ : EuclideanSpace ℝ (Fin 2) → W} (hδ : IsUpDisc I f p δ) {η : ℝ} (hη : 0 < η)
    {K : Set E} (hK : ∀ u, closedBall (fderiv ℝ (extChartAt I p ∘ δ) 0 (discCircle u)) η ⊆ K)
    (hr₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ K, extChartAt I p p + r • v ∈ (extChartAt I p).target ∧
      f p < f ((extChartAt I p).symm (extChartAt I p p + r • v))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b : C(Circle, W),
      (∀ u, a u = δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ u, b u = (extChartAt I p).symm
        (extChartAt I p p + r • fderiv ℝ (extChartAt I p ∘ δ) 0 (discCircle u))) ∧
      SameCircleOn {x | f p < f x} a b := by
  set φ := extChartAt I p
  set c := φ p
  set A := fderiv ℝ (φ ∘ δ) 0
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hasFDerivAt_iff_isLittleO.1 (hasFDerivAt_chart hδ)).def hη).and
      (hδ.tendsto.eventually (extChartAt_source_mem_nhds (I := I) p)))
  filter_upwards [hr₀, hδ.eventually_exists_circle (extChartAt_source_mem_nhds (I := I) p),
    Ioo_mem_nhdsGT hR, self_mem_nhdsWithin] with r hr ⟨a, ha, hau⟩ hrR (hr0 : 0 < r)
  have hn : ∀ u, ‖r • discCircle u‖ = r := fun u => by
    rw [discCircle_apply, norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hr0.le]
  let w : C(Circle, E) := ⟨fun u => r⁻¹ • (φ (a u) - c), ((((continuousOn_extChartAt (I := I)
    p).comp_continuous a.continuous fun u => (hau u).1)).sub continuous_const).const_smul r⁻¹⟩
  have hw : ∀ u, ‖w u - A (discCircle u)‖ ≤ η := fun u => by
    have h := (hball (r • discCircle u) (mem_ball_zero_iff.2 ((hn u).trans_lt hrR.2))).1
    simp only [Function.comp_apply, hδ.apply_zero, sub_zero, map_smul, hn u] at h
    show ‖r⁻¹ • (φ (a u) - c) - A (discCircle u)‖ ≤ η
    rw [ha u, ← discCircle_apply, ← inv_smul_smul₀ hr0.ne' (A (discCircle u)), ← smul_sub,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_le_iff₀ hr0]
    exact h.trans_eq (mul_comm _ _)
  have hwA : SameCircleOn K w ((A : C(EuclideanSpace ℝ (Fin 2), E)).comp discCircle) := by
    refine SameCircleOn.of_homotopy ⟨fun q => w q.2 + (q.1 : ℝ) • (A (discCircle q.2) - w q.2),
      by fun_prop⟩ (fun q => hK q.2 ?_) (fun u => by simp) fun u => by simp
    show w q.2 + (q.1 : ℝ) • (A (discCircle q.2) - w q.2) ∈ _
    rw [mem_closedBall, dist_eq_norm, show w q.2 + (q.1 : ℝ) • (A (discCircle q.2) - w q.2) -
      A (discCircle q.2) = (1 - (q.1 : ℝ)) • (w q.2 - A (discCircle q.2)) by module, norm_smul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hw q.2)
    rw [Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
    linarith [q.1.2.1]
  have hcont : ContinuousOn (fun v => φ.symm (c + r • v)) K :=
    (continuousOn_extChartAt_symm p).comp (by fun_prop) fun v hv => (hr v hv).1
  have hmem : ∀ u, A (discCircle u) ∈ K := fun u => hK u (mem_closedBall_self hη.le)
  refine ⟨a, ⟨fun u => φ.symm (c + r • A (discCircle u)), hcont.comp_continuous (by fun_prop) hmem⟩,
    ha, fun u => rfl, hwA.map_continuousOn hcont (fun v hv => (hr v hv).2) (fun u => ?_)
      fun u => rfl⟩
  show a u = φ.symm (c + r • (r⁻¹ • (φ (a u) - c)))
  rw [smul_inv_smul₀ hr0.ne', add_sub_cancel, φ.left_inv (hau u).1]

variable {δ δ' : EuclideanSpace ℝ (Fin 2) → W}

/-- At a critical point of index one in dimension three, the small circles of two up discs of
dimension two are the same above the critical level. -/
theorem eventually_sameCircleOn_upDiscs (hdim : Module.finrank ℝ E = 3)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) (hi : HasIndexAt I f p 1 2) (hδ : IsUpDisc I f p δ)
    (hδ' : IsUpDisc I f p δ') :
    ∀ᶠ q : ℝ × ℝ in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)), ∃ a a' : C(Circle, W),
      (∀ u, a u = δ (q.1 • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ u, a' u = δ' (q.2 • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      SameCircleOn {x | f p < f x} a a' := by
  obtain ⟨hg, h0, ht⟩ := chart_data hf hp hc
  set φ := extChartAt I p
  set c := φ p
  set g := f ∘ φ.symm
  set Q := fderiv ℝ (fderiv ℝ g) c
  set A := fderiv ℝ (φ ∘ δ) 0
  set A' := fderiv ℝ (φ ∘ δ') 0
  obtain ⟨d, hd⟩ := hi.2
  have he : Q (fderiv ℝ (φ ∘ d) 0 (EuclideanSpace.single 0 1))
      (fderiv ℝ (φ ∘ d) 0 (EuclideanSpace.single 0 1)) < 0 := by
    have h1 : 0 < fderiv ℝ (fderiv ℝ fun y => -g y) c
        (fderiv ℝ (φ ∘ d) 0 (EuclideanSpace.single 0 1))
        (fderiv ℝ (φ ∘ d) 0 (EuclideanSpace.single 0 1)) :=
      hd.hessian_pos hg.neg (fderiv_neg_eq_zero h0) (by simp)
    rw [fderiv_fderiv_neg] at h1
    exact neg_pos.1 h1
  have hopen : IsOpen {v | 0 < Q v v} :=
    isOpen_lt continuous_const (Q.continuous₂.comp (continuous_id.prodMk continuous_id))
  obtain ⟨K, hK, hKpos, hsame⟩ := (sameCircleOn_linear hdim (hg.isSymmSndFDerivAt (by simp)).eq he
    (fun v hv => hδ.hessian_pos hg h0 hv) fun v hv => hδ'.hessian_pos hg h0 hv).exists_compact
  obtain ⟨η, hη, hKη⟩ := hK.exists_cthickening_subset_open hopen hKpos
  have hr₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ Metric.cthickening η K,
      c + r • v ∈ φ.target ∧ f p < f (φ.symm (c + r • v)) := by
    filter_upwards [exists_radius hg h0 ht hK.cthickening fun v hv => hKη hv] with r hr v hv
    exact ⟨(hr v hv).1, lt_of_eq_of_lt (congrArg f (φ.left_inv (mem_extChartAt_source p))).symm
      (hr v hv).2⟩
  obtain ⟨r₀, hr₀pos, hr₀'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hr₀
  have h1 := eventually_sameCircleOn_linear hδ hη (K := Metric.cthickening η K)
    (fun u => closedBall_subset_cthickening (hsame.mem_left u) η) hr₀
  have h2 := eventually_sameCircleOn_linear hδ' hη (K := Metric.cthickening η K)
    (fun u => closedBall_subset_cthickening (hsame.mem_right u) η) hr₀
  filter_upwards [((Eventually.and h1 (Ioo_mem_nhdsGT hr₀pos)).prod_mk
    (Eventually.and h2 (Ioo_mem_nhdsGT hr₀pos)))] with ⟨r, r'⟩ ⟨⟨⟨a, b, ha, hb, hab⟩, hr⟩,
      ⟨⟨a', b', ha', hb', hab'⟩, hr'⟩⟩
  refine ⟨a, a', ha, ha', hab.trans (SameCircleOn.trans ?_ hab'.symm)⟩
  have hcont : ∀ s ∈ Ioo 0 r₀, ContinuousOn (fun v => φ.symm (c + s • v))
      (Metric.cthickening η K) := fun s hs =>
    (continuousOn_extChartAt_symm p).comp (by fun_prop) fun v hv => (hr₀' hs v hv).1
  have hsub : K ⊆ Metric.cthickening η K := Metric.self_subset_cthickening K
  let m : C(Circle, W) := ⟨fun u => φ.symm (c + r • A' (discCircle u)),
    (hcont r hr).comp_continuous (by fun_prop) fun u => hsub (hsame.mem_right u)⟩
  refine SameCircleOn.trans (τ := m) ((hsame.mono hsub).map_continuousOn (hcont r hr)
    (fun v hv => (hr₀' hr v hv).2) hb fun u => rfl) ?_
  have hs : ∀ t : unitInterval, (1 - (t : ℝ)) * r + (t : ℝ) * r' ∈ Ioo 0 r₀ := fun t =>
    convex_Ioo 0 r₀ hr hr' (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  have hin : ∀ q : unitInterval × Circle, A' (discCircle q.2) ∈ Metric.cthickening η K :=
    fun q => hsub (hsame.mem_right q.2)
  refine SameCircleOn.of_homotopy ⟨fun q =>
      φ.symm (c + ((1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * r') • A' (discCircle q.2)),
    (continuousOn_extChartAt_symm p).comp_continuous (by fun_prop)
      fun q => (hr₀' (hs q.1) _ (hin q)).1⟩ (fun q => (hr₀' (hs q.1) _ (hin q)).2)
    (fun u => ?_) fun u => ?_
  · simp [-extChartAt, m]
  · simpa [-extChartAt] using (hb' u).symm

/-- Two upper circles at a critical point of index one are the same above the critical level. -/
theorem IsUpperCircle.sameCircleOn (hdim : Module.finrank ℝ E = 3)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) (hi : HasIndexAt I f p 1 2) {σ τ : C(Circle, W)}
    (hσ : IsUpperCircle I f p σ) (hτ : IsUpperCircle I f p τ) :
    SameCircleOn {x | f p < f x} σ τ := by
  obtain ⟨δ, hδ, hevσ⟩ := hσ
  obtain ⟨δ', hδ', hevτ⟩ := hτ
  obtain ⟨⟨r, r'⟩, ⟨a, a', ha, ha', haa⟩, ⟨b, hb, hbσ⟩, ⟨b', hb', hbτ⟩⟩ :=
    ((eventually_sameCircleOn_upDiscs hdim hf hp hc hi hδ hδ').and (hevσ.prod_mk hevτ)).exists
  obtain rfl : b = a := ContinuousMap.ext fun u => (hb u).trans (ha u).symm
  obtain rfl : b' = a' := ContinuousMap.ext fun u => (hb' u).trans (ha' u).symm
  exact hbσ.symm.trans (haa.trans hbτ)

end BordismPresentation.Surgery
