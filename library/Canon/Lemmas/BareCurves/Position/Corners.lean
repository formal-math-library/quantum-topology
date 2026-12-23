/-
Surfaces and chains that leave an embedded threefold at their boundary.
-/
import Canon.Lemmas.BareCurves.NearMaps
import Canon.Lemmas.BareCurves.Persistence.FlatCharts
import Canon.Lemmas.Manifold.ChartPath

/-!
# Manifolds with boundary on a threefold

A manifold with boundary on an embedded threefold leaves it at a boundary point, unless its normal
direction there is tangent to the threefold.  Two of them which leave it in different directions do
not meet in the interior nearby.  Both hold for all maps near the given ones, too.

## Main results

* `BareCurves.exists_defining_function`: a function that defines an embedded threefold near a point.
* `BareCurves.mfderiv_mem_range_threefoldDeriv`: the boundary is tangent to the threefold.
* `BareCurves.TendsC1.eventually_mem_boundary`: a manifold that leaves the threefold.
* `BareCurves.TendsC1.eventually_mem_boundary_of_eq`: two manifolds that leave it in different
  directions.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- **A function that defines an embedded threefold** near one of its points. -/
theorem exists_defining_function (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (m : M) :
    ∃ F : X → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F ∧ (∀ᶠ x in 𝓝 (i m), x ∈ range i → F x = 0) ∧
      ∀ v : E, (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (i m) v) = 0 →
        v ∈ range (threefoldDeriv (E := E) i m) := by
  let h := hi.isImmersion.isImmersionAt m
  obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (i m)).mem_iff.1
    (h.codChart.open_source.mem_nhds h.mem_codChart_source)
  let P : E →L[ℝ] E := h.equiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp h.equiv.symm.toContinuousLinearMap))
  have h1 {x} (hx : x ∈ h.codChart.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.codChart x :=
    contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hx
  have h2 : (fun x => χ x • P (h.codChart x)) =ᶠ[𝓝 (i m)] P ∘ h.codChart :=
    χ.eventuallyEq_one.mono fun x hx => by simp [hx]
  refine ⟨fun x => χ x • P (h.codChart x), contMDiff_of_tsupport fun x hx => χ.contMDiffAt.smul
    (P.contMDiff.contMDiffAt.comp x (h1 (hχ (tsupport_smul_subset_left (χ : X → ℝ) _ hx)))), ?_,
      fun v hv => ?_⟩
  · filter_upwards [h2, hO.mem_nhds (hOφ.ge h.mem_domChart_source)] with x hx hxO hxi
    obtain ⟨m', rfl⟩ := hxi
    rw [hx, comp_apply, codChart_apply h (hOφ.le hxO)]
    simp [P]
  · let C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.codChart (i m)
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => χ x • P (h.codChart x)) (i m) = P.comp C :=
      h2.mfderiv_eq.trans (P.hasMFDerivAt.comp (i m)
        ((h1 h.mem_codChart_source).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h4 : (h.equiv.symm (C v)).2 = 0 := by
      have h5 : P (C v) = 0 := (congrArg (fun T : E →L[ℝ] E => T v) h3).symm.trans hv
      exact congrArg Prod.snd (h.equiv.injective (h5.trans (map_zero h.equiv).symm))
    obtain ⟨w, hw⟩ := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
      h.domChart_mem_maximalAtlas).mfderiv_surjective h.mem_domChart_source (h.equiv.symm (C v)).1
    have h5 : h.equiv (mfderiv (𝓡 3) (𝓡 3) h.domChart m w, 0) = C v :=
      h.equiv.symm.injective ((h.equiv.symm_apply_apply _).trans (Prod.ext hw h4.symm))
    refine ⟨w, (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
      h.codChart_mem_maximalAtlas).mfderiv_injective h.mem_codChart_source ?_⟩
    exact (congrArg C (threefoldDeriv_eq_chartField h h.mem_domChart_source w)).trans
      ((mfderiv_chartField h.codChart_mem_maximalAtlas h.mem_codChart_source _).trans h5)

/-- The boundary of a manifold on an embedded threefold is tangent to it. -/
theorem mfderiv_mem_range_threefoldDeriv (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {n : ℕ} [NeZero n] {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace n) D]
    [IsManifold (𝓡∂ n) ∞ D] {f : D → X} {p : D} (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, E) f p)
    (hb : MapsTo f ((𝓡∂ n).boundary D) (range i)) (hp : p ∈ (𝓡∂ n).boundary D) {m : M}
    (hm : i m = f p) {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    (show E from mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p v) ∈ range (threefoldDeriv (E := E) i m) := by
  obtain ⟨ε, hε, γ, hγ, hγb, rfl, rfl⟩ := exists_boundary_path hp hv
  obtain ⟨F, hF, h0, h1⟩ := exists_defining_function hi m
  have hI := Ioo_mem_nhds (neg_neg_of_pos hε) hε
  have hγ' := (hγ.contMDiffAt hI).mdifferentiableAt (by simp)
  have h2 : F ∘ f ∘ γ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hI, (hf.comp (0 : ℝ) hγ').continuousAt.eventually (hm ▸ h0)] with t ht h
      using h (hb (hγb t ht))
  have h3 := h2.mfderiv_eq.trans (mfderiv_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)))
  rw [mfderiv_comp (0 : ℝ) (hF.mdifferentiable (by simp) _) (hf.comp (0 : ℝ) hγ'),
    mfderiv_comp (0 : ℝ) hf hγ'] at h3
  refine h1 _ ?_
  rw [hm]
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h3

variable {n n' : ℕ} [NeZero n] [NeZero n'] {κ D D' : Type*} {l : Filter κ} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace n) D] [IsManifold (𝓡∂ n) ∞ D] {f' : κ → D → X} {f : D → X}
  (h : TendsC1 (𝓡∂ n) 𝓘(ℝ, E) l f' f univ) (hf' : ∀ k, ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ (f' k))
  (hf : MDifferentiable (𝓡∂ n) 𝓘(ℝ, E) f)
  (hb : ∀ k, MapsTo (f' k) ((𝓡∂ n).boundary D) (range i)) {p : D} (hp : p ∈ (𝓡∂ n).boundary D)
  [TopologicalSpace D'] [ChartedSpace (EuclideanHalfSpace n') D'] [IsManifold (𝓡∂ n') ∞ D']
  {g' : κ → D' → X} {g : D' → X} (h' : TendsC1 (𝓡∂ n') 𝓘(ℝ, E) l g' g univ)
  (hg' : ∀ k, ContMDiff (𝓡∂ n') 𝓘(ℝ, E) ∞ (g' k)) (hg : MDifferentiable (𝓡∂ n') 𝓘(ℝ, E) g)
  (hb' : ∀ k, MapsTo (g' k) ((𝓡∂ n').boundary D') (range i)) {q : D'}
  (hq : q ∈ (𝓡∂ n').boundary D')

include h hf' hf hb hp

omit [FiniteDimensional ℝ E] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M] in
/-- Near a boundary point, a function that vanishes on the threefold grows like the distance from
the boundary, for all maps near the given one. -/
private theorem TendsC1.eventually_exists_norm_sub_le {F : X → E}
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F) (h0 : ∀ᶠ x in 𝓝 (f p), x ∈ range i → F x = 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in l ×ˢ 𝓝 p, ∃ y : ℝ, 0 ≤ y ∧ (y = 0 → q.2 ∈ (𝓡∂ n).boundary D) ∧
      ‖F (f' q.1 q.2) - y • (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (f p)
        (mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ))))‖ ≤ ε * y := by
  have h1 := (h.comp (hF.of_le (by simp)) (fun k => (hf' k).mdifferentiable (by simp))
    hf).eventually_exists_foot isOpen_univ (fun k => (hF.comp (hf' k)).contMDiffOn) (mem_univ p) hp
      ((h.tendsto (mem_univ p)).eventually h0) hε
  rw [mfderiv_comp p (hF.mdifferentiable (by simp) _) (hf p)] at h1
  filter_upwards [h1] with q ⟨b, hbD, y, hy, hyb, hF, hq⟩
  rw [comp_apply, comp_apply, hF (hb q.1 hbD), sub_zero] at hq
  exact ⟨y, hy, fun h => hyb h ▸ hbD, hq⟩

/-- **A manifold leaves the threefold at its boundary**, and so do those near it. -/
theorem TendsC1.eventually_mem_boundary (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {m : M}
    (hm : i m = f p) (hd : (show E from mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p
      (EuclideanSpace.single 0 (1 : ℝ))) ∉ range (threefoldDeriv (E := E) i m)) :
    ∀ᶠ q in l ×ˢ 𝓝 p, f' q.1 q.2 ∈ range i → q.2 ∈ (𝓡∂ n).boundary D := by
  obtain ⟨F, hF, h0, h1⟩ := exists_defining_function hi m
  rw [hm] at h0 h1
  have h2 := norm_pos_iff.2 fun h => hd (h1 _ h)
  filter_upwards [h.eventually_exists_norm_sub_le hf' hf hb hp hF h0 (half_pos h2),
    (h.tendsto (mem_univ p)).eventually h0] with q ⟨y, hy, hyD, hq⟩ hq0 hqi
  rw [hq0 hqi, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hy] at hq
  exact hyD (by nlinarith)

include h' hg' hg hb' hq

/-- **Two manifolds that leave the threefold in different directions** do not meet in the interior
nearby, and neither do those near them. -/
theorem TendsC1.eventually_mem_boundary_of_eq
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {m : M} (hm : i m = f p) (hm' : i m = g q)
    (hd : ∀ y z : ℝ, y • (show E from mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p
      (EuclideanSpace.single 0 (1 : ℝ))) - z • (show E from mfderiv (𝓡∂ n') 𝓘(ℝ, E) g q
        (EuclideanSpace.single 0 (1 : ℝ))) ∈ range (threefoldDeriv (E := E) i m) →
          y = 0 ∧ z = 0) :
    ∀ᶠ r in l ×ˢ 𝓝 (p, q), f' r.1 r.2.1 = g' r.1 r.2.2 →
      r.2.1 ∈ (𝓡∂ n).boundary D ∧ r.2.2 ∈ (𝓡∂ n').boundary D' := by
  obtain ⟨F, hF, h0, h1⟩ := exists_defining_function hi m
  let A (x : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x
  let a : E := mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ))
  let b : E := mfderiv (𝓡∂ n') 𝓘(ℝ, E) g q (EuclideanSpace.single 0 (1 : ℝ))
  let T : ℝ × ℝ →ₗ[ℝ] E := (LinearMap.fst ℝ ℝ ℝ).smulRight (A (f p) a) -
    (LinearMap.snd ℝ ℝ ℝ).smulRight (A (g q) b)
  have h2 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => by
    have h3 : A (i m) (x.1 • a - x.2 • b) = 0 := by
      rw [map_sub, map_smul, map_smul]
      nth_rw 1 [hm]
      rw [hm']
      exact hx
    obtain ⟨h4, h5⟩ := hd _ _ (h1 _ h3)
    exact Prod.ext h4 h5
  obtain ⟨c, hc, hc'⟩ := LinearMap.exists_antilipschitzWith T h2
  have hc0 : (0 : ℝ) < c := hc
  have h3 := h.eventually_exists_norm_sub_le hf' hf hb hp hF (hm ▸ h0) (ε := (4 * c)⁻¹)
    (by positivity)
  have h4 := h'.eventually_exists_norm_sub_le hg' hg hb' hq hF (hm' ▸ h0) (ε := (4 * c)⁻¹)
    (by positivity)
  filter_upwards [(tendsto_fst.prodMk ((continuous_fst.tendsto (p, q)).comp
    tendsto_snd)).eventually h3, (tendsto_fst.prodMk ((continuous_snd.tendsto (p, q)).comp
      tendsto_snd)).eventually h4] with r ⟨y, hy, hyD, hy'⟩ ⟨z, hz, hzD, hz'⟩ hr
  have h5 : ‖T (y, z)‖ ≤ (4 * c : ℝ)⁻¹ * z + (4 * c : ℝ)⁻¹ * y := by
    refine (congrArg norm ?_).trans_le ((norm_sub_le _ _).trans (add_le_add hz' hy'))
    rw [comp_apply, comp_apply, hr]
    exact (sub_sub_sub_cancel_left _ _ _).symm
  have h6 := hc'.le_mul_dist (y, z) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h6
  replace h6 := h6.trans (mul_le_mul_of_nonneg_left h5 hc0.le)
  rw [← mul_add, mul_inv, ← mul_assoc, mul_left_comm, mul_inv_cancel₀ hc0.ne'] at h6
  have h7 := (le_abs_self y).trans (norm_fst_le (y, z))
  have h8 := (le_abs_self z).trans (norm_snd_le (y, z))
  exact ⟨hyD (by linarith), hzD (by linarith)⟩

end BareCurves
