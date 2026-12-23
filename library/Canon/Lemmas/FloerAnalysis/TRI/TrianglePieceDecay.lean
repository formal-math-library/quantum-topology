/-
Triangles of a piece read in a chart family decay.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.GLUB.SectionEnds
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Triangles of a piece read in a chart family

A triangle of the piece of level `K` whose values lie in a chart family, with values there of norm
at most `r` less than the radius, is read as a map of the punctured strip with decay of one
constant: at the three ends the chart is static and vanishes at the vertices, so it is Lipschitz
in the distance to the vertex measured in the normed space of the target, and elsewhere only a
compact set of values is taken.

## Main results

* `FloerAnalysis.IsStripTarget.exists_fderiv_factor`: derivatives through the embedding.
* `FloerAnalysis.IsStripTarget.exists_end_lipschitz`: the estimate at a vertex.
* `FloerAnalysis.IsTriangleChart.exists_piece_decay`: the decay.
-/

open Set Filter Metric Topology
open HeegaardFloer (strip diskExtension stripMap realVectors)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T₀ T₁ : Set X} {e : X → E} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)}

/-- Near a point of the domain a smooth map of the plane and the target has the derivative along a
graph through that of the graph read in the normed space of the target. -/
theorem IsStripTarget.exists_fderiv_factor [FiniteDimensional ℝ E]
    (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W)
    {x : (ℝ × ℝ) × X} (hx : x ∈ W) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧ ∃ D : (ℝ × ℝ) × X → (ℝ × ℝ) × E →L[ℝ] (Fin d → ℂ),
      ContinuousOn D N ∧ ∀ (f : ℝ × ℝ → X) (S : Set (ℝ × ℝ)) (q : ℝ × ℝ),
        UniqueDiffWithinAt ℝ S q → ContinuousWithinAt f S q → (q, f q) ∈ N →
        DifferentiableWithinAt ℝ (e ∘ f) S q →
        fderivWithin ℝ (fun p => Ψ (p, f p)) S q = (D (q, f q)).comp
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderivWithin ℝ (e ∘ f) S q)) := by
  obtain ⟨V, U, G, hV, hxV, hVs, hU, hVU, hG, hGe⟩ := T.exists_leftInverse x.2
  set φ := chartAt (Fin d → ℂ) x.2
  set O₁ : Set ((ℝ × ℝ) × E) := univ ×ˢ (U ∩ G ⁻¹' φ.target)
  set Θ : (ℝ × ℝ) × E → (ℝ × ℝ) × X := fun p => (p.1, φ.symm (G p.2))
  have hΘ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞ Θ O₁ :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk (contMDiffOn_chart_symm.comp
      (hG.comp contDiff_snd.contDiffOn fun p hp => hp.2.1).contMDiffOn fun p hp => hp.2.2)
  set O := O₁ ∩ Θ ⁻¹' W
  have hO : IsOpen O := hΘ.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (hG.continuousOn.isOpen_inter_preimage hU φ.open_target)) hW
  have hH : ContDiffOn ℝ ∞ (Ψ ∘ Θ) O :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp (hΘ.mono inter_subset_left) inter_subset_right)
  set N : Set ((ℝ × ℝ) × X) := W ∩ univ ×ˢ V
  have hN : ∀ p ∈ N, (p.1, e p.2) ∈ O ∧ Θ (p.1, e p.2) = p := by
    rintro ⟨q, z⟩ ⟨hzW, -, hz⟩
    have h₁ : φ.symm (G (e z)) = z := by rw [hGe z hz, φ.left_inv (hVs hz)]
    refine ⟨⟨⟨trivial, hVU hz, ?_⟩, ?_⟩, Prod.ext rfl h₁⟩
    · show G (e z) ∈ φ.target
      rw [hGe z hz]
      exact φ.map_source (hVs hz)
    · show (q, φ.symm (G (e z))) ∈ W
      rw [h₁]
      exact hzW
  refine ⟨N, hW.inter (isOpen_univ.prod hV), ⟨hx, trivial, hxV⟩, inter_subset_left,
    fun p => fderiv ℝ (Ψ ∘ Θ) (p.1, e p.2),
    (hH.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      (continuous_fst.prodMk (T.contMDiff.continuous.comp continuous_snd)).continuousOn
      fun p hp => (hN p hp).1, fun f S q hS hf hq hd => ?_⟩
  have hev : (fun p => Ψ (p, f p)) =ᶠ[𝓝[S] q] fun p => (Ψ ∘ Θ) (p, e (f p)) := by
    filter_upwards [(continuousWithinAt_id.prodMk hf).preimage_mem_nhdsWithin
      ((hW.inter (isOpen_univ.prod hV)).mem_nhds hq)] with p hp
    exact congrArg Ψ (hN (p, f p) hp).2.symm
  rw [hev.fderivWithin_eq (congrArg Ψ (hN (q, f q) hq).2.symm)]
  exact (((hH.contDiffAt (hO.mem_nhds (hN _ hq).1)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasFDerivWithinAt q
      ((hasFDerivWithinAt_id q S).prodMk hd.hasFDerivWithinAt)).fderivWithin hS

/-- On a compact set of values the derivative along a graph is bounded by that of the graph read
in the normed space of the target. -/
theorem IsStripTarget.exists_fderiv_bound [FiniteDimensional ℝ E]
    (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W)
    {A : Set ((ℝ × ℝ) × X)} (hA : IsCompact A) (hAW : A ⊆ W) :
    ∃ L, 0 ≤ L ∧ ∀ (f : ℝ × ℝ → X) (S : Set (ℝ × ℝ)) (q : ℝ × ℝ), (q, f q) ∈ A →
      UniqueDiffWithinAt ℝ S q → ContinuousWithinAt f S q →
      DifferentiableWithinAt ℝ (e ∘ f) S q →
      ‖fderivWithin ℝ (fun p => Ψ (p, f p)) S q‖ ≤
        L * (1 + ‖fderivWithin ℝ (e ∘ f) S q‖) := by
  refine hA.induction_on ⟨0, le_rfl, fun f S q h => (h : _ ∈ (∅ : Set _)).elim⟩
    (fun s t hst ⟨L, hL, h⟩ => ⟨L, hL, fun f S q hq => h f S q (hst hq)⟩)
    (fun s t ⟨L₁, hL₁, h₁⟩ ⟨L₂, hL₂, h₂⟩ => ⟨L₁ + L₂, add_nonneg hL₁ hL₂,
      fun f S q hq hS hc hd => hq.elim
        (fun hq => (h₁ f S q hq hS hc hd).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hL₂) (by positivity)))
        fun hq => (h₂ f S q hq hS hc hd).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hL₁) (by positivity))⟩) fun x hx => ?_
  obtain ⟨N, hN, hxN, -, D, hD, hder⟩ := T.exists_fderiv_factor hW hΨ (hAW hx)
  set M := ‖D x‖ + 1
  have hM : ∀ᶠ p in 𝓝 x, ‖D p‖ ≤ M :=
    ((hD.continuousAt (hN.mem_nhds hxN)).norm.eventually (eventually_lt_nhds
      (lt_add_one ‖D x‖))).mono fun p hp => hp.le
  refine ⟨N ∩ {p | ‖D p‖ ≤ M}, nhdsWithin_le_nhds (inter_mem (hN.mem_nhds hxN) hM), M,
    by positivity, fun f S q hq hS hc hd => ?_⟩
  rw [hder f S q hS hc hq.1 hd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hq.2 ?_ (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.opNorm_prod]
  exact max_le (ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left zero_le_one)

/-- Where a chart along a curve of the plane vanishes at a point, a graph close to the point with
small gradient, both measured in the normed space of the target, is read small with small
differential. -/
theorem IsStripTarget.exists_end_lipschitz [FiniteDimensional ℝ E]
    (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W)
    {τ : ℝ → ℝ × ℝ} (hτ : ContDiff ℝ ∞ τ) {v : X}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, (τ s, v) ∈ W ∧ Ψ (τ s, v) = 0) :
    ∃ r > 0, ∃ L, 0 ≤ L ∧ ∀ (g : ℝ × ℝ → X) (S : Set (ℝ × ℝ)) (q : ℝ × ℝ) (ε : ℝ),
      UniqueDiffWithinAt ℝ S q → q.1 ∈ Icc (0 : ℝ) 1 → ContinuousWithinAt g S q →
      DifferentiableWithinAt ℝ (e ∘ g) S q → ε ≤ r → dist (e (g q)) (e v) ≤ ε →
      ‖fderivWithin ℝ (e ∘ g) S q‖ ≤ ε →
      ‖Ψ (τ q.1, g q)‖ ≤ L * ε ∧
        ‖fderivWithin ℝ (fun p => Ψ (τ p.1, g p)) S q‖ ≤ L * ε := by
  obtain ⟨V, U, G, hV, hvV, hVs, hU, hVU, hG, hGe⟩ := T.exists_leftInverse v
  set φ := chartAt (Fin d → ℂ) v
  set O₁ : Set (ℝ × E) := univ ×ˢ ((fun w => e v + w) ⁻¹' (U ∩ G ⁻¹' φ.target))
  set Θ : ℝ × E → (ℝ × ℝ) × X := fun p => (τ p.1, φ.symm (G (e v + p.2)))
  have hΘ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞ Θ O₁ :=
    (hτ.comp contDiff_fst).contMDiff.contMDiffOn.prodMk (contMDiffOn_chart_symm.comp
      (hG.comp (contDiff_const.add contDiff_snd).contDiffOn fun p hp => hp.2.1).contMDiffOn
      fun p hp => hp.2.2)
  set O := O₁ ∩ Θ ⁻¹' W
  have hO : IsOpen O := hΘ.continuousOn.isOpen_inter_preimage (isOpen_univ.prod
    ((hG.continuousOn.isOpen_inter_preimage hU φ.open_target).preimage (by fun_prop))) hW
  have hH : ContDiffOn ℝ ∞ (Ψ ∘ Θ) O :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp (hΘ.mono inter_subset_left) inter_subset_right)
  have hev : φ.symm (G (e v)) = v := by rw [hGe v hvV, φ.left_inv (hVs hvV)]
  have hzero : Icc (0 : ℝ) 1 ×ˢ {(0 : E)} ⊆ O := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · simpa using hVU hvV
    · simp only [mem_preimage, add_zero, hGe v hvV]
      exact φ.map_source (hVs hvV)
    · simp only [mem_preimage, Θ, add_zero, hev]
      exact (hv s hs).1
  obtain ⟨A, B, -, hBo, hA, hB, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hzero
  obtain ⟨V', hV', rfl⟩ := T.isClosedEmbedding.isInducing.isOpen_iff.1 hV
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hV'.mem_nhds hvV)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hBo.mem_nhds (hB (mem_singleton (0 : E))))
  set r := min r₁ r₂
  have hsub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) r ⊆ O := fun p hp =>
    hAB ⟨hA hp.1, hball₂ (closedBall_subset_closedBall (min_le_right _ _) hp.2)⟩
  obtain ⟨L, hL⟩ := GLUB.exists_comp_bound (G := Ψ ∘ Θ) hO hsub hH fun s hs => by
    simp only [Function.comp_apply, Θ, add_zero, hev]
    exact (hv s hs).2
  refine ⟨r, lt_min hr₁ hr₂, max L 0, le_max_right _ _, fun g S q ε hS hq hg hd hεr h0 h1 => ?_⟩
  have hε : 0 ≤ ε := dist_nonneg.trans h0
  rw [dist_eq_norm] at h0
  have hball : ∀ p, ‖e (g p) - e v‖ ≤ r₁ → (Ψ ∘ Θ) (p.1, e (g p) - e v) = Ψ (τ p.1, g p) := by
    intro p hp
    have hpV : g p ∈ e ⁻¹' V' := hball₁ (by rwa [mem_closedBall, dist_eq_norm])
    simp only [Function.comp_apply, Θ, add_sub_cancel, hGe _ hpV, φ.left_inv (hVs hpV)]
  have hfd : fderivWithin ℝ (fun p => e (g p) - e v) S q = fderivWithin ℝ (e ∘ g) S q :=
    fderivWithin_sub_const (f := e ∘ g) (e v)
  obtain ⟨k₀, k₁⟩ := hL (fun p => e (g p) - e v) S q ε hS hq
    (mem_closedBall_zero_iff.2 (h0.trans hεr)) (hd.sub_const _) h0 (hfd ▸ h1)
  have hqv := hball q ((h0.trans hεr).trans (min_le_left _ _))
  refine ⟨(hqv ▸ k₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε), ?_⟩
  have heq : (fun p => Ψ (τ p.1, g p)) =ᶠ[𝓝[S] q] fun p => (Ψ ∘ Θ) (p.1, e (g p) - e v) := by
    filter_upwards [hg.preimage_mem_nhdsWithin ((T.isClosedEmbedding.continuous.continuousAt
      (x := g q)).preimage_mem_nhds (hV'.mem_nhds (hball₁ (by
        rw [mem_closedBall, dist_eq_norm]
        exact (h0.trans hεr).trans (min_le_left _ _)))))] with p hp
    simp only [Function.comp_apply, Θ, add_sub_cancel, hGe _ hp, φ.left_inv (hVs hp)]
  rw [heq.fderivWithin_eq hqv.symm]
  exact k₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)

/-- Deep in the coordinate at the puncture of the triangle the point is at a distance from the
puncture comparable to the exponential of the height, and the change of variable multiplies
gradients by at most a multiple of it. -/
theorem exists_cornerInv_estimate {y : ℝ × ℝ}
    (hdeep : Real.exp (π * y.2) ≤ 1 / 4) :
    Real.exp (π * y.2) / 16 ≤ ‖holoMap (cornerInv 0) y‖ ∧
      ‖holoMap (cornerInv 0) y‖ ≤ Real.exp (π * y.2) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (holoMap (cornerInv 0)) L y ∧
        ‖L‖ ≤ 4 * Real.exp (π * y.2) := by
  set w := Complex.equivRealProdCLM.symm y with hw
  set ε := Complex.exp (-(π * Complex.I * w)) with hεdef
  have hεn : ‖ε‖ = Real.exp (π * y.2) := by
    rw [hεdef, Complex.norm_exp]
    simp [hw, Complex.equivRealProdCLM_symm_apply]
  have hπ : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have h1ε : 1 / 2 ≤ ‖1 - ε‖ := by
    have := norm_sub_norm_le (1 : ℂ) ε
    rw [norm_one] at this
    linarith
  have hs : 1 - ε ∈ Complex.slitPlane := Or.inl (by
    have := Complex.re_le_norm ε
    simp only [Complex.sub_re, Complex.one_re]
    linarith)
  have hup : ‖Complex.log (1 - ε)‖ ≤ 3 / 2 * ‖ε‖ := by
    have := Complex.norm_log_one_add_half_le_self (z := -ε) (by rw [norm_neg]; linarith)
    rwa [norm_neg, ← sub_eq_add_neg] at this
  have hlow : ‖ε‖ ≤ 2 * ‖Complex.log (1 - ε)‖ := by
    have := Complex.norm_exp_sub_one_le (x := Complex.log (1 - ε)) (by linarith)
    rwa [Complex.exp_log (Complex.slitPlane_ne_zero hs),
      show (1 : ℂ) - ε - 1 = -ε by ring, norm_neg] at this
  have hval : ‖cornerInv 0 w‖ = ‖Complex.log (1 - ε)‖ / π := by
    rw [cornerInv, Complex.ofReal_zero, zero_mul, zero_add, norm_div, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set z := cornerInv 0 w with hz
  have hτ : holoMap (cornerInv 0) y = (z.re, z.im) := by
    simp [holoMap, ← hw, ← hz, Complex.equivRealProdCLM_apply]
  rw [hτ]
  refine ⟨?_, ?_, planeMul (ε / (1 - ε)), ?_, ?_⟩
  · have h₁ : ‖z‖ ≤ 2 * ‖(z.re, z.im)‖ := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      simp only [Prod.norm_def, Real.norm_eq_abs]
      linarith [le_max_left |z.re| |z.im|, le_max_right |z.re| |z.im|]
    have h₂ : ‖Complex.log (1 - ε)‖ = ‖z‖ * π := by
      rw [hval, div_mul_cancel₀ _ Real.pi_ne_zero]
    nlinarith [Real.pi_le_four, norm_nonneg z]
  · refine le_trans ?_ (hεn ▸ (le_of_eq_of_le hval ?_ : ‖z‖ ≤ ‖ε‖))
    · simp only [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
    · rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three, norm_nonneg ε]
  · have h : HasDerivAt (cornerInv 0) (ε / (1 - ε)) w := by
      have he : HasDerivAt (fun w => Complex.exp (-(π * Complex.I * w)))
          (ε * -(π * Complex.I)) w := by
        simpa using ((hasDerivAt_id w).const_mul (π * Complex.I : ℂ)).neg.cexp
      refine ((((he.const_sub 1).clog hs).div_const (π * Complex.I : ℂ)).const_add
        _).congr_deriv ?_
      rw [← hεdef]
      field_simp
    exact hasFDerivAt_holoMap h
  · have hk : ‖ε / (1 - ε)‖ ≤ 2 * Real.exp (π * y.2) := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg ε]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 2 * ‖ε / (1 - ε)‖ ≤ 4 * Real.exp (π * y.2) by linarith) (norm_nonneg x))
    rw [planeMul_apply]
    generalize ε / (1 - ε) = k
    simp only [Prod.norm_def, Real.norm_eq_abs]
    have h1 := Complex.abs_re_le_norm k
    have h2 := Complex.abs_im_le_norm k
    have hx1 := le_max_left |x.1| |x.2|
    have hx2 := le_max_right |x.1| |x.2|
    refine max_le ((abs_sub _ _).trans ?_) ((abs_add_le _ _).trans ?_) <;>
      · simp only [abs_mul]
        nlinarith [abs_nonneg x.1, abs_nonneg x.2, abs_nonneg k.re, abs_nonneg k.im]

/-- Composed with the inverse of the coordinate at the puncture a map of the strip has its
gradient multiplied by at most a multiple of the exponential of the height. -/
theorem norm_fderivWithin_comp_cornerInv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {y : ℝ × ℝ} (hy : y ∈ strip) (ht : y.2 < 0)
    (hdeep : Real.exp (π * y.2) ≤ 1 / 4)
    (hf : DifferentiableWithinAt ℝ f strip (holoMap (cornerInv 0) y)) :
    DifferentiableWithinAt ℝ (f ∘ holoMap (cornerInv 0)) strip y ∧
      ‖fderivWithin ℝ (f ∘ holoMap (cornerInv 0)) strip y‖ ≤
        ‖fderivWithin ℝ f strip (holoMap (cornerInv 0) y)‖ * (4 * Real.exp (π * y.2)) := by
  obtain ⟨-, -, L, hL, hLn⟩ := exists_cornerInv_estimate hdeep
  have hmem : holoMap (cornerInv 0) ⁻¹' strip ∈ 𝓝[strip] y :=
    mem_nhdsWithin.2 ⟨{p | p.2 < 0}, isOpen_lt continuous_snd continuous_const, ht,
      fun p hp => ((cornerInv_point hp.2.1 hp.1).1).1⟩
  have hd := (hf.hasFDerivWithinAt.comp y
    (hL.hasFDerivWithinAt (s := strip ∩ holoMap (cornerInv 0) ⁻¹' strip))
    inter_subset_right).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hmem)
  refine ⟨hd.differentiableWithinAt, ?_⟩
  rw [hd.fderivWithin (TR.uniqueDiffOn_strip y hy)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hLn (norm_nonneg _))

variable {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {ρ R : ℝ} {K : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The strip form of a map smooth off the vertices is smooth on the punctured strip. -/
theorem contMDiffOn_stripForm_triangle {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) triangleStrip := by
  rw [stripForm_eq_cornerForm]
  refine hsm.comp (fun q hq => (contDiffAt_discChart_coord hq.1.1).contMDiffAt.contMDiffWithinAt)
    fun q hq => ?_
  show discChart 1 (q.1 + q.2 * Complex.I) ∈ puncturedTriangle
  rw [discChart, one_mul]
  exact trianglePoint_mem hq

/-- **Decay of the triangles of a piece in a chart family.** -/
theorem IsTriangleChart.exists_piece_decay [FiniteDimensional ℝ E]
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hK : 0 < K) {r : ℝ} (hr : r < ρ) :
    ∃ K', 0 ≤ K' ∧ ∀ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyTriangle Tα Tβ Tγ x y v u →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle →
      IsPieceTriangle e x y v K u →
      (∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r) →
      Punctured.HasPuncturedDecay {0} K' (1 / K) fun q => Ψ (q, stripForm u q) := by
  have hR := h.time_nonneg
  set τc : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -(R + 1))
  have hτc : ∀ s ∈ Icc (0 : ℝ) 1, τc s ∈ triangleStrip ∧ cornerCoord (τc s) = (s, -(R + 1)) :=
    fun s hs => ⟨(cornerInv_point (w := (s, -(R + 1))) hs (show -(R + 1) < 0 by linarith)).1,
      (cornerInv_point (w := (s, -(R + 1))) hs (show -(R + 1) < 0 by linarith)).2.1⟩
  have hτd : ContDiff ℝ ∞ τc := contDiff_iff_contDiffAt.2 fun s =>
    (Punctured.contDiffAt_cornerInv (show -(R + 1) < 0 by linarith)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have hstrip : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ≠ 0 → ((s, t) : ℝ × ℝ) ∈ triangleStrip :=
    fun hs ht => ⟨⟨hs, mem_univ _⟩, fun h0 => ht (congrArg Prod.snd (mem_singleton_iff.1 h0))⟩
  obtain ⟨rp, hrp, Lp, hLp, hp⟩ := T.exists_end_lipschitz h.isOpen_target h.contMDiffOn_inverse
    (τ := fun s => (s, R + 1)) (contDiff_id.prodMk contDiff_const) (v := v)
    fun s hs => h.inverse_top (hstrip hs (by linarith)) (lt_add_one R)
  obtain ⟨rn, hrn, Ln, hLn, hn⟩ := T.exists_end_lipschitz h.isOpen_target h.contMDiffOn_inverse
    (τ := fun s => (s, -(R + 1))) (contDiff_id.prodMk contDiff_const) (v := x)
    fun s hs => h.inverse_bottom (hstrip hs (by linarith)) (show -(R + 1) < -R by linarith)
  obtain ⟨rc, hrc, Lc, hLc, hcn⟩ := T.exists_end_lipschitz h.isOpen_target h.contMDiffOn_inverse
    hτd (v := y) fun s hs => h.inverse_corner (hτc s hs).1 (by
      rw [(hτc s hs).2]; show -(R + 1) < -R; linarith)
  obtain ⟨D, hDR, hD⟩ : ∃ D, max (R + 1) 1 ≤ D ∧
      64 * K * Real.exp (-D / K) ≤ min (min rp rn) rc := by
    have hlim : Tendsto (fun D => 64 * K * Real.exp (-D / K)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const hK)).const_mul (64 * K)
    obtain ⟨D, h₁, h₂⟩ := ((eventually_ge_atTop (max (R + 1) 1)).and
      (hlim.eventually_le_const (lt_min (lt_min hrp hrn) hrc))).exists
    exact ⟨D, h₁, h₂⟩
  have hD1 : 1 ≤ D := (le_max_right _ _).trans hDR
  have hDR' : R < D := by linarith [(le_max_left (R + 1) 1).trans hDR]
  -- the compact part
  set Y : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-D) 0) ∩ {w | Real.exp (2 * π * w.2) ≤ 1 / 16}
  have hY : ∀ w ∈ Y, w.2 < 0 := fun w hw => by
    have h' : Real.exp (2 * π * w.2) < 1 := (show _ ≤ _ from hw.2).trans_lt (by norm_num)
    nlinarith [Real.exp_lt_one_iff.1 h', Real.pi_pos]
  set M : Set (ℝ × ℝ) := ((Icc (0 : ℝ) 1 ×ˢ Icc (-D) D) ∩
      {q | 1 / 256 ≤ cornerSize 0 (Complex.equivRealProdCLM.symm q)}) ∪
    holoMap (cornerInv 0) '' Y
  have hM : IsCompact M :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (contDiff_cornerSize 0).continuous)).union
    (((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (by fun_prop) continuous_const)).image_of_continuousOn fun w hw =>
        (Punctured.contDiffAt_cornerInv (n := (0 : WithTop ℕ∞))
          (hY w hw)).continuousAt.continuousWithinAt)
  have hMs : M ⊆ triangleStrip := by
    rintro q (hq | ⟨w, hw, rfl⟩)
    · refine ⟨⟨hq.1.1, mem_univ _⟩, fun h0 => ?_⟩
      have h' := hq.2
      rw [mem_singleton_iff.1 h0] at h'
      norm_num [cornerSize, cornerExp] at h'
    · exact (cornerInv_point hw.1.1 (hY w hw)).1
  obtain ⟨m, hm, hmM⟩ : ∃ m > 0, ∀ q ∈ M, m ≤ punctureWeight q :=
    hM.exists_forall_le' (continuous_norm.min continuous_const).continuousOn
      fun q hq => punctureWeight_pos (hMs hq).2
  set A := (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, Φ q)) '' (M ×ˢ closedBall 0 r)
  have hsrc : M ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ V := fun q hq =>
    h.subset_source ⟨hMs hq.1, closedBall_subset_ball hr hq.2⟩
  obtain ⟨L, hL, hLA⟩ := T.exists_fderiv_bound h.isOpen_target h.contMDiffOn_inverse
    (A := A) ((hM.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (continuous_fst.continuousOn.prodMk (h.contMDiffOn.continuousOn.mono hsrc)))
    (by rintro _ ⟨q, hq, rfl⟩; exact (h.left_inv q (hsrc hq)).1)
  set B := L * (1 + K / m)
  have hB : 0 ≤ B := by positivity
  refine ⟨(|r| + 4 * B) * Real.exp (D / K) + (Lp * K + Ln * K + Lc * (64 * K)), by positivity,
    fun u hu hsm hpc hin => ?_⟩
  set g := stripForm u with hg
  have hgm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g triangleStrip :=
    contMDiffOn_stripForm_triangle hsm
  have hfd : ContDiffOn ℝ ∞ (fun q => Ψ (q, g q)) triangleStrip :=
    contMDiffOn_iff_contDiffOn.1
      (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hgm) fun q hq => (hin q hq).1)
  have hnhds : ∀ q ∈ triangleStrip, triangleStrip ∈ 𝓝[strip] q := fun q hq =>
    mem_nhdsWithin.2 ⟨{0}ᶜ, isClosed_singleton.isOpen_compl, hq.2, fun z hz => ⟨hz.2, hz.1⟩⟩
  have hgc : ∀ q ∈ triangleStrip, ContinuousWithinAt g strip q := fun q hq =>
    (hgm.continuousOn q hq).mono_of_mem_nhdsWithin (hnhds q hq)
  have hgd : ∀ q ∈ triangleStrip, DifferentiableWithinAt ℝ (e ∘ g) strip q := fun q hq =>
    (((contDiffOn_comp_stripForm T.contMDiff hsm).differentiableOn (by simp)) q
      hq).mono_of_mem_nhdsWithin (hnhds q hq)
  have hfdw : ∀ q ∈ triangleStrip, DifferentiableWithinAt ℝ (fun q => Ψ (q, g q)) strip q :=
    fun q hq => ((hfd.differentiableOn (by simp)) q hq).mono_of_mem_nhdsWithin (hnhds q hq)
  have hMB : ∀ q ∈ M, ‖fderivWithin ℝ (fun q => Ψ (q, g q)) strip q‖ ≤ B := fun q hq => by
    have hqs := hMs hq
    refine (hLA g strip q ⟨(q, Ψ (q, g q)), ⟨hq, mem_closedBall_zero_iff.2 (hin q hqs).2⟩,
      Prod.ext rfl (h.right_inv _ (hin q hqs).1).2⟩ (TR.uniqueDiffOn_strip q hqs.1) (hgc q hqs)
      (hgd q hqs)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (hpc.norm_fderiv_le_div hK hm hqs (hmM q hq)) 1) hL
  have hKt : ∀ {t : ℝ}, D ≤ |t| → K * Real.exp (-|t| / K) ≤ min (min rp rn) rc := fun {t} ht =>
    le_trans (by
      calc K * Real.exp (-|t| / K) ≤ K * Real.exp (-D / K) := by gcongr
        _ ≤ 64 * K * Real.exp (-D / K) := mul_le_mul_of_nonneg_right (by linarith)
            (Real.exp_pos _).le) hD
  have hk : ∀ t : ℝ, -(1 / K) * |t| = -|t| / K := fun t => by ring
  have hmid : ∀ {a t : ℝ}, a ≤ |r| + 4 * B → |t| ≤ D →
      a ≤ (|r| + 4 * B) * Real.exp (D / K) * Real.exp (-|t| / K) := fun {a t} ha ht => by
    rw [mul_assoc, ← Real.exp_add]
    refine ha.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
    rw [← add_div]
    exact div_nonneg (by linarith) hK.le
  refine ⟨?_, fun q hq hedge => ?_, fun q hq hge => ?_, fun c hc w hw hle => ?_⟩
  · rw [puncturedStrip_zero]
    exact hfd.of_le (by simp)
  · rw [puncturedStrip_zero] at hq
    have hΦ : Φ (q, Ψ (q, g q)) = g q := (h.right_inv _ (hin q hq).1).2
    have hb : Ψ (q, g q) ∈ ball (0 : Fin d → ℂ) ρ :=
      mem_ball_zero_iff.2 ((hin q hq).2.trans_lt hr)
    obtain ⟨s, t⟩ := q
    have hre : ((s : ℂ) + t * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1.1
    have hval : g (s, t) = u ⟨stripMap (s + t * Complex.I), mem_closedBall_zero_iff.2
        (HeegaardFloer.norm_stripMap_le hre.1 hre.2)⟩ := StripDisc.diskExtension_apply _
    rcases hedge with rfl | rfl
    · have ht : t ≠ 0 := fun h0 => hq.2 (by simp [h0])
      have hn := HeegaardFloer.norm_stripMap_of_re_eq_zero
        (w := ((0 : ℝ) : ℂ) + t * Complex.I) (by simp)
      have hneg := (HeegaardFloer.re_stripMap_neg_of_re_eq_zero
        (w := ((0 : ℝ) : ℂ) + t * Complex.I) (by simp)).le
      rcases ht.lt_or_gt with ht | ht
      · exact (h.edge_lower t ht _ hb).1 (hΦ.symm ▸ hval.symm ▸ hu.2.2.2.2.1 _ hn hneg
          ((im_stripMap_neg_iff (by simp)).2 (by simpa using ht)).le)
      · exact (h.edge_upper t ht _ hb).1 (hΦ.symm ▸ hval.symm ▸ hu.2.2.2.2.2 _ hn hneg
          ((im_stripMap_pos_iff (by simp)).2 (by simpa using ht)).le)
    · exact (h.edge_one t _ hb).1 (hΦ.symm ▸ hval.symm ▸ hu.2.2.2.1 _
        (HeegaardFloer.norm_stripMap_of_re_eq_one (by simp))
        (HeegaardFloer.re_stripMap_pos_of_re_eq_one (by simp)).le)
  · rw [puncturedStrip_zero] at hq
    rw [hk]
    rcases le_or_gt |q.2| D with ht | ht
    · have hqM : q ∈ M := Or.inl ⟨⟨hq.1.1, abs_le.1 ht⟩, hge 0 (Finset.mem_singleton_self 0)⟩
      refine ⟨(hmid (by linarith [(hin q hq).2, le_abs_self r]) ht).trans ?_,
        (hmid (by linarith [hMB q hqM, abs_nonneg r]) ht).trans ?_⟩ <;>
      · refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (Real.exp_pos _).le
        positivity
    · have hweight : punctureWeight q = 1 := min_eq_right (by
        have : |q.2| ≤ ‖q‖ := (Real.norm_eq_abs q.2).symm.le.trans (norm_snd_le q)
        linarith)
      have hgr := hpc.norm_fderiv_le q hq
      rw [hweight, one_mul, Real.one_rpow, mul_one] at hgr
      have hsmall := hKt ht.le
      rcases le_total 0 q.2 with h0 | h0
      · rw [abs_of_nonneg h0] at hgr hsmall ht
        rw [abs_of_nonneg h0]
        have hev : (fun p => Ψ (p, g p)) =ᶠ[𝓝[strip] q] fun p => Ψ ((p.1, R + 1), g p) := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds
            (show R < q.2 by linarith)), hnhds q hq] with p hp hpT
          exact ((h.inverse_static_pos (hin p hpT).1 hp (lt_add_one R)).2).symm
        have hq' := hev.eq_of_nhdsWithin hq.1
        obtain ⟨k₀, k₁⟩ := hp g strip q _ (TR.uniqueDiffOn_strip q hq.1) hq.1.1 (hgc q hq)
          (hgd q hq) (hsmall.trans ((min_le_left _ _).trans (min_le_left _ _)))
          (hpc.dist_right_le q hq h0) hgr
        rw [← hq'] at k₀
        rw [← hev.fderivWithin_eq hq'] at k₁
        have hle : Lp * (K * Real.exp (-q.2 / K)) ≤
            ((|r| + 4 * B) * Real.exp (D / K) + (Lp * K + Ln * K + Lc * (64 * K))) *
              Real.exp (-q.2 / K) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : 0 ≤ (|r| + 4 * B) * Real.exp (D / K) := by positivity
          linarith [mul_nonneg hLn hK.le, mul_nonneg hLc hK.le]
        exact ⟨k₀.trans hle, k₁.trans hle⟩
      · rw [abs_of_nonpos h0] at hgr hsmall ht
        rw [abs_of_nonpos h0]
        have hev : (fun p => Ψ (p, g p)) =ᶠ[𝓝[strip] q] fun p => Ψ ((p.1, -(R + 1)), g p) := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds
            (show q.2 < -R by linarith)), hnhds q hq] with p hp hpT
          exact ((h.inverse_static_neg (hin p hpT).1 hp
            (show -(R + 1) < -R by linarith)).2).symm
        have hq' := hev.eq_of_nhdsWithin hq.1
        obtain ⟨k₀, k₁⟩ := hn g strip q _ (TR.uniqueDiffOn_strip q hq.1) hq.1.1 (hgc q hq)
          (hgd q hq) (hsmall.trans ((min_le_left _ _).trans (min_le_right _ _)))
          (by simpa using hpc.dist_left_le q hq h0) hgr
        rw [← hq'] at k₀
        rw [← hev.fderivWithin_eq hq'] at k₁
        have hle : Ln * (K * Real.exp (- -q.2 / K)) ≤
            ((|r| + 4 * B) * Real.exp (D / K) + (Lp * K + Ln * K + Lc * (64 * K))) *
              Real.exp (- -q.2 / K) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : 0 ≤ (|r| + 4 * B) * Real.exp (D / K) := by positivity
          linarith [mul_nonneg hLp hK.le, mul_nonneg hLc hK.le]
        exact ⟨k₀.trans hle, k₁.trans hle⟩
  · rw [Finset.mem_singleton] at hc
    subst hc
    have hw2 : w.2 < 0 := by
      have : Real.exp (2 * π * w.2) < 1 := hle.trans_lt (by norm_num)
      nlinarith [Real.exp_lt_one_iff.1 this, Real.pi_pos]
    have hE : Real.exp (π * w.2) ≤ 1 / 4 := by
      have : Real.exp (2 * π * w.2) = Real.exp (π * w.2) * Real.exp (π * w.2) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (π * w.2)]
    set κ := holoMap (cornerInv 0) with hκ
    obtain ⟨hlow, hup', Lk, hLk, -⟩ := exists_cornerInv_estimate hE
    obtain ⟨hκT, hκc, -⟩ := cornerInv_point hw.1 hw2
    have hmem : κ ⁻¹' strip ∈ 𝓝[strip] w := by
      refine mem_nhdsWithin.2 ⟨{p | p.2 < 0}, isOpen_lt continuous_snd continuous_const, hw2,
        fun p hp => ((cornerInv_point hp.2.1 hp.1).1).1⟩
    obtain ⟨-, hbd⟩ := norm_fderivWithin_comp_cornerInv_le hw hw2 hE (hfdw _ hκT)
    change ‖Ψ (κ w, g (κ w))‖ ≤ _ ∧
      ‖fderivWithin ℝ ((fun q => Ψ (q, g q)) ∘ κ) strip w‖ ≤ _
    have hkw : 1 / K * w.2 = -|w.2| / K := by rw [abs_of_neg hw2]; ring
    rw [hkw]
    rcases le_or_gt |w.2| D with ht | ht
    · have hqM : κ w ∈ M := Or.inr ⟨w, ⟨⟨hw.1, by linarith [abs_of_neg hw2], hw2.le⟩, hle⟩, rfl⟩
      have h4 : ‖fderivWithin ℝ ((fun q => Ψ (q, g q)) ∘ κ) strip w‖ ≤ |r| + 4 * B := by
        refine hbd.trans ?_
        have := mul_le_mul (hMB _ hqM) (show 4 * Real.exp (π * w.2) ≤ 4 by linarith)
          (by positivity) hB
        linarith [abs_nonneg r]
      refine ⟨(hmid (by linarith [(hin _ hκT).2, le_abs_self r]) ht).trans ?_,
        (hmid h4 ht).trans ?_⟩ <;>
      · refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (Real.exp_pos _).le
        positivity
    · set Ew := Real.exp (π * w.2)
      have hEw : 0 < Ew := Real.exp_pos _
      have hweight : punctureWeight (κ w) = ‖κ w‖ := min_eq_left (by linarith)
      have hpow : punctureWeight (κ w) ^ (1 / K) ≤ Real.exp (-|w.2| / K) := by
        refine (Real.rpow_le_rpow (punctureWeight_pos hκT.2).le (hweight ▸ hup')
          (by positivity)).trans ?_
        rw [← Real.exp_mul, abs_of_neg hw2, neg_neg, mul_one_div]
        exact Real.exp_le_exp.2 ((div_le_div_iff_of_pos_right hK).2 (by
          nlinarith [Real.pi_gt_three]))
      have hdist : dist (e (g (κ w))) (e y) ≤ 64 * K * Real.exp (-|w.2| / K) :=
        (hpc.dist_corner_le _ hκT).trans (by
          refine mul_le_mul (by linarith) hpow (Real.rpow_nonneg (punctureWeight_pos hκT.2).le _)
            (by positivity))
      obtain ⟨hegd, hegn⟩ := norm_fderivWithin_comp_cornerInv_le hw hw2 hE (hgd _ hκT)
      have hgr : ‖fderivWithin ℝ ((e ∘ g) ∘ κ) strip w‖ ≤ 64 * K * Real.exp (-|w.2| / K) := by
        refine hegn.trans ?_
        have h1 : ‖κ w‖ * ‖fderivWithin ℝ (e ∘ g) strip (κ w)‖ ≤
            K * Real.exp (-|w.2| / K) := by
          rw [← hweight]
          refine (hpc.norm_fderiv_le _ hκT).trans ((mul_le_of_le_one_right (mul_nonneg hK.le
            (Real.rpow_nonneg (punctureWeight_pos hκT.2).le _)) ?_).trans
            (mul_le_mul_of_nonneg_left hpow hK.le))
          exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.2 (abs_nonneg _)) hK.le)
        nlinarith [mul_le_mul_of_nonneg_right hlow
          (norm_nonneg (fderivWithin ℝ (e ∘ g) strip (κ w)))]
      have hgκ : ContinuousWithinAt (g ∘ κ) strip w :=
        ((hgc _ hκT).comp (hLk.continuousAt.continuousWithinAt (s := strip ∩ κ ⁻¹' strip))
          inter_subset_right).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hmem)
      have hev : (fun q => Ψ (q, g q)) ∘ κ =ᶠ[𝓝[strip] w]
          fun p => Ψ (τc p.1, g (κ p)) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds
            (show w.2 < -R by linarith [abs_of_neg hw2]))] with p hp hpR
        obtain ⟨hpT, hpc', -⟩ := cornerInv_point hp.1 (show p.2 < 0 by linarith [hpR])
        refine ((h.inverse_static_corner (hin _ hpT).1 hpT (hτc p.1 hp.1).1 ?_ ?_ ?_).2).symm
        · rw [hpc']; exact hpR
        · rw [(hτc p.1 hp.1).2]; show -(R + 1) < -R; linarith
        · rw [hpc', (hτc p.1 hp.1).2]
      obtain ⟨k₀, k₁⟩ := hcn (g ∘ κ) strip w _ (TR.uniqueDiffOn_strip w hw) hw.1 hgκ hegd
        (le_trans (by
          have : Real.exp (-|w.2| / K) ≤ Real.exp (-D / K) := by gcongr
          exact mul_le_mul_of_nonneg_left this (by positivity)) (hD.trans (min_le_right _ _)))
        hdist hgr
      have hq' := hev.eq_of_nhdsWithin hw
      rw [show Ψ (τc w.1, (g ∘ κ) w) = Ψ (κ w, g (κ w)) from hq'.symm] at k₀
      rw [show fderivWithin ℝ (fun p => Ψ (τc p.1, (g ∘ κ) p)) strip w =
        fderivWithin ℝ ((fun q => Ψ (q, g q)) ∘ κ) strip w from
          (hev.fderivWithin_eq hq').symm] at k₁
      have hle' : Lc * (64 * K * Real.exp (-|w.2| / K)) ≤
          ((|r| + 4 * B) * Real.exp (D / K) + (Lp * K + Ln * K + Lc * (64 * K))) *
            Real.exp (-|w.2| / K) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have : 0 ≤ (|r| + 4 * B) * Real.exp (D / K) := by positivity
        linarith [mul_nonneg hLp hK.le, mul_nonneg hLn hK.le]
      exact ⟨k₀.trans hle', k₁.trans hle'⟩

end FloerAnalysis
