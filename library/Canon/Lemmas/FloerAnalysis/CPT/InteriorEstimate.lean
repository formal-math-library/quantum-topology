/-
Bounds on all derivatives away from the edges of the strip, on the scale of the gradient.
-/
import Canon.Lemmas.FloerAnalysis.CPT.ChartReading
import Canon.Lemmas.FloerAnalysis.CPT.EdgeEstimate
import Canon.Lemmas.FloerAnalysis.REG.InteriorBootstrap

/-!
# Derivative bounds in the interior

A solution whose gradient is at most `2 / l` on a square of size `δ l` in the open strip has
derivatives at the centre bounded by powers of `1 / l`.

## Main results

* `FloerAnalysis.exists_interior_estimate`: the bounds near a point of the manifold.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : ι → Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X}

/-- **The estimate in the interior.**  Near a point `x`: there are `ε`, `δ₁ > 0` such that, for
every `δ ≤ δ₁` and every order `k`, a solution that maps the rescaled square of size `δ` at a
point `c` of the open strip within `ε` of `x`, with gradient at most `2 / l` there, has
derivatives of order `k` at most `C / l ^ k` at `c`. -/
theorem exists_interior_estimate (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i)) (x : X) :
    ∃ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₁, ∀ k : ℕ, ∃ C : ℝ, ∀ (i : ι) (l : ℝ) (c : ℝ × ℝ),
      0 < l → l ≤ 1 →
      (∀ ζ ∈ ball (0 : ℝ × ℝ) δ, scaleMap 1 l c ζ ∈ D i ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
        dist (e (v i (scaleMap 1 l c ζ))) (e x) < ε) →
      (∀ ζ ∈ ball (0 : ℝ × ℝ) δ,
        ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) (scaleMap 1 l c ζ)‖ ≤ 2 / l) →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) c‖ ≤ C * l⁻¹ ^ k := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set φ := chartAt E x
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ φ.source := mem_chart_source E x
  set y₀ := φ x
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hx))
  set K := closedBall y₀ r₀
  have hKc : IsCompact K := isCompact_closedBall y₀ r₀
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall y₀ r₀)
    ⟨y₀, ball_subset_interior_closedBall (mem_ball_self hr₀)⟩
  have hS₁u : UniqueDiffOn ℝ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ K) :=
    UniqueDiffOn.prod (UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ) hKu
  have hbd := hJ.bounded φ hφ y₀ r₀ hr₀ hball
  obtain ⟨cE, hcE0, hcE⟩ := exists_norm_le_fderiv_embedding hφ hT.contMDiff hT.injective_mfderiv
    hKc hball
  have hOK : ball y₀ r₀ ⊆ K := ball_subset_closedBall
  obtain ⟨ε, hε, hεU⟩ := exists_dist_embedding_lt hT.isClosedEmbedding.isInducing hx hr₀
  refine ⟨ε, hε, 1, one_pos, fun δ hδ k => ?_⟩
  set good : ι × ℝ × (ℝ × ℝ) → Prop := fun p => 0 < p.2.1 ∧ p.2.1 ≤ 1 ∧
    (∀ ζ ∈ ball (0 : ℝ × ℝ) δ, scaleMap 1 p.2.1 p.2.2 ζ ∈ D p.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
      dist (e (v p.1 (scaleMap 1 p.2.1 p.2.2 ζ))) (e x) < ε) ∧
    ∀ ζ ∈ ball (0 : ℝ × ℝ) δ, ‖fderivWithin ℝ (e ∘ v p.1) (Icc (0 : ℝ) 1 ×ˢ univ)
      (scaleMap 1 p.2.1 p.2.2 ζ)‖ ≤ 2 / p.2.1
  set u : {p // good p} → ℝ × ℝ → E := fun p => (φ ∘ v p.1.1) ∘ scaleMap 1 p.1.2.1 p.1.2.2
  set A : {p // good p} → (ℝ × ℝ) × E → E →L[ℝ] E := fun p q =>
    chartCoeff φ (J p.1.1) ((p.1.2.2, (0 : E)) +
      ((scaleLin 1 p.1.2.1).prodMap (ContinuousLinearMap.id ℝ E)) q)
  have harg : ∀ (p : {p // good p}) (q : (ℝ × ℝ) × E),
      (p.1.2.2, (0 : E)) + ((scaleLin 1 p.1.2.1).prodMap (ContinuousLinearMap.id ℝ E)) q =
        (scaleMap 1 p.1.2.1 p.1.2.2 q.1, q.2) := fun p q => by
    ext <;> simp [scaleMap_eq]
  have hval : ∀ (p : {p // good p}) ζ, ζ ∈ ball (0 : ℝ × ℝ) δ →
      v p.1.1 (scaleMap 1 p.1.2.1 p.1.2.2 ζ) ∈ φ.source ∧ u p ζ ∈ ball y₀ r₀ :=
    fun p ζ hζ => hεU _ (p.2.2.2.1 ζ hζ).2
  have hinS : ∀ (p : {p // good p}) ζ, ζ ∈ ball (0 : ℝ × ℝ) δ →
      scaleMap 1 p.1.2.1 p.1.2.2 ζ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p ζ hζ =>
    prod_mono Ioo_subset_Icc_self subset_rfl (p.2.2.2.1 ζ hζ).1.2
  have hS' : UniqueDiffOn ℝ (ball (0 : ℝ × ℝ) δ ×ˢ ball y₀ r₀) :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn
  have hA : HasUniformDerivBounds ⊤ A (ball (0 : ℝ × ℝ) δ ×ˢ ball y₀ r₀) := by
    refine (hbd.comp_index fun p : {p // good p} => p.1.1).comp_affine hS₁u hS'
      (fun p => (scaleLin 1 p.1.2.1).prodMap (ContinuousLinearMap.id ℝ E))
      (fun p => (p.1.2.2, (0 : E))) (R := 1) (fun p => ?_) fun p q hq => ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      simp only [ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.coe_id', one_mul,
        Prod.norm_def q, Prod.norm_def (_, _)]
      refine max_le_max ?_ le_rfl
      exact ((scaleLin 1 p.1.2.1).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_scaleLin_le abs_one p.2.1.le).trans p.2.2.1))
    · simp only [harg]
      exact ⟨hinS p _ hq.1, hOK hq.2⟩
  have hsq : ∀ p, ∀ q ∈ ball (0 : ℝ × ℝ) δ ×ˢ ball y₀ r₀, ∀ w, A p q (A p q w) = -w := by
    intro p q hq w
    simp only [A, harg]
    exact chartCoeff_sq hφ (hball (hOK hq.2))
      (fun w' => hJ.sq_apply p.1.1 _ (hinS p _ hq.1) _ w') w
  have hub : HasUniformDerivBounds ⊤ u (closedBall 0 (δ / 2)) := by
    refine hasUniformDerivBounds_interior (B := fun _ _ => (0 : E)) (L := cE * 2) isOpen_ball
      (convex_ball y₀ r₀) isBounded_ball (half_pos hδ.1) (half_lt_self hδ.1) hA
      (HasUniformDerivBounds.of_const (C := 0) fun _ => by simp) hsq (fun p => ?_)
      (fun p ζ hζ => (hval p ζ hζ).2) (fun p ζ hζ => ?_) fun p ζ hζ => ?_
    · exact (hv p.1.1).scaled_contDiffOn hφ
        (fun ζ hζ => ⟨(p.2.2.2.1 ζ hζ).1.1, hinS p ζ hζ⟩) fun ζ hζ => (hval p ζ hζ).1
    · exact (hv p.1.1).scaled_gradient_le hφ hT.contMDiff hcE0 abs_one p.2.1
        (p.2.2.2.1 ζ hζ).1 (hval p ζ hζ).1 (hcE _ (hOK (hval p ζ hζ).2)) (p.2.2.2.2 ζ hζ)
    · show fderiv ℝ (u p) ζ (1, 0) + A p (ζ, u p ζ) (fderiv ℝ (u p) ζ (0, 1)) = 0
      have h := (hv p.1.1).scaled_equation hφ (p.2.2.2.1 ζ hζ).1 (hval p ζ hζ).1
      rw [one_smul] at h
      simp only [A, harg]
      exact h
  have hsmall : closedBall (0 : ℝ × ℝ) (δ / 2) ⊆ ball 0 δ :=
    closedBall_subset_ball (half_lt_self hδ.1)
  have hcu : UniqueDiffOn ℝ (closedBall (0 : ℝ × ℝ) (δ / 2)) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self (half_pos hδ.1))⟩
  have hfb : HasUniformDerivBounds ⊤
      (fun p : {p // good p} => (e ∘ v p.1.1) ∘ scaleMap 1 p.1.2.1 p.1.2.2)
      (closedBall 0 (δ / 2)) := by
    refine ((HasUniformDerivBounds.of_contDiffOn_isCompact (ι := {p // good p})
      (contDiffOn_comp_symm hφ hT.contMDiff) φ.open_target.uniqueDiffOn hKc hball subset_rfl
      hKu).comp hub hKu hcu fun p ξ hξ => hOK (hval p ξ (hsmall hξ)).2).congr fun p ξ hξ => ?_
    simp only [Function.comp_apply, u]
    exact (congrArg e (φ.left_inv (hval p ξ (hsmall hξ)).1)).symm
  obtain ⟨C, -, hC⟩ := hfb.exists_forall_le k le_top
  refine ⟨k.factorial * C, fun i l c hl hl1 hin hgr => ?_⟩
  have hp : good (i, l, c) := ⟨hl, hl1, hin, hgr⟩
  have h := norm_iteratedFDerivWithin_strip_le (f := e ∘ v i) (U := ball (0 : ℝ × ℝ) (δ / 2))
    (k := k) abs_one hl hcu isOpen_ball (fun ξ hξ _ => ball_subset_closedBall hξ) (hfb.1 ⟨_, hp⟩)
    (mem_ball_self (half_pos hδ.1)) (hinS ⟨_, hp⟩ 0 (mem_ball_self hδ.1))
    fun j hj => hC j hj ⟨_, hp⟩ 0 (mem_closedBall_self (half_pos hδ.1).le)
  rwa [scaleMap_zero] at h

end FloerAnalysis
