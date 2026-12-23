/-
The derivative along the edge of a solution with bounded gradient has bounded gradient.
-/
import Canon.Lemmas.FloerAnalysis.REG.Lipschitz

/-!
# Tangential derivatives

For an edge family with bounded gradient, the difference quotients in the direction of the edge
satisfy the same Laplacian inequality after a small rescaling, uniformly in the step.  So the
derivative in that direction has bounded gradient up to the edge.
-/

open Set Filter
open scoped Topology

namespace FloerAnalysis

section StepQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference quotient of `f` in the second coordinate, with step `h`. -/
noncomputable def stepQuotient (h : ℝ) (f : ℝ × ℝ → E) : ℝ × ℝ → E :=
  fun q => h⁻¹ • (f (q + (0, h)) - f q)

/-- The derivative of a difference quotient is the difference quotient of the derivative. -/
theorem fderiv_stepQuotient {f : ℝ × ℝ → E} {h : ℝ} {q : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ f (q + (0, h))) (h₂ : DifferentiableAt ℝ f q) :
    fderiv ℝ (stepQuotient h f) q = h⁻¹ • (fderiv ℝ f (q + (0, h)) - fderiv ℝ f q) := by
  have h₁' : DifferentiableAt ℝ (fun x => f (x + (0, h))) q :=
    h₁.comp q (differentiableAt_id.add_const (0, h))
  change fderiv ℝ (fun x => h⁻¹ • (f (x + (0, h)) - f x)) q = _
  rw [fderiv_fun_const_smul (f := fun x => f (x + (0, h)) - f x) (h₁'.sub h₂) h⁻¹,
    fderiv_fun_sub h₁' h₂, fderiv_comp_add_right]

/-- The Laplacian of a difference quotient is the difference quotient of the Laplacian. -/
theorem planeLaplacian_stepQuotient {f : ℝ × ℝ → E} {h : ℝ} {q : ℝ × ℝ}
    (h₁ : ContDiffAt ℝ 2 f (q + (0, h))) (h₂ : ContDiffAt ℝ 2 f q) :
    planeLaplacian (stepQuotient h f) q =
      h⁻¹ • (planeLaplacian f (q + (0, h)) - planeLaplacian f q) := by
  have h₁' : ContDiffAt ℝ 2 (fun x => f (x + (0, h))) q :=
    h₁.comp q (contDiffAt_id.add contDiffAt_const)
  have htr : planeLaplacian (fun x => f (x + (0, h))) q = planeLaplacian f (q + (0, h)) := by
    have hd (e : ℝ × ℝ) (g : ℝ × ℝ → E) :
        dirDeriv e (fun x => g (x + (0, h))) = fun x => dirDeriv e g (x + (0, h)) :=
      funext fun x => by simp only [dirDeriv, fderiv_comp_add_right]
    simp only [planeLaplacian, hd]
  have hsub : ContDiffAt ℝ 2 (fun x => f (x + (0, h)) + -f x) q := h₁'.add h₂.neg
  change planeLaplacian (fun x => h⁻¹ • (f (x + (0, h)) - f x)) q = _
  simp only [sub_eq_add_neg]
  rw [show (fun x => h⁻¹ • (f (x + (0, h)) + -f x)) =
      fun x => (h⁻¹ • ContinuousLinearMap.id ℝ E) (f (x + (0, h)) + -f x) from rfl,
    planeLaplacian_clm _ hsub, planeLaplacian_add h₁' h₂.neg, planeLaplacian_neg, htr]
  rfl

end StepQuotient

/-- The arithmetic of the bound of the difference quotient of the Laplacian. -/
theorem quotient_arith {C N δ G d : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hG : 0 ≤ G)
    (hd : d = C * (δ * N) * N + C * (δ * G)) :
    d + (d * N + C * N * (δ * G)) + (C * (δ * N) * (C * N) + C * d) +
        (C * (δ * N) * (C * N * N) + C * (d * N + C * N * (δ * G))) ≤
      δ * ((3 * C + 5 * (C * C)) * N ^ 3 * (1 + G)) := by
  set X := δ * (1 + G) with hX
  have hX₀ : 0 ≤ X := by positivity
  have hN₀ : 0 ≤ N := by linarith
  have hGX : δ * G ≤ X := by rw [hX]; nlinarith
  have hδX : δ ≤ X := by rw [hX]; nlinarith
  have h12 : N ≤ N ^ 2 := by nlinarith
  have h23 : N ^ 2 ≤ N ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg N)]
  have hdX : d ≤ C * N ^ 2 * X := by
    calc d = C * N ^ 2 * δ + C * 1 * (δ * G) := by rw [hd]; ring
      _ ≤ C * N ^ 2 * δ + C * N ^ 2 * (δ * G) := by gcongr; linarith
      _ = _ := by rw [hX]; ring
  have t₁ : d ≤ C * N ^ 3 * X := hdX.trans (by gcongr)
  have t₂ : d * N + C * N * (δ * G) ≤ 2 * (C * N ^ 3 * X) := by
    have h₁ : d * N ≤ C * N ^ 3 * X := by
      calc d * N ≤ C * N ^ 2 * X * N := mul_le_mul_of_nonneg_right hdX hN₀
        _ = _ := by ring
    have h₂ : C * N * (δ * G) ≤ C * N ^ 3 * X := by gcongr; linarith
    linarith
  have t₃ : C * (δ * N) * (C * N) + C * d ≤ 2 * (C * C * N ^ 3 * X) := by
    have h₁ : C * (δ * N) * (C * N) ≤ C * C * N ^ 3 * X := by
      calc C * (δ * N) * (C * N) = C * C * N ^ 2 * δ := by ring
        _ ≤ _ := by gcongr
    have h₂ : C * d ≤ C * C * N ^ 3 * X := by
      calc C * d ≤ C * (C * N ^ 3 * X) := mul_le_mul_of_nonneg_left t₁ hC
        _ = _ := by ring
    linarith
  have t₄ : C * (δ * N) * (C * N * N) + C * (d * N + C * N * (δ * G)) ≤
      3 * (C * C * N ^ 3 * X) := by
    have h₁ : C * (δ * N) * (C * N * N) ≤ C * C * N ^ 3 * X := by
      calc C * (δ * N) * (C * N * N) = C * C * N ^ 3 * δ := by ring
        _ ≤ _ := by gcongr
    have h₂ : C * (d * N + C * N * (δ * G)) ≤ 2 * (C * C * N ^ 3 * X) := by
      calc C * (d * N + C * N * (δ * G)) ≤ C * (2 * (C * N ^ 3 * X)) :=
            mul_le_mul_of_nonneg_left t₂ hC
        _ = _ := by ring
    linarith
  calc _ ≤ C * N ^ 3 * X + 2 * (C * N ^ 3 * X) + 2 * (C * C * N ^ 3 * X) +
        3 * (C * C * N ^ 3 * X) := add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄
    _ = _ := by rw [hX]; ring

namespace IsEdgeFamily

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : E →L[ℝ] W} {O : Set E} {a b : ℝ}
  {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E}

/-- The distances between the values along the graph of a member at two points in the direction
of the edge, and the bounds of its velocity. -/
theorem graph_step_bounds (h : IsEdgeFamily P O a b A B u) {N : ℝ} (hN : 1 ≤ N)
    (hL : ∀ i, ∀ z ∈ openRect a b, ‖fderiv ℝ (u i) z‖ ≤ N) (i : ι) {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hz : z ∈ openRect a b) (hz' : z + (0, δ) ∈ openRect a b) :
    ‖u i (z + (0, δ)) - u i z‖ ≤ δ * N ∧
      ‖(z + (0, δ), u i (z + (0, δ))) - (z, u i z)‖ ≤ δ * N ∧
      ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 →
        ‖(e, dirDeriv e (u i) z)‖ ≤ N ∧ ‖(e, dirDeriv e (u i) (z + (0, δ)))‖ ≤ N ∧
        ‖dirDeriv e (u i) (z + (0, δ)) - dirDeriv e (u i) z‖ ≤
          δ * ‖fderiv ℝ (stepQuotient δ (u i)) z‖ ∧
        ‖(e, dirDeriv e (u i) (z + (0, δ))) - (e, dirDeriv e (u i) z)‖ ≤
          δ * ‖fderiv ℝ (stepQuotient δ (u i)) z‖ := by
  have hud (w : ℝ × ℝ) (hw : w ∈ openRect a b) : DifferentiableAt ℝ (u i) w :=
    (h.contDiffAt_two i hw).differentiableAt (by norm_num)
  have hdist : ‖z + (0, δ) - z‖ = δ := by
    simp [Prod.norm_def, Real.norm_of_nonneg hδ.le, hδ.le]
  have hdu : ‖u i (z + (0, δ)) - u i z‖ ≤ δ * N := by
    refine ((convex_openRect).norm_image_sub_le_of_norm_fderiv_le hud (hL i) hz hz').trans ?_
    rw [hdist, mul_comm]
  refine ⟨hdu, ?_, fun e he => ?_⟩
  · rw [Prod.mk_sub_mk, Prod.norm_def]
    exact max_le (hdist.trans_le (le_mul_of_one_le_right hδ.le hN)) hdu
  have hv (w : ℝ × ℝ) (hw : w ∈ openRect a b) : ‖(e, dirDeriv e (u i) w)‖ ≤ N := by
    rw [Prod.norm_def]
    exact max_le (he.trans hN) ((norm_dirDeriv_le he _ _).trans (hL i w hw))
  have hdiff : ‖dirDeriv e (u i) (z + (0, δ)) - dirDeriv e (u i) z‖ ≤
      δ * ‖fderiv ℝ (stepQuotient δ (u i)) z‖ := by
    have := norm_dirDeriv_le he (stepQuotient δ (u i)) z
    rw [dirDeriv, fderiv_stepQuotient (hud _ hz') (hud _ hz), smul_apply,
      norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ,
      ← fderiv_stepQuotient (hud _ hz') (hud _ hz)] at this
    exact this
  refine ⟨hv z hz, hv _ hz', hdiff, ?_⟩
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]
  exact max_le (by simp; positivity) hdiff

/-- In an edge family with gradient bounded by `N`, the difference quotients along the edge have
Laplacian bounded linearly by their gradient, uniformly in the step and the index. -/
theorem exists_norm_planeLaplacian_stepQuotient_le (h : IsEdgeFamily P O a b A B u) {N : ℝ}
    (hN : 1 ≤ N) (hL : ∀ i, ∀ z ∈ openRect a b, ‖fderiv ℝ (u i) z‖ ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i (δ : ℝ) z, 0 < δ → z ∈ openRect a b → z + (0, δ) ∈ openRect a b →
      ‖planeLaplacian (stepQuotient δ (u i)) z‖ ≤
        K * (1 + ‖fderiv ℝ (stepQuotient δ (u i)) z‖) := by
  obtain ⟨C, hC₀, hC⟩ := h.exists_coeff_bounds
  refine ⟨(3 * C + 5 * (C * C)) * N ^ 3, by positivity, fun i δ z hδ hz hz' => ?_⟩
  obtain ⟨-, hgraph, hstep⟩ := h.graph_step_bounds hN hL i hδ hz hz'
  obtain ⟨⟨-, hA, hDA, hlipA⟩, -, -, hDB, hlipB⟩ := hC i _ (h.graph_mem i hz)
  obtain ⟨⟨-, -, hDA', -⟩, -, -, hDB', -⟩ := hC i _ (h.graph_mem i hz')
  obtain ⟨hlA, hlDA⟩ := hlipA _ (h.graph_mem i hz')
  obtain ⟨-, hlDB⟩ := hlipB _ (h.graph_mem i hz')
  set z' := z + (0, δ) with hz'def
  set G := ‖fderiv ℝ (stepQuotient δ (u i)) z‖
  have hCδ {r : ℝ} (hr : r ≤ C * ‖(z', u i z') - (z, u i z)‖) : r ≤ C * (δ * N) :=
    hr.trans (mul_le_mul_of_nonneg_left hgraph hC₀)
  obtain ⟨hv₁, hv₁', -, hdv₁⟩ := hstep (1, 0) norm_basis_fst_le
  obtain ⟨hv₂, hv₂', hdu₂, hdv₂⟩ := hstep (0, 1) norm_basis_snd_le
  have hut : ‖dirDeriv (0, 1) (u i) z'‖ ≤ N :=
    (norm_snd_le ((0, 1), dirDeriv (0, 1) (u i) z')).trans hv₂'
  have d₁ {e : ℝ × ℝ} {v v' : E} (hv' : ‖(e, v')‖ ≤ N) (hd : ‖(e, v') - (e, v)‖ ≤ δ * G) :
      ‖fderiv ℝ (B i) (z', u i z') (e, v') - fderiv ℝ (B i) (z, u i z) (e, v)‖ ≤
        C * (δ * N) * N + C * (δ * G) :=
    norm_clm_apply_sub_le hDB hv' (hCδ hlDB) hd
  have d₂ {e : ℝ × ℝ} {v v' : E} (hv : ‖(e, v)‖ ≤ N) (hv' : ‖(e, v')‖ ≤ N)
      (hd : ‖(e, v') - (e, v)‖ ≤ δ * G) :
      ‖fderiv ℝ (A i) (z', u i z') (e, v') (dirDeriv (0, 1) (u i) z')
        - fderiv ℝ (A i) (z, u i z) (e, v) (dirDeriv (0, 1) (u i) z)‖ ≤
        (C * (δ * N) * N + C * (δ * G)) * N + C * N * (δ * G) :=
    norm_clm_apply_sub_le (ContinuousLinearMap.le_of_opNorm_le_of_le _ hDA hv) hut
      (norm_clm_apply_sub_le hDA hv' (hCδ hlDA) hd) hdu₂
  have d₃ := norm_clm_apply_sub_le hA
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ hDB' hv₂') (hCδ hlA) (d₁ hv₂' hdv₂)
  have d₄ := norm_clm_apply_sub_le hA
    (ContinuousLinearMap.le_of_opNorm_le_of_le _
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ hDA' hv₂') hut) (hCδ hlA) (d₂ hv₂ hv₂' hdv₂)
  rw [planeLaplacian_stepQuotient (h.contDiffAt_two i hz') (h.contDiffAt_two i hz), norm_smul,
    norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, ← hz'def,
    h.planeLaplacian_eq i hz', h.planeLaplacian_eq i hz]
  have hsplit (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : E) :
      x₁ - x₂ - x₃ + x₄ - (y₁ - y₂ - y₃ + y₄) =
        (x₁ - y₁) - (x₂ - y₂) - (x₃ - y₃) + (x₄ - y₄) := by abel
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (d₁ hv₁' hdv₁) (d₂ hv₁ hv₁' hdv₁))) d₃)) d₄)).trans
      (quotient_arith hC₀ hN hδ.le (norm_nonneg _) rfl)

/-- In an edge family with gradient bounded by `N`, the gradient of a difference quotient along
the edge is bounded linearly by that of its image under `P`. -/
theorem exists_norm_fderiv_stepQuotient_le (h : IsEdgeFamily P O a b A B u) {N : ℝ}
    (hN : 1 ≤ N) (hL : ∀ i, ∀ z ∈ openRect a b, ‖fderiv ℝ (u i) z‖ ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i (δ : ℝ) z, 0 < δ → z ∈ openRect a b → z + (0, δ) ∈ openRect a b →
      ‖stepQuotient δ (u i) z‖ ≤ N ∧
      ‖fderiv ℝ (stepQuotient δ (u i)) z‖ ≤
        K * (1 + ‖fderiv ℝ (fun q => P (stepQuotient δ (u i) q)) z‖) := by
  obtain ⟨C, hC₀, hC⟩ := h.exists_coeff_bounds
  obtain ⟨c₀, hc₀⟩ := h.injective_bound
  set k := (1 + C) * max c₀ 0 with hk
  set β := C * N + C * N * N with hβ
  have hk₀ : 0 ≤ k := by positivity
  have hN₀ : 0 ≤ N := by linarith
  have hkb : 0 ≤ k * (‖P‖ * β) + β := by positivity
  refine ⟨2 * k + (k * (‖P‖ * β) + β), by positivity, fun i δ z hδ hz hz' => ?_⟩
  obtain ⟨hdu, hgraph, hstep⟩ := h.graph_step_bounds hN hL i hδ hz hz'
  obtain ⟨⟨-, -, -, hlipA⟩, -, -, -, hlipB⟩ := hC i _ (h.graph_mem i hz)
  obtain ⟨⟨-, hA', -, -⟩, -⟩ := hC i _ (h.graph_mem i hz')
  obtain ⟨hlA, -⟩ := hlipA _ (h.graph_mem i hz')
  obtain ⟨hlB, -⟩ := hlipB _ (h.graph_mem i hz')
  have hud (w : ℝ × ℝ) (hw : w ∈ openRect a b) : DifferentiableAt ℝ (u i) w :=
    (h.contDiffAt_two i hw).differentiableAt (by norm_num)
  set z' := z + (0, δ) with hz'def
  set p := stepQuotient δ (u i) with hp
  refine ⟨?_, ?_⟩
  · rw [hp, stepQuotient, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
    exact hdu
  have hdp (e : ℝ × ℝ) :
      dirDeriv e p z = δ⁻¹ • (dirDeriv e (u i) z' - dirDeriv e (u i) z) := by
    simp [dirDeriv, hp, fderiv_stepQuotient (hud _ hz') (hud _ hz), hz'def]
  have heq : dirDeriv (1, 0) p z + A i (z', u i z') (dirDeriv (0, 1) p z) =
      δ⁻¹ • (B i (z', u i z') - B i (z, u i z)
        - (A i (z', u i z') - A i (z, u i z)) (dirDeriv (0, 1) (u i) z)) := by
    rw [hdp, hdp, map_smul, ← smul_add, map_sub, ← h.equation i z' hz', ← h.equation i z hz,
      sub_apply]
    congr 1
    abel
  have hrhs : ‖δ⁻¹ • (B i (z', u i z') - B i (z, u i z)
      - (A i (z', u i z') - A i (z, u i z)) (dirDeriv (0, 1) (u i) z))‖ ≤ β := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
    refine ((norm_sub_le _ _).trans (add_le_add (hlB.trans (mul_le_mul_of_nonneg_left hgraph hC₀))
      (ContinuousLinearMap.le_of_opNorm_le_of_le _
        (hlA.trans (mul_le_mul_of_nonneg_left hgraph hC₀))
        ((norm_snd_le ((0, 1), dirDeriv (0, 1) (u i) z)).trans
          (hstep (0, 1) norm_basis_snd_le).1)))).trans_eq ?_
    rw [hβ]
    ring
  have hinj (x : E) : ‖x‖ ≤ max c₀ 0 * (‖P x‖ + ‖P (A i (z', u i z') x)‖) :=
    (hc₀ i _ ⟨openRect_subset_closedRect hz',
      h.mapsTo i (openRect_subset_closedRect hz')⟩ x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hp₁ : DifferentiableAt ℝ p z := by
    change DifferentiableAt ℝ (fun x => δ⁻¹ • (u i (x + (0, δ)) - u i x)) z
    exact (((hud _ hz').comp z (differentiableAt_id.add_const (0, δ))).sub (hud _ hz)).const_smul
      δ⁻¹
  set g := ‖fderiv ℝ (fun q => P (p q)) z‖
  have hP {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) : ‖P (dirDeriv e p z)‖ ≤ g := by
    rw [← dirDeriv_clm P hp₁]
    exact norm_dirDeriv_le he _ _
  have hg : 0 ≤ g := norm_nonneg _
  have hsum := (norm_fderiv_le_dirDeriv p z).trans
    (norm_add_norm_le_of_equation (le_max_right _ _) hinj hA' hrhs heq)
  rw [← hk] at hsum
  have hkk : k * (‖P (dirDeriv (0, 1) p z)‖ + ‖P (dirDeriv (1, 0) p z)‖ + ‖P‖ * β) ≤
      k * (g + g + ‖P‖ * β) := by gcongr <;> apply hP <;> simp [Prod.norm_def]
  nlinarith [mul_nonneg hk₀ hg, mul_nonneg hkb hg]

/-- In an edge family with bounded gradient and finite-dimensional target of `P`, the gradient of
the derivative along the edge is bounded up to the edge on every smaller rectangle, uniformly in
the index. -/
theorem exists_partialT_gradient_bound [FiniteDimensional ℝ W] (h : IsEdgeFamily P O a b A B u)
    {L a' b' : ℝ} (hL : ∀ i, ∀ z ∈ openRect a b, ‖fderiv ℝ (u i) z‖ ≤ L)
    (ha' : a' < a) (hb₀ : 0 < b') (hb' : b' < b) :
    ∃ L' : ℝ, ∀ i, ∀ z ∈ openRect a' b', ‖fderiv ℝ (dirDeriv (0, 1) (u i)) z‖ ≤ L' := by
  have hN : 1 ≤ 1 + max L 0 := le_add_of_nonneg_right (le_max_right _ _)
  have hLN (i : ι) (z : ℝ × ℝ) (hz : z ∈ openRect a b) : ‖fderiv ℝ (u i) z‖ ≤ 1 + max L 0 :=
    (hL i z hz).trans (by linarith [le_max_left L 0])
  obtain ⟨Kl, hKl₀, hKl⟩ := h.exists_norm_planeLaplacian_stepQuotient_le hN hLN
  obtain ⟨Kg, hKg₀, hKg⟩ := h.exists_norm_fderiv_stepQuotient_le hN hLN
  set K := max (1 + max L 0) (max Kl Kg) with hKdef
  have hK₀ : 0 ≤ K := le_max_of_le_right (le_max_of_le_left hKl₀)
  have hK (i : ι) (δ : ℝ) (z : ℝ × ℝ) (hδ : 0 < δ) (hz : z ∈ openRect a b)
      (hz' : z + (0, δ) ∈ openRect a b) :
      ‖stepQuotient δ (u i) z‖ ≤ K ∧
      ‖planeLaplacian (stepQuotient δ (u i)) z‖ ≤
        K * (1 + ‖fderiv ℝ (stepQuotient δ (u i)) z‖) ∧
      ‖fderiv ℝ (stepQuotient δ (u i)) z‖ ≤
        K * (1 + ‖fderiv ℝ (fun q => P (stepQuotient δ (u i) q)) z‖) :=
    ⟨(hKg i δ z hδ hz hz').1.trans (le_max_left _ _),
      (hKl i δ z hδ hz hz').trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) (by positivity)),
      (hKg i δ z hδ hz hz').2.trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_right _ _)) (by positivity))⟩
  set C := ‖P‖ * K * (1 + 2 * K) with hC
  obtain ⟨η₁, hη₁, K₁, hK₁, hsq⟩ := exists_gradient_bound_square W C
  obtain ⟨η₂, hη₂, K₂, hK₂, hint⟩ :=
    exists_norm_fderiv_le_of_planeLaplacian_le_quadratic (F := W) (R := 1)
      (show 0 ≤ C by rw [hC]; positivity)
  set η := min η₁ η₂ with hη
  have hη₀ : 0 < η := lt_min hη₁ hη₂
  set lam := min 1 (η / (‖P‖ * K + 1)) with hlam
  have hPK : 0 < ‖P‖ * K + 1 := by positivity
  have hlam₀ : 0 < lam := lt_min one_pos (div_pos hη₀ hPK)
  have hlam₁ : lam ≤ 1 := min_le_left _ _
  have hlamη : lam * (‖P‖ * K) ≤ η := by
    have := (le_div_iff₀ hPK).1 (min_le_right 1 (η / (‖P‖ * K + 1)))
    nlinarith
  set ρ := (b - b') / 4 with hρ
  have hρ₀ : 0 < ρ := by linarith
  set r := min 1 (min a ρ) with hr
  have hr₀ : 0 < r := lt_min one_pos (lt_min h.pos_left hρ₀)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hra : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  set r' := min (r / 4) ((a - a') / 2) with hr'
  have hr'₀ : 0 < r' := lt_min (by positivity) (by linarith)
  have hr'r : r' ≤ r / 4 := min_le_left _ _
  have hr'a : r' ≤ (a - a') / 2 := min_le_right _ _
  refine ⟨K * (1 + max (K₁ / r) (K₂ * (η / r' + r')) / lam), fun i z hz => ?_⟩
  have hzab : z ∈ openRect a b := openRect_mono ha'.le hb'.le hz
  obtain ⟨⟨hzs₀, hzs₁⟩, hzt₀, hzt₁⟩ := hz
  have key (δ : ℝ) (hδ₀ : 0 < δ) (hδ : δ ≤ ρ) :
      ‖fderiv ℝ (stepQuotient δ (u i)) z‖ ≤
        K * (1 + max (K₁ / r) (K₂ * (η / r' + r')) / lam) := by
    set Q : E →L[ℝ] W := lam • P with hQ
    set y := fun q => Q (stepQuotient δ (u i) q) with hy
    have hin (q : ℝ × ℝ) (hq : q ∈ openRect a (b - ρ)) :
        q ∈ openRect a b ∧ q + (0, δ) ∈ openRect a b := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      exact ⟨⟨⟨h1, h2⟩, by linarith, by linarith⟩, ⟨by simpa using h1, by simpa using h2⟩,
        by simp only [Prod.snd_add]; linarith, by simp only [Prod.snd_add]; linarith⟩
    have hcl : MapsTo (fun q : ℝ × ℝ => q + (0, δ)) (closedRect a (b - ρ)) (closedRect a b) := by
      rintro q ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by simpa using h1, by simpa using h2⟩,
        by simp only [Prod.snd_add]; linarith, by simp only [Prod.snd_add]; linarith⟩
    have hcont : ContinuousOn y (closedRect a (b - ρ)) :=
      Q.continuous.comp_continuousOn ((((h.continuousOn i).comp (by fun_prop) hcl).sub
        ((h.continuousOn i).mono (closedRect_mono le_rfl (by linarith)))).const_smul δ⁻¹)
    have hsmooth (q : ℝ × ℝ) (hq : q ∈ openRect a (b - ρ)) :
        ContDiffAt ℝ 2 (stepQuotient δ (u i)) q :=
      (((h.contDiffAt_two i (hin q hq).2).comp q (contDiffAt_id.add contDiffAt_const)).sub
        (h.contDiffAt_two i (hin q hq).1)).const_smul δ⁻¹
    have hQn : ‖Q‖ = lam * ‖P‖ := by rw [hQ, norm_smul, Real.norm_of_nonneg hlam₀.le]
    have hy₂ (q : ℝ × ℝ) (hq : q ∈ openRect a (b - ρ)) : ContDiffAt ℝ 2 y q :=
      Q.contDiff.contDiffAt.comp q (hsmooth q hq)
    have hgrad (q : ℝ × ℝ) (hq : q ∈ openRect a (b - ρ)) :
        ‖fderiv ℝ (fun x => P (stepQuotient δ (u i) x)) q‖ = ‖fderiv ℝ y q‖ / lam := by
      have hd : DifferentiableAt ℝ (fun x => P (stepQuotient δ (u i) x)) q :=
        (P.contDiff.contDiffAt.comp q (hsmooth q hq)).differentiableAt (n := 2) (by norm_num)
      have : fderiv ℝ y q = lam • fderiv ℝ (fun x => P (stepQuotient δ (u i) x)) q :=
        fderiv_fun_const_smul hd lam
      rw [this, norm_smul, Real.norm_of_nonneg hlam₀.le, mul_div_cancel_left₀ _ hlam₀.ne']
    have hlap (q : ℝ × ℝ) (hq : q ∈ openRect a (b - ρ)) :
        ‖planeLaplacian y q‖ ≤ C * (1 + ‖fderiv ℝ y q‖ ^ 2) := by
      obtain ⟨-, hl, hg⟩ := hK i δ q hδ₀ (hin q hq).1 (hin q hq).2
      rw [hgrad q hq] at hg
      set g := ‖fderiv ℝ y q‖
      have hg₀ : 0 ≤ g := norm_nonneg _
      rw [hy, planeLaplacian_clm Q (hsmooth q hq)]
      calc ‖Q (planeLaplacian (stepQuotient δ (u i)) q)‖
          ≤ lam * ‖P‖ * (K * (1 + K * (1 + g / lam))) := by
            rw [← hQn]
            refine (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hl.trans ?_) (norm_nonneg _))
            gcongr
        _ = ‖P‖ * K * (lam + lam * K + K * g) := by field_simp; ring
        _ ≤ ‖P‖ * K * (1 + 2 * K) * (1 + g ^ 2) := by
            rw [mul_assoc (‖P‖ * K)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [mul_nonneg hK₀ (sq_nonneg (g - 1)), mul_le_mul_of_nonneg_right hlam₁ hK₀]
    have hsmall : ∀ q ∈ closedRect a (b - ρ), ‖y q‖ ≤ η := by
      intro q hq
      rw [← closure_openRect h.pos_left (show 0 < b - ρ by linarith)] at hcont hq
      refine le_on_closure (fun x hx => ?_) hcont.norm continuousOn_const hq
      refine ((Q.le_opNorm _).trans ?_).trans hlamη
      rw [hQn, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK i δ x hδ₀ (hin x hx).1 (hin x hx).2).1 (by positivity)
    have hbound : ‖fderiv ℝ y z‖ ≤ max (K₁ / r) (K₂ * (η / r' + r')) := by
      by_cases hnear : z.1 < r / 2
      · refine le_max_of_le_left ((hsq y z.2 r hr₀ hr₁ ?_ ?_ ?_ ?_ ?_ z ?_).1)
        · exact hcont.mono (prod_mono (Icc_subset_Icc le_rfl hra)
            (Icc_subset_Icc (by linarith) (by linarith)))
        · exact fun x hx => (hy₂ x (prod_mono (Ioo_subset_Ioo le_rfl hra)
            (Ioo_subset_Ioo (by linarith) (by linarith)) hx)).contDiffWithinAt
        · intro t ht
          have e₁ := h.boundary i t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have e₂ := h.boundary i (t + δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          simp [hy, hQ, stepQuotient, e₁, e₂]
        · exact fun x hx => hlap x (prod_mono (Ioo_subset_Ioo le_rfl hra)
            (Ioo_subset_Ioo (by linarith) (by linarith)) hx)
        · exact fun x hx => (hsmall x (prod_mono (Icc_subset_Icc le_rfl hra)
            (Icc_subset_Icc (by linarith) (by linarith)) hx)).trans (min_le_left _ _)
        · exact ⟨⟨hzs₀, hnear⟩, by linarith, by linarith⟩
      · have hball : Metric.closedBall z r' ⊆ openRect a (b - ρ) := by
          intro x hx
          rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hx
          simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le] at hx
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
          rw [not_lt] at hnear
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        exact le_max_of_le_right (hint (y := y) (Y := η) hr'₀ (by linarith) isOpen_openRect hball
          (fun x hx => (hy₂ x hx).contDiffWithinAt) (fun x hx => hlap x (hball hx))
          (fun x hx => hsmall x (openRect_subset_closedRect (hball hx))) (min_le_right _ _))
    have hz' : z ∈ openRect a (b - ρ) :=
      ⟨⟨hzs₀, by linarith⟩, by linarith, by linarith⟩
    refine (hK i δ z hδ₀ (hin z hz').1 (hin z hz').2).2.2.trans ?_
    rw [hgrad z hz']
    gcongr
  have hu₂ := h.contDiffAt_two i hzab
  have hDu : DifferentiableAt ℝ (fderiv ℝ (u i)) z :=
    (hu₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun δ : ℝ => fderiv ℝ (u i) (z + (0, δ)))
      (fderiv ℝ (fderiv ℝ (u i)) z (0, 1)) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ => z + ((0 : ℝ), δ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)).const_add z
    refine HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (u i)) 0 ?_ h1
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
    exact hDu.hasFDerivAt
  have hlim := hline.tendsto_slope_zero_right
  have htarget : fderiv ℝ (dirDeriv (0, 1) (u i)) z = fderiv ℝ (fderiv ℝ (u i)) z (0, 1) := by
    refine ContinuousLinearMap.ext fun v => ?_
    unfold dirDeriv
    rw [fderiv_clm_apply hDu (differentiableAt_const _)]
    simpa using hu₂.isSymmSndFDerivAt (by simp) v (0, 1)
  rw [htarget]
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [Ioc_mem_nhdsGT hρ₀] with δ hδ
  have hz₂ : z + (0, δ) ∈ openRect a b :=
    ⟨⟨by simpa using hzab.1.1, by simpa using hzab.1.2⟩,
      by simp only [Prod.snd_add]; linarith [hδ.1], by simp only [Prod.snd_add]; linarith [hδ.2]⟩
  have := key δ hδ.1 hδ.2
  rw [fderiv_stepQuotient ((h.contDiffAt_two i hz₂).differentiableAt (by norm_num))
    ((h.contDiffAt_two i hzab).differentiableAt (by norm_num))] at this
  simpa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using this

end IsEdgeFamily

end FloerAnalysis
