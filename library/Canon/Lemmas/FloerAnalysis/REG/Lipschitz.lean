/-
Gradient bounds up to the edge for small solutions of a Cauchy-Riemann system.
-/
import Canon.Lemmas.FloerAnalysis.REG.EquationCalculus
import Canon.Lemmas.FloerAnalysis.REG.GradientSquare

/-!
# Lipschitz bounds up to the edge

For an edge family the Laplacian of a member is bounded quadratically by its gradient, and the
gradient linearly by that of its image under `P`.  So the maximum principle bounds the gradient up
to the edge, uniformly in the index, as soon as the image under `P` is small.
-/

open Set Filter
open scoped Topology

namespace FloerAnalysis.IsEdgeFamily

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : E →L[ℝ] W} {O : Set E} {a b : ℝ}
  {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E}

/-- The points of the graph of a member over the open rectangle lie in the open domain of the
coefficients. -/
theorem graph_mem (h : IsEdgeFamily P O a b A B u) (i : ι) {z : ℝ × ℝ} (hz : z ∈ openRect a b) :
    (z, u i z) ∈ openRect a b ×ˢ O :=
  ⟨hz, h.mapsTo i (openRect_subset_closedRect hz)⟩

/-- On the open domain the coefficients are bounded and Lipschitz with their first derivatives,
uniformly in the index. -/
theorem exists_coeff_bounds (h : IsEdgeFamily P O a b A B u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ openRect a b ×ˢ O,
      (DifferentiableAt ℝ (A i) x ∧ ‖A i x‖ ≤ C ∧ ‖fderiv ℝ (A i) x‖ ≤ C ∧
        ∀ y ∈ openRect a b ×ˢ O, ‖A i y - A i x‖ ≤ C * ‖y - x‖ ∧
          ‖fderiv ℝ (A i) y - fderiv ℝ (A i) x‖ ≤ C * ‖y - x‖) ∧
      DifferentiableAt ℝ (B i) x ∧ ‖B i x‖ ≤ C ∧ ‖fderiv ℝ (B i) x‖ ≤ C ∧
        ∀ y ∈ openRect a b ×ˢ O, ‖B i y - B i x‖ ≤ C * ‖y - x‖ ∧
          ‖fderiv ℝ (B i) y - fderiv ℝ (B i) x‖ ≤ C * ‖y - x‖ := by
  have hopen : IsOpen (openRect a b ×ˢ O) := isOpen_openRect.prod h.isOpen_range
  have hconv : Convex ℝ (openRect a b ×ˢ O) := convex_openRect.prod h.convex_range
  have hsub : openRect a b ×ˢ O ⊆ closedRect a b ×ˢ O :=
    prod_mono openRect_subset_closedRect Subset.rfl
  obtain ⟨C₁, hC₁, hA⟩ := h.coeff.exists_bounds_two h.uniqueDiffOn hopen hconv hsub
  obtain ⟨C₂, -, hB⟩ := h.inhom.exists_bounds_two h.uniqueDiffOn hopen hconv hsub
  have le₁ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have le₂ : C₂ ≤ max C₁ C₂ := le_max_right _ _
  refine ⟨max C₁ C₂, hC₁.trans le₁, fun i x hx => ?_⟩
  obtain ⟨hA₀, hA₁, hA₂, hA₃⟩ := hA i x hx
  obtain ⟨hB₀, hB₁, hB₂, hB₃⟩ := hB i x hx
  exact ⟨⟨hA₀, hA₁.trans le₁, hA₂.trans le₁, fun y hy =>
      ⟨(hA₃ y hy).1.trans (mul_le_mul_of_nonneg_right le₁ (norm_nonneg _)),
        (hA₃ y hy).2.trans (mul_le_mul_of_nonneg_right le₁ (norm_nonneg _))⟩⟩,
    hB₀, hB₁.trans le₂, hB₂.trans le₂, fun y hy =>
      ⟨(hB₃ y hy).1.trans (mul_le_mul_of_nonneg_right le₂ (norm_nonneg _)),
        (hB₃ y hy).2.trans (mul_le_mul_of_nonneg_right le₂ (norm_nonneg _))⟩⟩

/-- A member is `C²` at the points of the open rectangle. -/
theorem contDiffAt_two (h : IsEdgeFamily P O a b A B u) (i : ι) {z : ℝ × ℝ}
    (hz : z ∈ openRect a b) : ContDiffAt ℝ 2 (u i) z :=
  ((h.contDiffOn i).contDiffAt (isOpen_openRect.mem_nhds hz)).of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

/-- The Laplacian of a member in terms of the coefficients and the first derivatives. -/
theorem planeLaplacian_eq (h : IsEdgeFamily P O a b A B u) (i : ι) {z : ℝ × ℝ}
    (hz : z ∈ openRect a b) :
    planeLaplacian (u i) z =
      fderiv ℝ (B i) (z, u i z) ((1, 0), dirDeriv (1, 0) (u i) z)
        - fderiv ℝ (A i) (z, u i z) ((1, 0), dirDeriv (1, 0) (u i) z) (dirDeriv (0, 1) (u i) z)
        - A i (z, u i z) (fderiv ℝ (B i) (z, u i z) ((0, 1), dirDeriv (0, 1) (u i) z))
        + A i (z, u i z) (fderiv ℝ (A i) (z, u i z) ((0, 1), dirDeriv (0, 1) (u i) z)
            (dirDeriv (0, 1) (u i) z)) := by
  obtain ⟨C, -, hC⟩ := h.exists_coeff_bounds
  obtain ⟨⟨hA, -⟩, hB, -⟩ := hC i _ (h.graph_mem i hz)
  have hu := h.contDiffAt_two i hz
  have hu₁ : DifferentiableAt ℝ (u i) z := hu.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (fun q => (q, u i q)) z := differentiableAt_fun_id.prodMk hu₁
  have ha : DifferentiableAt ℝ (fun q => A i (q, u i q)) z :=
    DifferentiableAt.comp (f := fun q => (q, u i q)) z hA hg
  have hb : DifferentiableAt ℝ (fun q => B i (q, u i q)) z :=
    DifferentiableAt.comp (f := fun q => (q, u i q)) z hB hg
  rw [planeLaplacian_eq_of_equation hu ha hb
    ((isOpen_openRect.eventually_mem hz).mono fun q hq => h.equation i q hq)
    (fun v => h.sq_apply i _ ⟨openRect_subset_closedRect hz,
      h.mapsTo i (openRect_subset_closedRect hz)⟩ v)]
  simp only [dirDeriv_comp_graph hA hu₁, dirDeriv_comp_graph hB hu₁]

/-- The Laplacian of every member is bounded quadratically by its gradient. -/
theorem exists_norm_planeLaplacian_le (h : IsEdgeFamily P O a b A B u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ z ∈ openRect a b,
      ‖planeLaplacian (u i) z‖ ≤ M * (1 + ‖fderiv ℝ (u i) z‖ ^ 2) := by
  obtain ⟨C, hC₀, hC⟩ := h.exists_coeff_bounds
  refine ⟨2 * (C + C * C), by positivity, fun i z hz => ?_⟩
  obtain ⟨⟨-, hA, hDA, -⟩, -, -, hDB, -⟩ := hC i _ (h.graph_mem i hz)
  set g := ‖fderiv ℝ (u i) z‖
  have hv {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) : ‖(e, dirDeriv e (u i) z)‖ ≤ 1 + g := by
    rw [Prod.norm_def]
    exact max_le (by linarith [norm_nonneg (fderiv ℝ (u i) z)])
      ((norm_dirDeriv_le he _ _).trans (by linarith))
  have hut : ‖dirDeriv (0, 1) (u i) z‖ ≤ g := norm_dirDeriv_le norm_basis_snd_le _ _
  have h₁ : ‖fderiv ℝ (B i) (z, u i z) ((1, 0), dirDeriv (1, 0) (u i) z)‖ ≤ C * (1 + g) :=
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ hDB (hv norm_basis_fst_le))
  have h₂ {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) :
      ‖fderiv ℝ (A i) (z, u i z) (e, dirDeriv e (u i) z) (dirDeriv (0, 1) (u i) z)‖ ≤
        C * (1 + g) * g :=
    ContinuousLinearMap.le_of_opNorm_le_of_le _ (ContinuousLinearMap.le_of_opNorm_le_of_le _ hDA (hv he)) hut
  have h₃ : ‖A i (z, u i z) (fderiv ℝ (B i) (z, u i z) ((0, 1), dirDeriv (0, 1) (u i) z))‖ ≤
      C * (C * (1 + g)) := ContinuousLinearMap.le_of_opNorm_le_of_le _ hA (ContinuousLinearMap.le_of_opNorm_le_of_le _ hDB (hv norm_basis_snd_le))
  have h₄ := ContinuousLinearMap.le_of_opNorm_le_of_le _ hA (h₂ norm_basis_snd_le)
  rw [h.planeLaplacian_eq i hz]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ (h₂ norm_basis_fst_le))) h₃)) h₄)).trans ?_
  have hCC : 0 ≤ C + C * C := by positivity
  nlinarith [mul_nonneg hCC (sq_nonneg (g - 1))]

/-- The gradient of every member is bounded linearly by that of `P u`. -/
theorem exists_norm_fderiv_le_comp (h : IsEdgeFamily P O a b A B u) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, ∀ z ∈ openRect a b,
      ‖fderiv ℝ (u i) z‖ ≤ c * (1 + ‖fderiv ℝ (fun q => P (u i q)) z‖) := by
  obtain ⟨C, hC₀, hC⟩ := h.exists_coeff_bounds
  obtain ⟨c₀, hc₀⟩ := h.injective_bound
  set k := (1 + C) * max c₀ 0 with hk
  have hk₀ : 0 ≤ k := by positivity
  refine ⟨2 * k + (k * (‖P‖ * C) + C), by positivity, fun i z hz => ?_⟩
  obtain ⟨⟨-, hA, -, -⟩, -, hB, -, -⟩ := hC i _ (h.graph_mem i hz)
  have hinj (x : E) : ‖x‖ ≤ max c₀ 0 * (‖P x‖ + ‖P (A i (z, u i z) x)‖) :=
    (hc₀ i _ ⟨openRect_subset_closedRect hz, h.mapsTo i (openRect_subset_closedRect hz)⟩ x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hu₁ : DifferentiableAt ℝ (u i) z := (h.contDiffAt_two i hz).differentiableAt (by norm_num)
  set g := ‖fderiv ℝ (fun q => P (u i q)) z‖
  have hP {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) : ‖P (dirDeriv e (u i) z)‖ ≤ g := by
    rw [← dirDeriv_clm P hu₁]
    exact norm_dirDeriv_le he _ _
  have hsum := norm_add_norm_le_of_equation (le_max_right _ _) hinj hA hB (h.equation i z hz)
  have hle := (norm_fderiv_le_dirDeriv (u i) z).trans hsum
  have hg : 0 ≤ g := norm_nonneg _
  have hkk : k * (‖P (dirDeriv (0, 1) (u i) z)‖ + ‖P (dirDeriv (1, 0) (u i) z)‖ + ‖P‖ * C) ≤
      k * (g + g + ‖P‖ * C) := by gcongr <;> apply hP <;> simp [Prod.norm_def]
  rw [← hk] at hle
  have : 0 ≤ k * (‖P‖ * C) + C := by positivity
  nlinarith

/-- In an edge family with finite-dimensional target of `P`, smallness of `P u` on a square of
size `r ≤ 1` at the edge bounds the gradient of `u` by `L / r` on half of it, with constants
independent of the index, the place and the size. -/
theorem exists_gradient_bound_of_small [FiniteDimensional ℝ W]
    (h : IsEdgeFamily P O a b A B u) :
    ∃ η > 0, ∃ L : ℝ, ∀ i t₀ r, 0 < r → r ≤ 1 → r ≤ a → |t₀| + r ≤ b →
      (∀ z ∈ Icc 0 r ×ˢ Icc (t₀ - r) (t₀ + r), ‖P (u i z)‖ ≤ η) →
      ∀ z ∈ Ioo 0 (r / 2) ×ˢ Ioo (t₀ - r / 2) (t₀ + r / 2), ‖fderiv ℝ (u i) z‖ ≤ L / r := by
  obtain ⟨M, hM₀, hM⟩ := h.exists_norm_planeLaplacian_le
  obtain ⟨c, hc₀, hc⟩ := h.exists_norm_fderiv_le_comp
  obtain ⟨η, hη, K, hK₀, hK⟩ :=
    exists_gradient_bound_square W (‖P‖ * M * (1 + 2 * c ^ 2))
  refine ⟨η, hη, c * (1 + K), fun i t₀ r hr hr₁ hra hrb hsmall z hz => ?_⟩
  have ht := abs_le.1 (show |t₀| ≤ b - r by linarith)
  have hclosed : Icc 0 r ×ˢ Icc (t₀ - r) (t₀ + r) ⊆ closedRect a b :=
    prod_mono (Icc_subset_Icc le_rfl hra) (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2]))
  have hopen : Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r) ⊆ openRect a b :=
    prod_mono (Ioo_subset_Ioo le_rfl hra) (Ioo_subset_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
  have hhalf : z ∈ Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r) :=
    prod_mono (Ioo_subset_Ioo le_rfl (by linarith))
      (Ioo_subset_Ioo (by linarith) (by linarith)) hz
  have hgrad := (hK (fun q => P (u i q)) t₀ r hr hr₁
    (P.continuous.comp_continuousOn ((h.continuousOn i).mono hclosed))
    (fun x hx => (P.contDiff.contDiffAt.comp x
      (h.contDiffAt_two i (hopen hx))).contDiffWithinAt)
    (fun t hti => h.boundary i t ⟨by linarith [hti.1, ht.1], by linarith [hti.2, ht.2]⟩)
    (fun x hx => by
      rw [planeLaplacian_clm P (h.contDiffAt_two i (hopen hx))]
      set g := ‖fderiv ℝ (fun q => P (u i q)) x‖
      have hsq : ‖fderiv ℝ (u i) x‖ ^ 2 ≤ 2 * c ^ 2 * (1 + g ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hc i x (hopen hx)) 2).trans ?_
        nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (g - 1))]
      calc ‖P (planeLaplacian (u i) x)‖ ≤ ‖P‖ * (M * (1 + ‖fderiv ℝ (u i) x‖ ^ 2)) :=
            (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM i x (hopen hx)) (norm_nonneg _))
        _ ≤ ‖P‖ * (M * (1 + g ^ 2 + 2 * c ^ 2 * (1 + g ^ 2))) := by
            gcongr
            nlinarith
        _ = _ := by ring)
    hsmall z hz).1
  refine (hc i z (hopen hhalf)).trans ?_
  calc c * (1 + ‖fderiv ℝ (fun q => P (u i q)) z‖) ≤ c * (1 / r + K / r) := by
        gcongr
        exact (one_le_div hr).2 hr₁
    _ = _ := by ring

end FloerAnalysis.IsEdgeFamily
