/-
Bounds on all derivatives of strip solutions, on the scale of the gradient.
-/
import Canon.Lemmas.FloerAnalysis.CPT.InteriorEstimate

/-!
# Derivative bounds on the scale of the gradient

For solutions with values in a compact set, a bound `2 M` on the gradient on a square of size
`r₁ / M` gives bounds `C M ^ k` on the derivatives of order `k` on the square of half the size,
with `r₁` and `C` independent of the solution, the structure, the point and `M ≥ 1`.

## Main results

* `FloerAnalysis.exists_scaled_deriv_bound`: the bounds.
* `FloerAnalysis.exists_deriv_bound_of_gradient_bound`: one gradient bound on the whole strip
  gives bounds on all derivatives.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-- A property that holds on small scales near every point of a compact set holds on one scale
near finitely many points, near one of which every point of the set lies with a margin. -/
theorem exists_uniform_pieces {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W] {e : X → W}
    (he : Continuous e) {K : Set X} (hK : IsCompact K) {Q : X → ℝ → ℝ → Prop}
    (h : ∀ x ∈ K, ∃ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₁, Q x ε δ) :
    ∃ η > 0, ∃ δ₁ > 0, ∃ F : Finset (X × ℝ), (∀ p ∈ F, ∀ δ ∈ Ioc (0 : ℝ) δ₁, Q p.1 p.2 δ) ∧
      ∀ y ∈ K, ∃ p ∈ F, ∀ u, dist u (e y) < η → dist u (e p.1) < p.2 := by
  classical
  choose! ε hε δ₁ hδ₁ hQ using h
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => e ⁻¹' ball (e x) (ε x / 2))
    fun x hx => he.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos (hε x hx)))
  have hη : ∃ η > 0, ∀ x ∈ t, η ≤ ε x / 2 ∧ η ≤ δ₁ x := by
    rcases t.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := t.exists_min_image (fun x => min (ε x / 2) (δ₁ x)) h0
    exact ⟨min (ε x₀ / 2) (δ₁ x₀), lt_min (half_pos (hε _ (htK _ hx₀))) (hδ₁ _ (htK _ hx₀)),
      fun x hx => ⟨(hmin x hx).trans (min_le_left _ _), (hmin x hx).trans (min_le_right _ _)⟩⟩
  obtain ⟨η, hη0, hη⟩ := hη
  refine ⟨η, hη0, η, hη0, t.image fun x => (x, ε x), ?_, ?_⟩
  · intro p hp δ hδ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact hQ x (htK x hx) δ ⟨hδ.1, hδ.2.trans (hη x hx).2⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
    refine ⟨(x, ε x), Finset.mem_image.2 ⟨x, hx, rfl⟩, fun u hu => ?_⟩
    have h1 : dist (e y) (e x) < ε x / 2 := hxy
    calc dist u (e x) ≤ dist u (e y) + dist (e y) (e x) := dist_triangle _ _ _
      _ < η + ε x / 2 := add_lt_add hu h1
      _ ≤ ε x := by linarith [(hη x hx).1]

/-- Finitely many upper bounds combine into one. -/
theorem exists_common_bound {α : Type*} (F : Finset α) {P : α → ℝ → Prop}
    (hmono : ∀ a c c', c ≤ c' → P a c → P a c') (h : ∀ a ∈ F, ∃ c, P a c) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a ∈ F, P a c := by
  choose! c hc using h
  refine ⟨∑ a ∈ F, |c a|, Finset.sum_nonneg fun a _ => abs_nonneg _, fun a ha => ?_⟩
  exact hmono a _ _ ((le_abs_self _).trans
    (Finset.single_le_sum (fun b _ => abs_nonneg (c b)) ha)) (hc a ha)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : ι → Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X}

omit [FiniteDimensional ℝ E] in
/-- With gradient at most `G` on a piece of the strip in a square of `D`, the image moves by at
most `G` times the distance. -/
theorem IsStripSolution.dist_embedding_le {J : ℝ × ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (h : IsStripSolution T₀ T₁ J D v) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {c : ℝ × ℝ}
    {r G : ℝ} (hD : closedBall c r ⊆ D)
    (hG : ∀ w ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall c r,
      ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ G)
    {p q : ℝ × ℝ} (hp : p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall c r)
    (hq : q ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall c r) :
    dist (e (v p)) (e (v q)) ≤ G * dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := e ∘ v) (fun w hw => ?_) hG (((convex_Icc _ _).prod convex_univ).inter
      (convex_closedBall c r)) hq hp
  have hd : DifferentiableWithinAt ℝ (e ∘ v) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) w :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1
      (((he.comp_contMDiffOn h.contMDiffOn).mdifferentiableOn (by simp)) w ⟨hD hw.2, hw.1⟩)
  exact (hd.mono_of_mem_nhdsWithin (Filter.inter_mem
    (nhdsWithin_le_nhds (h.isOpen.mem_nhds (hD hw.2))) self_mem_nhdsWithin)).hasFDerivWithinAt.mono
    inter_subset_left

/-- **Bounds on all derivatives at the scale of the gradient, at a point.** -/
theorem exists_scaled_deriv_bound_center (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i))
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, v i z ∈ K) :
    ∃ ρ > 0, ∀ k : ℕ, ∃ C : ℝ, ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ M : ℝ, 1 ≤ M →
      closedBall w (ρ / M) ⊆ D i →
      (∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall w (ρ / M),
        ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ 2 * M) →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ C * M ^ k := by
  have hec : Continuous e := hT.isClosedEmbedding.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hS
  -- the property of an edge
  set QE : ℝ → ℝ → X → ℝ → ℝ → Prop := fun a σ x ε δ => ∀ k : ℕ, ∃ C : ℝ, ∀ (i : ι) (l t : ℝ),
    0 < l → l ≤ 1 →
      (∀ ζ ∈ closedRect δ δ, scaleMap σ l (a, t) ζ ∈ D i ∧
        dist (e (v i (scaleMap σ l (a, t) ζ))) (e x) < ε) →
      (∀ ζ ∈ openRect δ δ, ‖fderivWithin ℝ (e ∘ v i) S (scaleMap σ l (a, t) ζ)‖ ≤ 2 / l) →
      ∀ s ∈ Ico 0 (δ / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v i) S (scaleMap σ l (a, t) (s, 0))‖ ≤ C * l⁻¹ ^ k
    with hQE
  have h₀ : ∀ x ∈ K ∩ T₀, ∃ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₁, QE 0 1 x ε δ := by
    intro x hx
    obtain ⟨φ, L, hxφ, hx0, hstr⟩ := hT.straight_zero x hx.2
    exact exists_edge_estimate hT hJ hv (Or.inl ⟨rfl, rfl⟩)
      (fun i t ht => (hv i).edge_zero t ht) hxφ hx0 hstr (hJ.totallyReal_zero φ L hstr)
  have h₁ : ∀ x ∈ K ∩ T₁, ∃ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₁, QE 1 (-1) x ε δ := by
    intro x hx
    obtain ⟨φ, L, hxφ, hx0, hstr⟩ := hT.straight_one x hx.2
    exact exists_edge_estimate hT hJ hv (Or.inr ⟨rfl, rfl⟩)
      (fun i t ht => (hv i).edge_one t ht) hxφ hx0 hstr (hJ.totallyReal_one φ L hstr)
  obtain ⟨η₀, hη₀, d₀, hd₀, F₀, hF₀, hcov₀⟩ :=
    exists_uniform_pieces hec (hK.inter_right hT.isClosed_zero) h₀
  obtain ⟨η₁, hη₁, d₁, hd₁, F₁, hF₁, hcov₁⟩ :=
    exists_uniform_pieces hec (hK.inter_right hT.isClosed_one) h₁
  obtain ⟨η₂, hη₂, d₂, hd₂, F₂, hF₂, hcov₂⟩ :=
    exists_uniform_pieces hec hK fun x _ => exists_interior_estimate hT hJ hv x
  set δ := min (min (min d₀ d₁) (min d₂ 1)) (min (min η₀ η₁) η₂ / 3) with hδdef
  have hδ : 0 < δ := by positivity
  have hδd₀ : δ ≤ d₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδd₁ : δ ≤ d₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδd₂ : δ ≤ d₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδη : 3 * δ ≤ η₀ ∧ 3 * δ ≤ η₁ ∧ 3 * δ ≤ η₂ := by
    have h : 3 * δ ≤ min (min η₀ η₁) η₂ := by
      have := min_le_right (min (min d₀ d₁) (min d₂ 1)) (min (min η₀ η₁) η₂ / 3)
      linarith
    exact ⟨h.trans ((min_le_left _ _).trans (min_le_left _ _)),
      h.trans ((min_le_left _ _).trans (min_le_right _ _)), h.trans (min_le_right _ _)⟩
  refine ⟨2 * δ, by positivity, fun k => ?_⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_common_bound F₀
    (P := fun p C => ∀ (i : ι) (l t : ℝ), 0 < l → l ≤ 1 →
      (∀ ζ ∈ closedRect δ δ, scaleMap 1 l (0, t) ζ ∈ D i ∧
        dist (e (v i (scaleMap 1 l (0, t) ζ))) (e p.1) < p.2) →
      (∀ ζ ∈ openRect δ δ, ‖fderivWithin ℝ (e ∘ v i) S (scaleMap 1 l (0, t) ζ)‖ ≤ 2 / l) →
      ∀ s ∈ Ico 0 (δ / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v i) S (scaleMap 1 l (0, t) (s, 0))‖ ≤ C * l⁻¹ ^ k)
    (fun p c c' hcc h i l t hl hl1 hin hgr s hs => (h i l t hl hl1 hin hgr s hs).trans
      (mul_le_mul_of_nonneg_right hcc (by positivity)))
    fun p hp => hF₀ p hp δ ⟨hδ, hδd₀⟩ k
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_common_bound F₁
    (P := fun p C => ∀ (i : ι) (l t : ℝ), 0 < l → l ≤ 1 →
      (∀ ζ ∈ closedRect δ δ, scaleMap (-1) l (1, t) ζ ∈ D i ∧
        dist (e (v i (scaleMap (-1) l (1, t) ζ))) (e p.1) < p.2) →
      (∀ ζ ∈ openRect δ δ, ‖fderivWithin ℝ (e ∘ v i) S (scaleMap (-1) l (1, t) ζ)‖ ≤ 2 / l) →
      ∀ s ∈ Ico 0 (δ / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v i) S (scaleMap (-1) l (1, t) (s, 0))‖ ≤ C * l⁻¹ ^ k)
    (fun p c c' hcc h i l t hl hl1 hin hgr s hs => (h i l t hl hl1 hin hgr s hs).trans
      (mul_le_mul_of_nonneg_right hcc (by positivity)))
    fun p hp => hF₁ p hp δ ⟨hδ, hδd₁⟩ k
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_common_bound F₂
    (P := fun p C => ∀ (i : ι) (l : ℝ) (c : ℝ × ℝ), 0 < l → l ≤ 1 →
      (∀ ζ ∈ ball (0 : ℝ × ℝ) (δ / 4), scaleMap 1 l c ζ ∈ D i ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
        dist (e (v i (scaleMap 1 l c ζ))) (e p.1) < p.2) →
      (∀ ζ ∈ ball (0 : ℝ × ℝ) (δ / 4),
        ‖fderivWithin ℝ (e ∘ v i) S (scaleMap 1 l c ζ)‖ ≤ 2 / l) →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) S c‖ ≤ C * l⁻¹ ^ k)
    (fun p c c' hcc h i l t hl hl1 hin hgr => (h i l t hl hl1 hin hgr).trans
      (mul_le_mul_of_nonneg_right hcc (by positivity)))
    fun p hp => hF₂ p hp (δ / 4) ⟨by positivity, by linarith⟩ k
  refine ⟨C₀ + C₁ + C₂, fun i w hw M hM hD hgr => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le hM
  set l := M⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 hM0
  have hl1 : l ≤ 1 := inv_le_one_of_one_le₀ hM
  have hll : l⁻¹ = M := inv_inv M
  have h2l : 2 / l = 2 * M := by rw [hl, div_inv_eq_mul]
  have hρ : 2 * δ / M = 2 * δ * l := div_eq_mul_inv _ _
  rw [hρ] at hD hgr
  -- points near `w` have image near that of a nearby base point
  have hnear : ∀ c ∈ S ∩ closedBall w (2 * δ * l), ∀ p ∈ S ∩ closedBall w (2 * δ * l),
      dist p c ≤ δ * l → dist (e (v i p)) (e (v i c)) < 3 * δ := by
    intro c hc p hp hd
    refine ((hv i).dist_embedding_le hT.contMDiff hD hgr hp hc).trans_lt ?_
    calc 2 * M * dist p c ≤ 2 * M * (δ * l) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * δ := by rw [hl]; field_simp
      _ < 3 * δ := by linarith
  have hK' : C₀ * l⁻¹ ^ k ≤ (C₀ + C₁ + C₂) * M ^ k ∧ C₁ * l⁻¹ ^ k ≤ (C₀ + C₁ + C₂) * M ^ k ∧
      C₂ * l⁻¹ ^ k ≤ (C₀ + C₁ + C₂) * M ^ k := by
    rw [hll]
    have : 0 ≤ M ^ k := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> exact mul_le_mul_of_nonneg_right (by linarith) this
  -- an edge
  have edge : ∀ (a σ : ℝ), |σ| = 1 → a ∈ Icc (0 : ℝ) 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, a + σ * s ∈ Icc (0 : ℝ) 1) → dist w.1 a < δ * l / 4 →
      (∀ ζ ∈ closedRect δ δ, scaleMap σ l (a, w.2) ζ ∈ S ∩ closedBall w (2 * δ * l) ∧
        dist (scaleMap σ l (a, w.2) ζ) (a, w.2) ≤ δ * l) ∧
        ((a, w.2) : ℝ × ℝ) ∈ S ∩ closedBall w (2 * δ * l) := by
    intro a σ hσ ha hin hd
    have hc : ((a, w.2) : ℝ × ℝ) ∈ S ∩ closedBall w (2 * δ * l) := by
      refine ⟨⟨ha, trivial⟩, ?_⟩
      rw [mem_closedBall, Prod.dist_eq, dist_comm a]
      exact max_le (by linarith [mul_pos hδ hl0]) (by simp only [dist_self]; positivity)
    refine ⟨fun ζ hζ => ?_, hc⟩
    have hd1 : dist (scaleMap σ l (a, w.2) ζ) (a, w.2) ≤ δ * l := by
      have h := dist_scaleMap_le (c := (a, w.2)) hσ hl0.le ζ 0
      rw [scaleMap_zero] at h
      refine h.trans ?_
      rw [mul_comm δ l, dist_zero_right]
      refine mul_le_mul_of_nonneg_left ?_ hl0.le
      exact max_le (abs_le.2 ⟨by linarith [hζ.1.1], hζ.1.2⟩) (abs_le.2 ⟨hζ.2.1, hζ.2.2⟩)
    refine ⟨⟨⟨?_, trivial⟩, ?_⟩, hd1⟩
    · simp only [scaleMap, mul_assoc]
      exact hin (l * ζ.1)
        ⟨mul_nonneg hl0.le hζ.1.1, mul_le_one₀ hl1 hζ.1.1 (hζ.1.2.trans hδ1)⟩
    · rw [mem_closedBall]
      refine (dist_triangle _ ((a, w.2) : ℝ × ℝ) w).trans ?_
      have : dist ((a, w.2) : ℝ × ℝ) w ≤ δ * l := by
        rw [Prod.dist_eq, dist_comm a]
        exact max_le (by linarith [mul_pos hδ hl0]) (by simp only [dist_self]; positivity)
      linarith
  by_cases hw0 : w.1 < δ * l / 4
  · obtain ⟨hin, hc⟩ := edge 0 1 abs_one ⟨le_rfl, zero_le_one⟩
      (fun s hs => by simpa using hs) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1.1]; exact hw0)
    obtain ⟨p, hp, hpd⟩ := hcov₀ (v i (0, w.2))
      ⟨hvK i _ ⟨hD hc.2, hc.1⟩, (hv i).edge_zero w.2 (hD hc.2)⟩
    have h := hC₀ p hp i l w.2 hl0 hl1 (fun ζ hζ => ⟨hD (hin ζ hζ).1.2,
        hpd _ ((hnear _ hc _ (hin ζ hζ).1 (hin ζ hζ).2).trans_le hδη.1)⟩)
      (fun ζ hζ => (hgr _ (hin ζ (openRect_subset_closedRect hζ)).1).trans_eq h2l.symm)
      (w.1 / l) ⟨div_nonneg hw.1.1 hl0.le, by rw [div_lt_iff₀ hl0]; linarith⟩
    have heq : scaleMap 1 l (0, w.2) (w.1 / l, 0) = w := by
      ext <;> simp [scaleMap]; field_simp
    rw [heq] at h
    exact h.trans hK'.1
  by_cases hw1 : 1 - w.1 < δ * l / 4
  · obtain ⟨hin, hc⟩ := edge 1 (-1) (by simp) ⟨zero_le_one, le_rfl⟩
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hw.1.2)]; exact hw1)
    obtain ⟨p, hp, hpd⟩ := hcov₁ (v i (1, w.2))
      ⟨hvK i _ ⟨hD hc.2, hc.1⟩, (hv i).edge_one w.2 (hD hc.2)⟩
    have h := hC₁ p hp i l w.2 hl0 hl1 (fun ζ hζ => ⟨hD (hin ζ hζ).1.2,
        hpd _ ((hnear _ hc _ (hin ζ hζ).1 (hin ζ hζ).2).trans_le hδη.2.1)⟩)
      (fun ζ hζ => (hgr _ (hin ζ (openRect_subset_closedRect hζ)).1).trans_eq h2l.symm)
      ((1 - w.1) / l) ⟨div_nonneg (sub_nonneg.2 hw.1.2) hl0.le, by rw [div_lt_iff₀ hl0]; linarith⟩
    have heq : scaleMap (-1) l (1, w.2) ((1 - w.1) / l, 0) = w := by
      ext <;> simp [scaleMap]; field_simp; ring
    rw [heq] at h
    exact h.trans hK'.2.1
  -- away from the edges
  rw [not_lt] at hw0 hw1
  have hin : ∀ ζ ∈ ball (0 : ℝ × ℝ) (δ / 4), scaleMap 1 l w ζ ∈ Ioo (0 : ℝ) 1 ×ˢ univ ∧
      dist (scaleMap 1 l w ζ) w ≤ δ * l := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have h1 := abs_lt.1 ((norm_fst_le ζ).trans_lt hζ)
    refine ⟨⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
    · simp only [scaleMap, one_mul]
      nlinarith
    · simp only [scaleMap, one_mul]
      nlinarith
    · have h := dist_scaleMap_le (c := w) (σ := 1) abs_one hl0.le ζ 0
      rw [scaleMap_zero, dist_zero_right] at h
      exact h.trans (by nlinarith)
  have hc : w ∈ S ∩ closedBall w (2 * δ * l) := ⟨hw, mem_closedBall_self (by positivity)⟩
  have hmem : ∀ ζ ∈ ball (0 : ℝ × ℝ) (δ / 4),
      scaleMap 1 l w ζ ∈ S ∩ closedBall w (2 * δ * l) := fun ζ hζ =>
    ⟨prod_mono Ioo_subset_Icc_self subset_rfl (hin ζ hζ).1,
      (hin ζ hζ).2.trans (by linarith [mul_pos hδ hl0])⟩
  obtain ⟨p, hp, hpd⟩ := hcov₂ (v i w) (hvK i w ⟨hD hc.2, hw⟩)
  exact (hC₂ p hp i l w hl0 hl1 (fun ζ hζ => ⟨⟨hD (hmem ζ hζ).2, (hin ζ hζ).1⟩,
      hpd _ ((hnear _ hc _ (hmem ζ hζ) (hin ζ hζ).2).trans_le hδη.2.2)⟩)
    (fun ζ hζ => (hgr _ (hmem ζ hζ)).trans_eq h2l.symm)).trans hK'.2.2

/-- **Bounds on all derivatives at the scale of the gradient.** -/
theorem exists_scaled_deriv_bound (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i))
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, v i z ∈ K) :
    ∃ r₁ > 0, ∀ k : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ M : ℝ, 1 ≤ M →
      closedBall z (r₁ / M) ⊆ D i →
      (∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r₁ / M),
        ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ 2 * M) →
      ∀ w ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r₁ / (2 * M)),
        ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ C * M ^ k := by
  obtain ⟨ρ, hρ, h⟩ := exists_scaled_deriv_bound_center hT hJ hv hK hvK
  refine ⟨2 * ρ, by positivity, fun k => (h k).imp fun C hC i z _ M hM hD hgr w hw => ?_⟩
  have hsub : closedBall w (ρ / M) ⊆ closedBall z (2 * ρ / M) := by
    refine closedBall_subset_closedBall' ?_
    have := mem_closedBall.1 hw.2
    rw [mul_div_mul_left _ _ two_ne_zero] at this
    rw [mul_div_assoc]
    linarith
  exact hC i w hw.1 M hM (hsub.trans hD) fun p hp => hgr p ⟨hp.1, hsub hp.2⟩

/-- Solutions on the whole strip with one bound on the gradient have bounds on all derivatives. -/
theorem exists_deriv_bound_of_gradient_bound (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) univ (v i))
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v i z ∈ K) {G : ℝ}
    (hG : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G) (k : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  obtain ⟨ρ, -, h⟩ := exists_scaled_deriv_bound_center hT hJ hv hK fun i z hz => hvK i z hz.2
  obtain ⟨C, hC⟩ := h k
  exact ⟨C * max G 1 ^ k, fun i z hz => hC i z hz _ (le_max_right _ _) (subset_univ _)
    fun p hp => (hG i p hp.1).trans (by linarith [le_max_left G 1, le_max_right G 1])⟩

end FloerAnalysis
