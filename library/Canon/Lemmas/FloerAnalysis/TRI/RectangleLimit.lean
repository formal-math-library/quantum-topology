/-
The compactness theorem for holomorphic rectangles of converging modulus.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CommonInput
import Canon.Lemmas.FloerAnalysis.TRI.ChainReparam
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEnd
import Canon.Lemmas.FloerAnalysis.TRI.TriangleOfCharts

/-!
# Compactness of holomorphic rectangles

A sequence of holomorphic rectangles with fixed vertices whose heights tend to `h₀ > 0`, bounded in
the charts of the rectangle, has a subsequence that converges on compact sets off the vertices to
a holomorphic rectangle of height `h₀`, possibly with other vertices, and breaks at each vertex
into a chain of strips of the path there (Ozsváth and Szabó, §8.4.3).  The middle vertices are
read in their exact coordinates; the chains are stated in those of the two punctures.

## Main results

* `FloerAnalysis.isHolomorphicRectangle_of_limit`: limits of rectangles are rectangles.
* `FloerAnalysis.exists_subseq_holomorphic_rectangle`: the compactness theorem.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open CornerBreaking

/-- Off the vertices the three domains cover the disc, the heights `b` away from `h`. -/
theorem exists_mem_rectangle_domain {h : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hv : z ∉ rectangleCorners h) :
    ((stripInv z).re, (stripInv z).im) ∈ lowerDomain ∨
      (∃ b, 0 < b ∧ b < h ∧ ((stripInv z).re, (stripInv z).im) ∈ middleDomain b) ∨
      ∃ b, h < b ∧ ((stripInv z).re, (stripInv z).im) ∈ aboveDomain b := by
  simp only [rectangleCorners, heightPoint, mem_insert_iff, mem_singleton_iff, not_or] at hv
  have hne : ∀ b : ℝ, z ≠ stripMap (b * I) → ¬((stripInv z).re ≤ 0 ∧ (stripInv z).im = b) := by
    rintro b hb ⟨h1, h2⟩
    apply hb
    rw [← stripMap_stripInv_of_ne hz hv.1 hv.2.2.2]
    congr 1
    apply Complex.ext
    · simpa using le_antisymm h1 (re_stripInv_mem hz hv.1 hv.2.2.2).1
    · simpa using h2
  rcases lt_or_ge 0 (stripInv z).re with hre | hre
  · exact Or.inl (Or.inl hre)
  rcases lt_trichotomy (stripInv z).im 0 with h0 | h0 | h0
  · exact Or.inl (Or.inr h0)
  · exact absurd ⟨hre, h0⟩ (hne 0 hv.2.1)
  rcases lt_trichotomy (stripInv z).im h with h1 | h1 | h1
  · exact Or.inr (Or.inl ⟨((stripInv z).im + h) / 2, by linarith, by linarith,
      Or.inr ⟨h0, by linarith⟩⟩)
  · exact absurd ⟨hre, h1⟩ (hne h hv.2.2.1)
  · exact Or.inr (Or.inr ⟨((stripInv z).im + h) / 2, by linarith, Or.inr (by linarith)⟩)

variable {X : Type*} [MetricSpace X]

/-- Locally uniform convergence off the vertices, read in moving charts at a vertex. -/
theorem tendsto_vertexForm {V : Set (closedBall (0 : ℂ) 1)} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {g : closedBall (0 : ℂ) 1 → X} {F : ℂ → X} (hF : ∀ z : closedBall (0 : ℂ) 1, F z = g z)
    (hV : IsClosed V) (hg : ContinuousOn g Vᶜ)
    (hloc : TendstoLocallyUniformlyOn (fun n => ⇑(u n)) g atTop Vᶜ)
    {c δ : ℕ → ℝ} {c₀ δ₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hδ : Tendsto δ atTop (𝓝 δ₀))
    {s : Icc (0 : ℝ) 1} {t : ℝ} (hmem : vertexEnd c₀ δ₀ 0 (s, -t) ∉ V) :
    Tendsto (fun n => vertexForm (c n) (δ n) (diskExtension (u n)) ((s : ℝ), t)) atTop
      (𝓝 (vertexForm c₀ δ₀ F ((s : ℝ), t))) := by
  have hcoe : ∀ b d : ℝ,
      (vertexEnd b d 0 (s, -t) : ℂ) = vertexChart b d ((s : ℝ) + (t : ℂ) * I) := by
    intro b d
    simp [vertexEnd]
  have hz : Tendsto (fun n => vertexEnd (c n) (δ n) 0 (s, -t)) atTop
      (𝓝 (vertexEnd c₀ δ₀ 0 (s, -t))) :=
    ((continuous_eval_const (s, -t)).tendsto _).comp (tendsto_vertexEnd hc hδ 0)
  have h := hloc.tendsto_comp (hg _ hmem) hmem
    (tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually_mem (hV.isOpen_compl.mem_nhds hmem)⟩)
  simp only [vertexForm, ← hcoe, hF]
  exact h.congr fun n => by rw [diskExtension, dif_pos (vertexEnd (c n) (δ n) 0 (s, -t)).2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Ta Tb Tc Td : Set X} {e : X → W} {T A : ℝ}
  {J : ℕ → ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {P₀ P₁ P₂ P₃ : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [CompactSpace X] in
/-- A pointwise limit of rectangles off the limit vertices that solves the equations in the charts
of the strip and has values at the vertices on the two edges there is a rectangle. -/
theorem isHolomorphicRectangle_of_limit {h : ℕ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hh : Tendsto h atTop (𝓝 h₀))
    (hJ' : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p),
      J' z p (J' z p w) = -w)
    (hcl : IsClosed Ta ∧ IsClosed Tb ∧ IsClosed Tc ∧ IsClosed Td)
    {f : ℕ → C(closedBall (0 : ℂ) 1, X)} {U : C(closedBall (0 : ℂ) 1, X)}
    (hrect : ∀ n, IsHolomorphicRectangle Ta Tb Tc Td (h n) (J n) (diskExtension (f n)))
    (hlim : ∀ z : closedBall (0 : ℂ) 1, z ∉ range (rectangleVertex h₀) →
      Tendsto (fun n => f n z) atTop (𝓝 (U z)))
    (hvert : ∀ k, U (rectangleVertex h₀ k) ∈ ![Tb ∩ Ta, Tc ∩ Tb, Td ∩ Tc, Td ∩ Ta] k)
    (hcover : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ rectangleCorners h₀ → ∃ (T₀ : Set X) (D : Set (ℝ × ℝ)),
      ((stripInv z).re, (stripInv z).im) ∈ D ∧
      IsStripSolution T₀ Ta (fun p => J' (discChart 1 (p.1 + p.2 * I))) D
        (cornerForm 1 (diskExtension U))) :
    IsHolomorphicRectangle Ta Tb Tc Td h₀ J' (diskExtension U) := by
  have hU : ∀ z : closedBall (0 : ℂ) 1, diskExtension U z = U z := fun z => dif_pos z.2
  set V := range (rectangleVertex h₀) with hV
  have hleft : ∀ t : ℝ, t ≠ 0 → t ≠ h₀ → Tendsto
      (fun n => diskExtension (f n) (stripMap (t * I))) atTop
      (𝓝 (diskExtension U (stripMap (t * I)))) := by
    intro t h0 h1
    have hmem : stripMap (t * I) ∈ closedBall (0 : ℂ) 1 := (heightPoint t).2
    simp only [diskExtension, dif_pos hmem]
    refine hlim _ fun hzV => ?_
    rw [hV, ← coe_mem_rectangleCorners] at hzV
    exact stripMap_notMem_rectangleCorners (p := ((0 : ℝ), t)) (by simp) (fun _ => ⟨h0, h1⟩)
      (by simpa using hzV)
  have hvertex : ∀ (k : Fin 4) {z : ℂ}, (rectangleVertex h₀ k : ℂ) = z →
      U (rectangleVertex h₀ k) = diskExtension U z := fun k z hk => by
    rw [← hk, hU]
  refine ⟨hh₀.le, hJ', fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun t ht => ?_,
    fun t ht0 ht => ?_, fun t ht => ?_⟩
  · obtain ⟨T₀, D, hzD, hsol⟩ := hcover z (mem_closedBall_zero_iff.1 hz.1) hz.2
    exact (contMDiffWithinAt_of_cornerForm hsol
      ⟨hz.1, fun h' => hz.2 (pair_subset_rectangleCorners h₀ h')⟩ hzD).mono
      fun w hw => ⟨hw.1, fun h' => hw.2 (pair_subset_rectangleCorners h₀ h')⟩
  · have hn := mem_ball_zero_iff.1 hz
    obtain ⟨T₀, D, hzD, hsol⟩ := hcover z hn.le
      (disjoint_left.1 (disjoint_ball_rectangleCorners h₀) hz)
    exact mfderiv_I_eq_of_isStripSolution hJ' hsol hz hzD
  -- the edges: by closedness off the vertices, by the corners at them
  · rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
    set y : closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 hn.le⟩
    by_cases hy : y ∈ V
    · obtain ⟨k, hk⟩ := hy
      rw [← hk]
      fin_cases k
      · exact (hvert 0).2
      iterate 2
        exfalso
        have hz' := congrArg Subtype.val hk
        simp [y, rectangleVertex, heightPoint] at hz'
        have := re_stripMap_neg_of_re_eq_zero (w := ((0 : ℝ) : ℂ) * I) (by simp)
        have := re_stripMap_neg_of_re_eq_zero (w := (h₀ : ℂ) * I) (by simp)
        rw [← hz'] at hre
        simp at *
        linarith
      · exact (hvert 3).2
    · refine hcl.1.mem_of_tendsto (hlim y hy) (Eventually.of_forall fun n => ?_)
      have h' := (hrect n).edge_right z hn hre
      rwa [diskExtension, dif_pos] at h'
  · rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [← hvertex 1 (z := stripMap (((0 : ℝ) : ℂ) * I)) rfl]
      exact (hvert 1).2
    · exact hcl.2.1.mem_of_tendsto (hleft t ht'.ne (ht'.trans hh₀).ne)
        (Eventually.of_forall fun n => (hrect n).edge_lower t ht)
  · rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · rw [← hvertex 1 (z := stripMap (((0 : ℝ) : ℂ) * I)) rfl]
      exact (hvert 1).1
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [← hvertex 2 (z := stripMap ((t : ℂ) * I)) rfl]
      exact (hvert 2).2
    · exact hcl.2.2.1.mem_of_tendsto (hleft t ht0'.ne' ht'.ne)
        ((hh.eventually_const_lt ht').mono fun n hn =>
          (hrect n).edge_middle t ht0 (le_of_lt hn))
  · rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [← hvertex 2 (z := stripMap ((h₀ : ℂ) * I)) rfl]
      exact (hvert 2).1
    · exact hcl.2.2.2.mem_of_tendsto (hleft t (hh₀.trans ht').ne' ht'.ne')
        ((hh.eventually_lt_const ht').mono fun n hn =>
          (hrect n).edge_upper t (le_of_lt hn))

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- The lines of breaking are continuous paths of arcs. -/
theorem IsEndLine.continuous {T₀ T₁ : Set X}
    {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {C : ℕ → ℝ} {σ : ℝ}
    {γ : ℝ → C(Icc (0 : ℝ) 1, X)} (h : IsEndLine T₀ T₁ e P A C σ γ) : Continuous γ := by
  obtain ⟨w, hw, hγ⟩ := h
  have hcm := hw.solution.contMDiffOn
  rw [univ_inter] at hcm
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [hγ]
  exact hcm.continuousOn.comp_continuous
    (f := fun p : ℝ × Icc (0 : ℝ) 1 => ((p.2 : ℝ), σ * p.1)) (by fun_prop)
    fun p => ⟨p.2.2, mem_univ _⟩

/-- **Compactness of holomorphic rectangles of converging height.**  The middle vertices are read
in the charts moved by `0` and by `δ n`; the chains there in those of the punctures, started at
any time `τ`. -/
theorem exists_subseq_holomorphic_rectangle {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀))
    (hh₀ : 0 < h₀) {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) {τ₀ τ' : ℝ}
    (hτ₀ : |δ₀| + 2 / (1 - Real.exp (-(π * h₀))) ≤ Real.exp (π * τ₀)) (hτ' : h₀ ≤ τ') (τ : ℝ)
    {f : ℕ → C(closedBall (0 : ℂ) 1, X)} {val : Fin 4 → X}
    (hval : ∀ n k, f n (rectangleVertex (h n) k) = val k)
    (hrect : ∀ n, IsHolomorphicRectangle Ta Tb Tc Td (h n) (J n) (diskExtension (f n)))
    (hJ' : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p),
      J' z p (J' z p w) = -w)
    (h₁ : IsBoundedEnd Tb Ta e lowerDomain (-1) T A
      (fun n p => J n (discChart 1 (p.1 + p.2 * I))) (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      P₀ fun n => cornerForm 1 (diskExtension (f n)))
    (h₂ : IsBoundedEnd Tc Tb e (endDomain τ₀) (-1) T A
      (fun n p => J n (vertexChart 0 0 (p.1 + p.2 * I)))
      (fun p => J' (vertexChart 0 0 (p.1 + p.2 * I))) P₁
      fun n => vertexForm 0 0 (diskExtension (f n)))
    (h₃ : IsBoundedEnd Td Tc e (endDomain τ₀) (-1) T A
      (fun n p => J n (vertexChart (h n) (δ n) (p.1 + p.2 * I)))
      (fun p => J' (vertexChart h₀ δ₀ (p.1 + p.2 * I))) P₂
      fun n => vertexForm (h n) (δ n) (diskExtension (f n)))
    (h₄ : IsBoundedEnd Td Ta e (aboveDomain τ') 1 T A
      (fun n p => J n (discChart 1 (p.1 + p.2 * I))) (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      P₃ fun n => cornerForm 1 (diskExtension (f n)))
    (hmid : ∀ b, 0 < b → b < h₀ → ∃ N, IsBoundedPiece Tc Ta e (middleDomain b)
      (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
      (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (f (n + N))))
    (habove : ∀ b, h₀ < b → ∃ N, IsBoundedPiece Td Ta e (aboveDomain b)
      (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
      (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (f (n + N)))) :
    ∃ (φ : ℕ → ℕ) (U : C(closedBall (0 : ℂ) 1, X)) (C₁ C₂ C₃ C₄ : ℕ → ℝ), StrictMono φ ∧
      IsHolomorphicRectangle Ta Tb Tc Td h₀ J' (diskExtension U) ∧
      (∀ k, U (rectangleVertex h₀ k) ∈ ![Tb ∩ Ta, Tc ∩ Tb, Td ∩ Tc, Td ∩ Ta] k) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K → Disjoint K (range (rectangleVertex h₀)) →
        TendstoUniformlyOn (fun n => ⇑(f (φ n))) U atTop K) ∧
      ∀ k, Chain (![IsEndLine Tb Ta e P₀ A C₁ (-1), IsEndLine Tc Tb e P₁ A C₂ (-1),
          IsEndLine Td Tc e P₂ A C₃ (-1), IsEndLine Td Ta e P₃ A C₄ 1] k)
        (fun n => arcSlice (rectangleEnd τ τ' (h (φ n)) k) (f (φ n))) (fun _ => max T 1)
        (ContinuousMap.const _ (U (rectangleVertex h₀ k))) (ContinuousMap.const _ (val k)) := by
  classical
  have hec : Continuous e := h₁.target.isClosedEmbedding.continuous
  have hinj : Function.Injective e := h₁.target.isClosedEmbedding.injective
  have hdown : ∀ ε > 0, ∃ δ > 0, ∀ p q, dist (e p) (e q) < δ → dist p q < ε :=
    fun ε hε => exists_dist_lt_of_dist_image_lt hec hinj hε
  set a : ℝ := max T 1 with ha_def
  have ha : 0 < a := one_pos.trans_le (le_max_right _ _)
  have hTa : T ≤ a := le_max_left _ _
  -- the inputs of breaking with common constants
  obtain ⟨C₁, ε₁, κ₁, hI₁⟩ := h₁.exists_input hTa
    (fun n t s => endSlice_apply 1 (-1) (f n) t s) fun n => continuous_endSlice 1 (-1) (f n)
  have hline : ∀ (c d : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) (t : ℝ) (s : Icc (0 : ℝ) 1),
      arcSlice (vertexEnd c d 0) u t s = vertexForm c d (diskExtension u) ((s : ℝ), -1 * t) := by
    intro c d u t s
    rw [arcSlice_vertexEnd, add_zero, neg_one_mul]
  obtain ⟨C₂, ε₂, κ₂, hI₂⟩ := h₂.exists_input hTa (fun n => hline 0 0 (f n))
    fun n => continuous_arcSlice _ (f n)
  obtain ⟨C₃, ε₃, κ₃, hI₃⟩ := h₃.exists_input hTa (fun n => hline (h n) (δ n) (f n))
    fun n => continuous_arcSlice _ (f n)
  obtain ⟨C₄, ε₄, κ₄, hI₄⟩ := h₄.exists_input hTa
    (fun n t s => endSlice_apply 1 1 (f n) t s) fun n => continuous_endSlice 1 1 (f n)
  set Line : Fin 4 → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop :=
    ![IsEndLine Tb Ta e P₀ A C₁ (-1), IsEndLine Tc Tb e P₁ A C₂ (-1),
      IsEndLine Td Tc e P₂ A C₃ (-1), IsEndLine Td Ta e P₃ A C₄ 1] with hLine
  set Q : Fin 4 → Set X := ![Tb ∩ Ta, Tc ∩ Tb, Td ∩ Tc, Td ∩ Ta] with hQ
  set G : Set X := ⋃ k, Q k with hG
  have hGfin : G.Finite := finite_iUnion fun k => by
    fin_cases k
    exacts [h₁.target.finite_inter, h₂.target.finite_inter, h₃.target.finite_inter,
      h₄.target.finite_inter]
  set En : Fin 4 → ℕ → ℝ → ℝ :=
    ![fun n => endEnergy (-1) (e ∘ cornerForm 1 (diskExtension (f n))),
      fun n t => endEnergy (-1) (e ∘ vertexForm 0 0 (diskExtension (f n))) (t + τ₀),
      fun n t => endEnergy (-1) (e ∘ vertexForm (h n) (δ n) (diskExtension (f n))) (t + τ₀),
      fun n t => endEnergy 1 (e ∘ cornerForm 1 (diskExtension (f n))) (t + τ')] with hEn
  have hshift : ∀ (c d : ℝ) (u : C(closedBall (0 : ℂ) 1, X)),
      (fun t => arcSlice (vertexEnd c d 0) u (t + τ₀)) = arcSlice (vertexEnd c d τ₀) u := by
    intro c d u
    funext t
    refine ContinuousMap.ext fun s => ?_
    rw [arcSlice_vertexEnd, arcSlice_vertexEnd, add_zero]
  have hstrip : ∀ (σ d : ℝ) (u : C(closedBall (0 : ℂ) 1, X)),
      (fun t => endSlice 1 σ u (t + d)) = arcSlice (stripEnd σ d) u := fun σ d u => rfl
  have hτ'0 : 0 ≤ τ' := hh₀.le.trans hτ'
  have hτ₀0 : 0 ≤ τ₀ := by
    have he : 0 < 1 - Real.exp (-(π * h₀)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [mul_pos Real.pi_pos hh₀]))
    have h1 : 1 ≤ 2 / (1 - Real.exp (-(π * h₀))) :=
      (le_div_iff₀ he).2 (by linarith [Real.exp_pos (-(π * h₀))])
    by_contra! hneg
    linarith [Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos hneg), abs_nonneg δ₀]
  have hτ0 : |(0 : ℝ)| + 2 / (1 - Real.exp (-(π * h₀))) ≤ Real.exp (π * τ₀) :=
    le_trans (by simp) hτ₀
  set Φ : ℕ → Fin 4 → C(Icc (0 : ℝ) 1 × ℝ, closedBall (0 : ℂ) 1) := fun n =>
    ![stripEnd (-1) 0, vertexEnd 0 0 τ₀, vertexEnd (h n) (δ n) τ₀, stripEnd 1 τ'] with hΦ
  set Φ₀ : Fin 4 → C(Icc (0 : ℝ) 1 × ℝ, closedBall (0 : ℂ) 1) :=
    ![stripEnd (-1) 0, vertexEnd 0 0 τ₀, vertexEnd h₀ δ₀ τ₀, stripEnd 1 τ'] with hΦ₀
  have hI : ∀ k, ∃ ε κ : ℝ, Input (Line k) (ContinuousMap.const _ '' Q k) ε κ
      (fun n => arcSlice (Φ n k) (f n)) (fun _ => a) (En k) := by
    intro k
    fin_cases k
    · refine ⟨ε₁, κ₁, ?_⟩
      have h' := hI₁.shift 0 (b' := fun _ => a) (fun _ => by simp)
      simp only [add_zero] at h'
      exact (congrArg (fun γ => Input (Line 0) (ContinuousMap.const _ '' Q 0) ε₁ κ₁ γ (fun _ => a)
        (En 0)) (funext fun n => (hstrip (-1) 0 (f n)).symm.trans (by simp))).mpr h'
    · refine ⟨ε₂, κ₂, ?_⟩
      exact (congrArg (fun γ => Input (Line 1) (ContinuousMap.const _ '' Q 1) ε₂ κ₂ γ (fun _ => a)
        (En 1)) (funext fun n => hshift 0 0 (f n))).mp
        (hI₂.shift τ₀ (b' := fun _ => a) fun _ => by linarith)
    · refine ⟨ε₃, κ₃, ?_⟩
      exact (congrArg (fun γ => Input (Line 2) (ContinuousMap.const _ '' Q 2) ε₃ κ₃ γ (fun _ => a)
        (En 2)) (funext fun n => hshift (h n) (δ n) (f n))).mp
        (hI₃.shift τ₀ (b' := fun _ => a) fun _ => by linarith)
    · refine ⟨ε₄, κ₄, ?_⟩
      exact (congrArg (fun γ => Input (Line 3) (ContinuousMap.const _ '' Q 3) ε₄ κ₄ γ (fun _ => a)
        (En 3)) (funext fun n => hstrip 1 τ' (f n))).mp
        (hI₄.shift τ' (b' := fun _ => a) fun _ => by linarith)
  choose εk κk hIk using hI
  obtain ⟨ε, κ, hIc⟩ := exists_common_input (hGfin.image (ContinuousMap.const (Icc (0 : ℝ) 1)))
    (fun k => image_mono (subset_iUnion Q k)) hIk
  -- equicontinuity from the pieces
  have heq : ∀ z ∉ range (rectangleVertex h₀), ∀ ε > (0 : ℝ),
      ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ y ∈ O, dist (f n z) (f n y) < ε := by
    intro z hz ε hε
    rw [← coe_mem_rectangleCorners] at hz
    have hne : (z : ℂ) ∉ ({-I, I} : Set ℂ) := fun h' =>
      hz (pair_subset_rectangleCorners h₀ h')
    rcases exists_mem_rectangle_domain (mem_closedBall_zero_iff.1 z.2) hz with
      hd | ⟨b, hb0, hb, hd⟩ | ⟨b, hb, hd⟩
    · exact eventually_dist_lt_of_piece (N := 0) h₁.toIsBoundedPiece hne hd hε
    · obtain ⟨N, hN⟩ := hmid b hb0 hb
      exact eventually_dist_lt_of_piece hN hne hd hε
    · obtain ⟨N, hN⟩ := habove b hb
      exact eventually_dist_lt_of_piece hN hne hd hε
  set V : Set (closedBall (0 : ℂ) 1) := range (rectangleVertex h₀) with hV
  have hVc : IsClosed V := (finite_range _).isClosed
  -- the points of the ends avoid the vertices
  have hstripEnd : ∀ σ τ₁ : ℝ, (σ = 1 ∨ σ = -1) → σ * 0 ≤ τ₁ → σ * h₀ ≤ τ₁ →
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), 0 < t → stripEnd σ τ₁ (s, t) ∉ V := by
    intro σ τ₁ hσ h0 h1 s t ht hmem
    rw [hV, ← coe_mem_rectangleCorners] at hmem
    have hA := stripEnd_notMem hσ h0 s ht
    have hB := stripEnd_notMem hσ h1 s ht
    simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff] at hmem hA hB
    tauto
  have havoid : ∀ c d : ℝ, (c = 0 ∧ d = 0 ∨ c = h₀ ∧ d = δ₀) →
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), t < -τ₀ → vertexEnd c d 0 (s, -t) ∉ V := by
    intro c d hcd s t ht
    have he : vertexEnd c d 0 (s, -t) = vertexEnd c d τ₀ (s, -t - τ₀) := by
      refine Subtype.ext ?_
      simp [vertexEnd]
    rw [he]
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact vertexEnd_notMem hh₀ (Or.inl rfl) hτ0 s (by linarith)
    · exact vertexEnd_notMem hh₀ (Or.inr rfl) hτ₀ s (by linarith)
  -- what the charts give for a limit of a subsequence
  have hlimits : ∀ (φ : ℕ → ℕ) (g : closedBall (0 : ℂ) 1 → X) (F : ℂ → X), StrictMono φ →
      (∀ z : closedBall (0 : ℂ) 1, F z = g z) → ContinuousOn g Vᶜ →
      TendstoLocallyUniformlyOn (fun n => ⇑(f (φ n))) g atTop Vᶜ →
      (∃ q ∈ Q 0, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
        dist (e (cornerForm 1 F z)) (e q) < ε) ∧
      (∃ q ∈ Q 1, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
        dist (e (vertexForm 0 0 F z)) (e q) < ε) ∧
      (∃ q ∈ Q 2, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
        dist (e (vertexForm h₀ δ₀ F z)) (e q) < ε) ∧
      (∃ q ∈ Q 3, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine 1 R,
        dist (e (cornerForm 1 F z)) (e q) < ε) := by
    intro φ g F hφ hF hg hloc
    have hpt : ∀ (D : Set (ℝ × ℝ)), (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → t ≠ 0 ∧ t ≠ h₀) →
        ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto
          (fun n => cornerForm 1 (diskExtension (f (φ n))) p) atTop (𝓝 (cornerForm 1 F p)) := by
      intro D hD p hp
      have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
      set z : closedBall (0 : ℂ) 1 := ⟨discChart 1 (p.1 + p.2 * I),
        mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hre)⟩ with hz
      have hzV : z ∈ Vᶜ := fun hzV => by
        rw [hV, ← coe_mem_rectangleCorners] at hzV
        simp only [hz, discChart, one_mul] at hzV
        exact stripMap_notMem_rectangleCorners hp.2.1
          (fun h0 => hD p.2 (by rw [← h0, Prod.mk.eta]; exact hp.1)) hzV
      have hF' : cornerForm 1 F p = g z := hF z
      rw [hF']
      refine (hloc.tendsto_at hzV).congr fun n => ?_
      show f (φ n) z = diskExtension (f (φ n)) z
      rw [diskExtension, dif_pos z.2]
    have hpu : ∀ c₀ d₀ : ℝ, (c₀ = 0 ∧ d₀ = 0 ∨ c₀ = h₀ ∧ d₀ = δ₀) → ∀ c d : ℕ → ℝ,
        Tendsto c atTop (𝓝 c₀) → Tendsto d atTop (𝓝 d₀) →
        ∀ p ∈ endDomain τ₀ ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto
          (fun n => vertexForm (c n) (d n) (diskExtension (f (φ n))) p) atTop
          (𝓝 (vertexForm c₀ d₀ F p)) := fun c₀ d₀ hcd c d hc hd p hp =>
      tendsto_vertexForm hF hVc hg hloc hc hd (s := ⟨p.1, hp.2.1⟩)
        (havoid c₀ d₀ hcd _ p.2 hp.1)
    refine ⟨h₁.exists_end hφ.tendsto_atTop (hpt _ fun t ht => ?_),
      h₂.exists_end hφ.tendsto_atTop
        (hpu 0 0 (Or.inl ⟨rfl, rfl⟩) _ _ tendsto_const_nhds tendsto_const_nhds),
      h₃.exists_end hφ.tendsto_atTop (hpu h₀ δ₀ (Or.inr ⟨rfl, rfl⟩) _ _
        (hh.comp hφ.tendsto_atTop) (hδ.comp hφ.tendsto_atTop)),
      h₄.exists_end hφ.tendsto_atTop (hpt _ fun t ht => ?_)⟩
    · have ht' : t < 0 := ht.resolve_left (lt_irrefl _)
      exact ⟨ht'.ne, (ht'.trans hh₀).ne⟩
    · have ht' : τ' < t := ht.resolve_left (lt_irrefl _)
      exact ⟨(hτ'0.trans_lt ht').ne', (hτ'.trans_lt ht').ne'⟩
  -- limits extend to the vertices
  have hext : ∀ (φ : ℕ → ℕ) (g : closedBall (0 : ℂ) 1 → X), StrictMono φ → ContinuousOn g Vᶜ →
      TendstoLocallyUniformlyOn (fun n => ⇑(f (φ n))) g atTop Vᶜ →
      ∀ z ∈ V, ∃ y ∈ G, Tendsto g (𝓝[≠] z) (𝓝 y) := by
    intro φ g hφ hg hloc z hz
    set F : ℂ → X := fun w => if hw : w ∈ closedBall (0 : ℂ) 1 then g ⟨w, hw⟩ else g ⟨0, by simp⟩
    have hF : ∀ w : closedBall (0 : ℂ) 1, F w = g w := fun w => dif_pos w.2
    obtain ⟨⟨q₁, hq₁, he₁⟩, ⟨q₂, hq₂, he₂⟩, ⟨q₃, hq₃, he₃⟩, ⟨q₄, hq₄, he₄⟩⟩ :=
      hlimits φ g F hφ hF hg hloc
    obtain ⟨k, rfl⟩ := hz
    fin_cases k
    · exact ⟨q₁, mem_iUnion_of_mem 0 hq₁, tendsto_vertex_of_end 1 (Or.inr rfl) hF hdown
        (by simpa only [Circle.coe_one] using he₁)⟩
    · exact ⟨q₂, mem_iUnion_of_mem 1 hq₂, tendsto_heightPoint_of_vertexEnd hF hdown he₂⟩
    · exact ⟨q₃, mem_iUnion_of_mem 2 hq₃, tendsto_heightPoint_of_vertexEnd hF hdown he₃⟩
    · exact ⟨q₄, mem_iUnion_of_mem 3 hq₄, tendsto_vertex_of_end 1 (Or.inl rfl) hF hdown
        (by simpa only [Circle.coe_one] using he₄)⟩
  -- the subsequence
  have hEC : ∀ k n, En k n a ≤ max A 0 := fun k n => by
    fin_cases k
    exacts [h₁.endEnergy_le n _, h₂.endEnergy_le n _, h₃.endEnergy_le n _, h₄.endEnergy_le n _]
  have hΦlim : ∀ k, Tendsto (fun n => Φ n k) atTop (𝓝 (Φ₀ k)) := fun k => by
    fin_cases k
    exacts [tendsto_const_nhds, tendsto_const_nhds, tendsto_vertexEnd hh hδ τ₀, tendsto_const_nhds]
  have hΦend : ∀ b d : ℝ, ∀ k, ∀ ε > 0, ∃ R, ∀ s t, R ≤ t → dist
      ((![stripEnd (-1) 0, vertexEnd 0 0 τ₀, vertexEnd b d τ₀, stripEnd 1 τ'] :
        Fin 4 → C(Icc (0 : ℝ) 1 × ℝ, closedBall (0 : ℂ) 1)) k (s, t)) (rectangleVertex b k) < ε :=
    fun b d k ε hε => by
      fin_cases k
      exacts [exists_dist_stripEnd_lt (Or.inr rfl) 0 hε, exists_dist_vertexEnd_lt 0 0 τ₀ hε,
        exists_dist_vertexEnd_lt b d τ₀ hε, exists_dist_stripEnd_lt (Or.inl rfl) τ' hε]
  have hΦavoid : ∀ k (s : Icc (0 : ℝ) 1) (t : ℝ), 0 < t → Φ₀ k (s, t) ∉ V := fun k s t ht => by
    fin_cases k
    · exact hstripEnd (-1) 0 (Or.inr rfl) (by simp) (by linarith) s t ht
    · exact vertexEnd_notMem hh₀ (Or.inl rfl) hτ0 s ht
    · exact vertexEnd_notMem hh₀ (Or.inr rfl) hτ₀ s ht
    · exact hstripEnd 1 τ' (Or.inl rfl) (by linarith) (by linarith) s t ht
  obtain ⟨φ, U, hφ, hloc, -, hch⟩ := exists_subseq_moving_ends (finite_range (rectangleVertex h₀))
    (Φ := Φ) (Φlim := Φ₀) (p := fun n k => rectangleVertex (h n) k) hval heq hext
    (fun k => mem_range_self k) hΦlim (fun n k => hΦend (h n) (δ n) k) (hΦend h₀ δ₀) hΦavoid
    ha (C := max A 0) (Line := Line) (E := En) fun k => ⟨hIc k, hEC k⟩
  have hU : ∀ z : closedBall (0 : ℂ) 1, diskExtension U z = U z := fun z => dif_pos z.2
  have hloc' : TendstoLocallyUniformlyOn (fun n => ⇑(f (φ n))) U atTop Vᶜ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hVc.isOpen_compl).2
      fun K hK hKc => hloc K hKc (subset_compl_iff_disjoint_right.1 hK)
  obtain ⟨⟨q₁, hq₁, he₁⟩, ⟨q₂, hq₂, he₂⟩, ⟨q₃, hq₃, he₃⟩, ⟨q₄, hq₄, he₄⟩⟩ :=
    hlimits φ U (diskExtension U) hφ hU U.continuous.continuousOn hloc'
  have hvert : ∀ k, U (rectangleVertex h₀ k) ∈ Q k := fun k => by
    fin_cases k
    · exact (eq_of_end 1 (Or.inr rfl) U hec hinj (by simpa only [Circle.coe_one] using he₁)) ▸ hq₁
    · exact (eq_of_vertexEnd hec hinj U he₂) ▸ hq₂
    · exact (eq_of_vertexEnd hec hinj U he₃) ▸ hq₃
    · exact (eq_of_end 1 (Or.inl rfl) U hec hinj (by simpa only [Circle.coe_one] using he₄)) ▸ hq₄
  have hlimU : ∀ z : closedBall (0 : ℂ) 1, z ∉ V →
      Tendsto (fun n => f (φ n) z) atTop (𝓝 (U z)) := fun z hz => hloc'.tendsto_at hz
  obtain ⟨η, m, T₁, hη, hηeq⟩ := exists_punctureEnd_eq_vertexEnd τ τ₀ (|δ₀| + 1)
  have hδC : ∀ᶠ n in atTop, |δ (φ n)| ≤ |δ₀| + 1 :=
    (hδ.comp hφ.tendsto_atTop).abs.eventually_le_const (lt_add_one _)
  refine ⟨φ, U, C₁, C₂, C₃, C₄, hφ, ?_, hvert, hloc, fun k => ?_⟩
  swap
  -- the chains in the coordinates at the punctures
  · fin_cases k
    · exact show Chain _ (fun n => arcSlice (stripEnd (-1) 0) (f (φ n))) _ _ _ from hch 0
    · refine (hch 1).reparam_seq (η := fun _ => η 0) (c := m) (T₀ := T₁) (A := a)
        (fun ε hε => ?_) (Eventually.of_forall fun n s t ht => ?_)
        (fun w hw => IsEndLine.continuous hw) (Eventually.of_forall fun _ => le_rfl)
      · obtain ⟨R, hR⟩ := hη ε hε
        exact ⟨R, Eventually.of_forall fun _ => hR 0 (by simp; positivity)⟩
      · exact congrArg (f (φ n)) (hηeq 0 0 (by simp; positivity) s t ht)
    · refine (hch 2).reparam_seq (η := fun n => η (δ (φ n))) (c := m) (T₀ := T₁) (A := a)
        (fun ε hε => ?_) (hδC.mono fun n hn s t ht => ?_)
        (fun w hw => IsEndLine.continuous hw) (Eventually.of_forall fun _ => le_rfl)
      · obtain ⟨R, hR⟩ := hη ε hε
        exact ⟨R, hδC.mono fun n hn => hR _ hn⟩
      · exact congrArg (f (φ n)) (hηeq (h (φ n)) _ hn s t ht)
    · exact show Chain _ (fun n => arcSlice (stripEnd 1 τ') (f (φ n))) _ _ _ from hch 3
  -- the limit in the charts
  have hsolU : ∀ {T₀ : Set X} {D : Set (ℝ × ℝ)} {N : ℕ},
      IsBoundedPiece T₀ Ta e D (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
        (fun p => J' (discChart 1 (p.1 + p.2 * I)))
        (fun n => cornerForm 1 (diskExtension (f (n + N)))) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → t ≠ 0 ∧ t ≠ h₀) →
      IsStripSolution T₀ Ta (fun p => J' (discChart 1 (p.1 + p.2 * I))) D
        (cornerForm 1 (diskExtension U)) := by
    intro T₀ D N hp hD
    refine hp.isStripSolution_limit (φ := fun n => φ n - N)
      ((tendsto_sub_atTop_nat N).comp hφ.tendsto_atTop) fun p hpD => ?_
    have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hpD.2.1
    set z : closedBall (0 : ℂ) 1 := ⟨discChart 1 (p.1 + p.2 * I),
      mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hre)⟩ with hz
    have hzV : z ∉ V := fun hzV => by
      rw [hV, ← coe_mem_rectangleCorners] at hzV
      simp only [hz, discChart, one_mul] at hzV
      exact stripMap_notMem_rectangleCorners hpD.2.1
        (fun h0 => hD p.2 (by rw [← h0, Prod.mk.eta]; exact hpD.1)) hzV
    show Tendsto _ atTop (𝓝 (diskExtension U (z : ℂ)))
    rw [hU]
    refine (hlimU z hzV).congr' ((hφ.tendsto_atTop.eventually_ge_atTop N).mono fun n hn => ?_)
    show f (φ n) z = diskExtension (f (φ n - N + N)) z
    rw [Nat.sub_add_cancel hn, diskExtension, dif_pos z.2]
  have hcover : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ rectangleCorners h₀ → ∃ (T₀ : Set X) (D : Set (ℝ × ℝ)),
      ((stripInv z).re, (stripInv z).im) ∈ D ∧
      IsStripSolution T₀ Ta (fun p => J' (discChart 1 (p.1 + p.2 * I))) D
        (cornerForm 1 (diskExtension U)) := by
    intro z hz hv
    rcases exists_mem_rectangle_domain hz hv with hd | ⟨b, hb0, hb, hd⟩ | ⟨b, hb, hd⟩
    · refine ⟨Tb, _, hd, hsolU (N := 0) h₁.toIsBoundedPiece fun t ht => ?_⟩
      have ht' : t < 0 := ht.resolve_left (lt_irrefl _)
      exact ⟨ht'.ne, (ht'.trans hh₀).ne⟩
    · obtain ⟨N, hN⟩ := hmid b hb0 hb
      refine ⟨Tc, _, hd, hsolU hN fun t ht => ?_⟩
      obtain ⟨t0, t1⟩ := ht.resolve_left (lt_irrefl _)
      exact ⟨t0.ne', (t1.trans hb).ne⟩
    · obtain ⟨N, hN⟩ := habove b hb
      refine ⟨Td, _, hd, hsolU hN fun t ht => ?_⟩
      have ht' : b < t := ht.resolve_left (lt_irrefl _)
      exact ⟨((hh₀.trans hb).trans ht').ne', (hb.trans ht').ne'⟩
  exact isHolomorphicRectangle_of_limit hh₀ (hh.comp hφ.tendsto_atTop) hJ'
    ⟨h₁.target.isClosed_one, h₁.target.isClosed_zero, h₂.target.isClosed_zero,
      h₄.target.isClosed_zero⟩ (fun n => hrect (φ n)) hlimU hvert hcover

end FloerAnalysis
