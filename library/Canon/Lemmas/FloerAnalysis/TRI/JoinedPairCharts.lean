/-
Joined chart families along two triangles with a common vertex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart

/-!
# Joined chart families along two triangles

Two triangles `(i, j, l)` and `(i, l, o)` whose top and bottom vertices coincide are sections of
two chart families that coincide beyond a time at the common vertex: both are prescribed there to
be the turn of one chart that flattens the two tori through it.

## Main results

* `FloerAnalysis.IsTriangleData.replace_bottom`: the chart at the lower vertex can be chosen.
* `FloerAnalysis.MultiAnalyticData.exists_joinedPair`: the joined chart families.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- In the data of static coordinates the chart at the lower vertex can be replaced by any chart
there that flattens the two sets of its edges. -/
theorem IsTriangleData.replace_bottom {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {T : Fin 3 → Set X} {vert : Fin 3 → X} {g : ℝ × ℝ → X}
    {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
    {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)} (h : IsTriangleData T vert g e S)
    {c : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hc : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target)
    (hsrc : vert 0 ∈ c.source) (h0 : c (vert 0) = 0) {S₀ : Fin 3 → Submodule ℝ (Fin d → ℂ)}
    (hedge : ∀ a, a ≠ oppositeEdge 0 → ∀ z ∈ c.source, z ∈ T a ↔ c z ∈ S₀ a)
    (hfin : ∀ a, a ≠ oppositeEdge 0 → d ≤ Module.finrank ℝ (S₀ a)) :
    IsTriangleData T vert g (Function.update e 0 c) (Function.update S 0 S₀) where
  continuousOn := h.continuousOn
  contMDiffOn := h.contMDiffOn
  map_zero := h.map_zero
  mem_edge := h.mem_edge
  tendsto_bottom := h.tendsto_bottom
  tendsto_top := h.tendsto_top
  smooth_charts k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hk]; exact h.smooth_charts k
  mem_source k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact hsrc
    · rw [Function.update_of_ne hk]; exact h.mem_source k
  chart_zero k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact h0
    · rw [Function.update_of_ne hk]; exact h.chart_zero k
  flattened := h.flattened
  chart_edge k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self, Function.update_self]; exact hedge
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact h.chart_edge k
  le_finrank k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact hfin
    · rw [Function.update_of_ne hk]; exact h.le_finrank k
  disjoint_corner := by
    rw [Function.update_of_ne (by decide)]; exact h.disjoint_corner

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Joined chart families.**  Two triangles of pieces with a common vertex are sections of
joined chart families of any large time, of at most a quarter of their common radius. -/
theorem exists_joinedPair (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he₁ : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    (he₂ : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve o))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u₁) puncturedTriangle)
    {K₁ : ℝ} (hK₁ : 0 < K₁) (hpc₁ : IsPieceTriangle e x₁ y₁ w K₁ u₁)
    (hu₂ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂)
    (hsm₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u₂) puncturedTriangle)
    {K₂ : ℝ} (hK₂ : 0 < K₂) (hpc₂ : IsPieceTriangle e w y₂ v K₂ u₂) (T : ℝ) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, T ≤ R ∧ IsJoinedPair (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
        x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ₁ ρ (Punctured.rep ξ) u₁ ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ₂ ρ (Punctured.rep ξ) u₂ ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd₁, hS₁, hS₀⟩ := Δ.exists_triangleData hij hjl hil hJp hu₁ hsm₁
  obtain ⟨c', S', hd₂', -, -⟩ := Δ.exists_triangleData hil hlo hio hJp hu₂ hsm₂
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  -- the chart at the lower vertex of the second triangle is the upper one of the first
  have hd₂ := hd₂'.replace_bottom (c := c 2) (hd₁.smooth_charts 2) (hd₁.mem_source 2)
    (hd₁.chart_zero 2) (S₀ := ![S 2 0, S 2 2, S 2 0])
    (fun a ha z hz => by
      fin_cases a
      · exact hd₁.chart_edge 2 0 (by simp [oppositeEdge]) z hz
      · exact hd₁.chart_edge 2 2 (by simp [oppositeEdge]) z hz
      · simp [oppositeEdge] at ha)
    (fun a ha => by
      fin_cases a
      · exact hd₁.le_finrank 2 0 (by simp [oppositeEdge])
      · exact hd₁.le_finrank 2 2 (by simp [oppositeEdge])
      · simp [oppositeEdge] at ha)
  obtain ⟨Ω₁, κ₁, Γ₁, F₁, O₁, R₁, δ₁, ε₁, hF₁, htop⟩ :=
    hd₁.exists_coordinates_top hA (fun s _ => hAinj s)
      (by rw [hS₁]; intro a ha; rw [hA₁]; exact ha) (by rw [hS₀]; exact fun a ha => hA₀ a ha)
  obtain ⟨Ω₂, κ₂, Γ₂, F₂, O₂, R₂, δ₂, ε₂, hF₂, hbot⟩ :=
    hd₂.exists_coordinates_bottom hA (fun s _ => hAinj s)
      (by rw [Function.update_self]; simp only [Matrix.cons_val_zero, hS₁]
          intro a ha; rw [hA₁]; exact ha)
      (by rw [Function.update_self]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hS₀]
          exact fun a ha => hA₀ a ha)
  -- chart families of one radius, time and band
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF₁.exists_chart hd₁
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF₂.exists_chart hd₂
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨S₁, hS₁R, h₁⟩ := h₁ ρ ⟨hρ, min_le_left _ _⟩
  obtain ⟨S₂, hS₂R, h₂⟩ := h₂ ρ ⟨hρ, min_le_right _ _⟩
  set R' := max (max S₁ S₂) T + 1
  have hRlt : S₁ < R' ∧ S₂ < R' ∧ T ≤ R' := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_max_left (max S₁ S₂) T, le_max_right (max S₁ S₂) T, le_max_left S₁ S₂,
        le_max_right S₁ S₂]
  set δ' := min δ₁ δ₂ / 2
  have hδ' : 0 < δ' := half_pos (lt_min hF₁.delta_pos hF₂.delta_pos)
  have hδ₁ : δ' ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ₂ : δ' ≤ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  obtain ⟨Φ₁, Ψ₁, W₁, P₁, hΦ₁, -, hband₁, hΨ₁, hread₁⟩ := h₁ R' hRlt.1 δ' ⟨hδ', hδ₁⟩
  obtain ⟨Φ₂, Ψ₂, W₂, P₂, hΦ₂, -, hband₂, hΨ₂, hread₂⟩ := h₂ R' hRlt.2.1 δ' ⟨hδ', hδ₂⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, ρ, R', hRlt.2.2, ⟨hΦ₁, hΦ₂, ?_⟩,
    exists_smallSection_triangle he₁ hΦ₁ hp' hu₁ hsm₁ hK₁ hpc₁ (by positivity) (by linarith)
      hread₁,
    exists_smallSection_triangle he₂ hΦ₂ hp' hu₂ hsm₂ hK₂ hpc₂ (by positivity) (by linarith)
      hread₂⟩
  intro s t t' v' ht ht'
  have hb₁ : ((s, t) : ℝ × ℝ) ∈ P₁ ↔ s ∈ Ioo (-δ') (1 + δ') :=
    hband₁ (s, t) (show R' < |t| from ht.trans_le (le_abs_self t))
  have hb₂ : ((s, t') : ℝ × ℝ) ∈ P₂ ↔ s ∈ Ioo (-δ') (1 + δ') :=
    hband₂ (s, t') (show R' < |t'| by linarith [neg_le_abs t'])
  refine ⟨by simp [hb₁, hb₂], fun hm => ?_⟩
  have hsI : s ∈ Ioo (-δ') (1 + δ') := hb₁.1 hm.1
  obtain ⟨hW₁, hinv₁⟩ := hΦ₁.left_inv _ hm
  obtain ⟨hW₂, hinv₂⟩ := hΦ₂.left_inv ((s, t'), v') ⟨hb₂.2 hsI, hm.2⟩
  obtain ⟨hO₁, hval₁⟩ := hΨ₁ _ hW₁ (ht.le.trans (le_abs_self t))
  obtain ⟨hO₂, hval₂⟩ := hΨ₂ _ hW₂ (show R' ≤ |t'| by linarith [neg_le_abs t'])
  have hend₁ : ((s, t) : ℝ × ℝ) ∈ triangleEnd Ω₁ R₁ δ₁ ε₁ 2 :=
    ⟨⟨by linarith [hsI.1, hF₁.delta_pos], by linarith [hsI.2, hF₁.delta_pos]⟩,
      show R₁ < t by linarith⟩
  have hend₂ : ((s, t') : ℝ × ℝ) ∈ triangleEnd Ω₂ R₂ δ₂ ε₂ 0 :=
    ⟨⟨by linarith [hsI.1, hF₂.delta_pos], by linarith [hsI.2, hF₂.delta_pos]⟩,
      show t' < -R₂ by linarith⟩
  have hsrc₁ := (hF₁.mem_end 2 _ hend₁ _).1 hO₁
  rw [hF₁.value_end 2 _ hend₁ _ hsrc₁, htop _ (show R₁ ≤ t by linarith)] at hval₁
  have hsrc₂ := (hF₂.mem_end 0 _ hend₂ _).1 hO₂
  rw [hF₂.value_end 0 _ hend₂ _ hsrc₂, hbot _ (show t' ≤ -R₂ by linarith)] at hval₂
  rw [Function.update_self] at hsrc₂ hval₂
  exact (c 2).injOn hsrc₁ hsrc₂ (hAinj s
    ((hval₁.symm.trans hinv₁).trans (hval₂.symm.trans hinv₂).symm))

end MultiAnalyticData

end FloerAnalysis
