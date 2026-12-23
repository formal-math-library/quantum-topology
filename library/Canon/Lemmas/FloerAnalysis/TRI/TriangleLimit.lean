/-
The compactness theorem for holomorphic triangles.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.BoundedChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEquicontinuity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleOfCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSubsequence

/-!
# Compactness of holomorphic triangles

A sequence of holomorphic triangles connecting three points, whose three charts are bounded, has
a subsequence that converges on compact subsets of the disc without the vertices to a holomorphic
triangle, possibly connecting other points, and breaks at each vertex into a chain of strips of
the path at that vertex (Ozsváth and Szabó, in the proofs of Theorems 8.12 and 8.16).

## Main results

* `FloerAnalysis.exists_subseq_holomorphic_triangle`: the compactness theorem.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open CornerBreaking

/-- The turn `-i` that brings the incoming end to `-1` is not trivial. -/
theorem coe_circleNegI_ne_one : (circleNegI : ℂ) ≠ 1 := fun h => by
  simpa [circleNegI] using congrArg Complex.re h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Tα Tβ Tγ : Set X} {e : X → W} {T A : ℝ}
  {J : ℕ → ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {P₁ P₂ P₃ : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {x y v : X} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}

/-- **Compactness of holomorphic triangles.** -/
theorem exists_subseq_holomorphic_triangle
    (h₁ : IsBoundedChart Tβ Tα e 1 (-1) lowerDomain T A J J' P₁ u)
    (h₂ : IsBoundedChart Tγ Tβ e circleNegI (-1) cornerDomain T A J J' P₂ u)
    (h₃ : IsBoundedChart Tγ Tα e 1 1 upperDomain T A J J' P₃ u)
    (hJ' : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p),
      J' z p (J' z p w) = -w)
    (hW : ∀ n, IsWhitneyTriangle Tα Tβ Tγ x y v (u n)) :
    ∃ (φ : ℕ → ℕ) (U : C(closedBall (0 : ℂ) 1, X)) (x' y' v' : X) (b : ℝ) (C₁ C₂ C₃ : ℕ → ℝ),
      StrictMono φ ∧ 0 < b ∧ x' ∈ Tα ∩ Tβ ∧ y' ∈ Tβ ∩ Tγ ∧ v' ∈ Tα ∩ Tγ ∧
      IsWhitneyTriangle Tα Tβ Tγ x' y' v' U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension U) (closedBall 0 1 \ triangleVertices) ∧
      (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension U) z I =
        J' z (diskExtension U z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension U) z (1 : ℂ))) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {z | (z : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(u (φ n))) U atTop K) ∧
      Chain (IsEndLine Tβ Tα e P₁ A C₁ (-1)) (fun n => endSlice 1 (-1) (u (φ n))) (fun _ => b)
        (ContinuousMap.const _ x') (ContinuousMap.const _ x) ∧
      Chain (IsEndLine Tγ Tβ e P₂ A C₂ (-1)) (fun n => endSlice circleNegI (-1) (u (φ n)))
        (fun _ => b) (ContinuousMap.const _ y') (ContinuousMap.const _ y) ∧
      Chain (IsEndLine Tγ Tα e P₃ A C₃ 1) (fun n => endSlice 1 1 (u (φ n))) (fun _ => b)
        (ContinuousMap.const _ v') (ContinuousMap.const _ v) := by
  classical
  set b : ℝ := max T 2
  have hb : 0 < b := two_pos.trans_le (le_max_right _ _)
  have hec : Continuous e := h₁.target.isClosedEmbedding.continuous
  have hinj : Function.Injective e := h₁.target.isClosedEmbedding.injective
  have hdown : ∀ ε > 0, ∃ δ > 0, ∀ p q, dist (e p) (e q) < δ → dist p q < ε :=
    fun ε hε => exists_dist_lt_of_dist_image_lt hec hinj hε
  -- the inputs of breaking with common constants
  set G : Set X := Tβ ∩ Tα ∪ Tγ ∩ Tβ ∪ Tγ ∩ Tα
  have hGfin : (ContinuousMap.const (Icc (0 : ℝ) 1) '' G).Finite :=
    ((h₁.target.finite_inter.union h₂.target.finite_inter).union h₃.target.finite_inter).image _
  obtain ⟨C₁, ε₁, κ₁, hI₁⟩ := h₁.exists_input (le_max_left T 2)
  obtain ⟨C₂, ε₂, κ₂, hI₂⟩ := h₂.exists_input (le_max_left T 2)
  obtain ⟨C₃, ε₃, κ₃, hI₃⟩ := h₃.exists_input (le_max_left T 2)
  obtain ⟨ε, hε, hεle, hsep⟩ := exists_separation hGfin
    (lt_min hI₁.pos_radius (lt_min hI₂.pos_radius hI₃.pos_radius))
  have hsep' : ∀ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' G,
      ∀ g' ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' G, dist g g' ≤ ε → g = g' :=
    fun g hg g' hg' h => hsep g hg g' hg' (h.trans (by linarith))
  set κ := min κ₁ (min κ₂ κ₃)
  have hκ : 0 < κ := lt_min hI₁.pos_quantum (lt_min hI₂.pos_quantum hI₃.pos_quantum)
  have hI₁' := (hI₁.enlarge (G' := ContinuousMap.const (Icc (0 : ℝ) 1) '' G)
    (image_mono fun p hp => Or.inl (Or.inl hp)) hε
    (hεle.trans (min_le_left _ _)) hsep').mono hε le_rfl hκ (min_le_left _ _)
  have hI₂' := (hI₂.enlarge (G' := ContinuousMap.const (Icc (0 : ℝ) 1) '' G)
    (image_mono fun p hp => Or.inl (Or.inr hp)) hε
    (hεle.trans ((min_le_right _ _).trans (min_le_left _ _))) hsep').mono hε le_rfl hκ
      ((min_le_right _ _).trans (min_le_left _ _))
  have hI₃' := (hI₃.enlarge (G' := ContinuousMap.const (Icc (0 : ℝ) 1) '' G)
    (image_mono fun p hp => Or.inr hp) hε
    (hεle.trans ((min_le_right _ _).trans (min_le_right _ _))) hsep').mono hε le_rfl hκ
      ((min_le_right _ _).trans (min_le_right _ _))
  -- vertices
  have hv₁ : (endVertex 1 (-1) (Or.inr rfl) : ℂ) = -I := by simp [endVertex]
  have hv₂ : (endVertex circleNegI (-1) (Or.inr rfl) : ℂ) = -1 := by
    simp [endVertex, circleNegI, I_mul_I]
  have hv₃ : (endVertex 1 1 (Or.inl rfl) : ℂ) = I := by simp [endVertex]
  -- equicontinuity from the gradient bounds
  have heq : Equicontinuous fun n (z : {z : closedBall (0 : ℂ) 1 //
      (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)}) => u n z.1 := by
    obtain ⟨B₁, hB₁⟩ := h₁.exists_bounds
    obtain ⟨B₃, hB₃⟩ := h₃.exists_bounds
    simp only [Circle.coe_one] at hB₁ hB₃
    refine equicontinuous_off_vertices hec hinj (fun n p hp => ?_)
      (fun ρ hρ => exists_gradient_bound_away hB₃ hρ) fun ρ hρ => exists_gradient_bound_away hB₁ hρ
    have s₁ := (h₁.solution n).contDiffOn_embedding h₁.target.contMDiff
    have s₃ := (h₃.solution n).contDiffOn_embedding h₃.target.contMDiff
    simp only [Circle.coe_one] at s₁ s₃
    rcases hp.1 with hD | hD
    · refine ((s₃.differentiableOn (by simp)) p ⟨hp.2, hD⟩).mono_of_mem_nhdsWithin ?_
      exact inter_mem (mem_of_superset self_mem_nhdsWithin fun q hq => hq.2)
        (nhdsWithin_le_nhds (isOpen_upperDomain.mem_nhds hD))
    · refine ((s₁.differentiableOn (by simp)) p ⟨hp.2, hD⟩).mono_of_mem_nhdsWithin ?_
      exact inter_mem (mem_of_superset self_mem_nhdsWithin fun q hq => hq.2)
        (nhdsWithin_le_nhds (isOpen_lowerDomain.mem_nhds hD))
  -- the values at the vertices do not depend on the index
  have hval : ∀ (n : ℕ) (z : closedBall (0 : ℂ) 1), (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
      u n z = u 0 z := by
    intro n z hz
    rcases hz with h | h | h
    · rw [(hW n).1 z h, (hW 0).1 z h]
    · rw [(hW n).2.1 z h, (hW 0).2.1 z h]
    · rw [(hW n).2.2.1 z h, (hW 0).2.2.1 z h]
  -- continuous limits extend to the vertices
  have hext : ∀ (φ : ℕ → ℕ) (g : closedBall (0 : ℂ) 1 → X), StrictMono φ →
      ContinuousOn g {z | (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)} →
      TendstoLocallyUniformlyOn (fun n => ⇑(u (φ n))) g atTop
        {z | (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)} →
      ∀ p : closedBall (0 : ℂ) 1, (p : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
        ∃ q ∈ G, Tendsto g (𝓝[≠] p) (𝓝 q) := by
    intro φ g hφ _ hloc p hp
    set f : ℂ → X := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then g ⟨z, hz⟩ else g ⟨0, by simp⟩
    have hf : ∀ z : closedBall (0 : ℂ) 1, f (z : ℂ) = g z := fun z => dif_pos z.2
    have hlim : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
        Tendsto (fun n => u (φ n) z) atTop (𝓝 (f z)) := fun z hz => by
      rw [hf]
      exact hloc.tendsto_at hz
    rcases hp with h | h | h
    · obtain ⟨q, hq, hlimq⟩ := h₁.exists_end hφ hlim
      refine ⟨q, Or.inl (Or.inl hq), ?_⟩
      rw [show p = endVertex 1 (-1) (Or.inr rfl) from Subtype.ext (h.trans hv₁.symm)]
      exact tendsto_vertex_of_end 1 _ hf hdown hlimq
    · obtain ⟨q, hq, hlimq⟩ := h₂.exists_end hφ hlim
      refine ⟨q, Or.inl (Or.inr hq), ?_⟩
      rw [show p = endVertex circleNegI (-1) (Or.inr rfl) from Subtype.ext (h.trans hv₂.symm)]
      exact tendsto_vertex_of_end circleNegI _ hf hdown hlimq
    · obtain ⟨q, hq, hlimq⟩ := h₃.exists_end hφ hlim
      refine ⟨q, Or.inr hq, ?_⟩
      rw [show p = endVertex 1 1 (Or.inl rfl) from Subtype.ext (h.trans hv₃.symm)]
      exact tendsto_vertex_of_end 1 _ hf hdown hlimq
  -- the subsequence
  obtain ⟨φ, U, hφ, hloc, hchain⟩ := exists_subseq_triangle_chains hval heq hext hb (C := max A 0)
    (ε := ε) (κ := κ)
    (Line := fun r σ => if (r : ℂ) = 1 then
        (if σ = 1 then IsEndLine Tγ Tα e P₃ A C₃ 1 else IsEndLine Tβ Tα e P₁ A C₁ (-1))
      else IsEndLine Tγ Tβ e P₂ A C₂ (-1))
    (E := fun r σ n => endEnergy σ (e ∘ cornerForm (r : ℂ) (diskExtension (u n))))
    fun r σ hσ hr => by
      rcases hr with h | ⟨h, rfl⟩
      · obtain rfl : r = 1 := Circle.ext (h.trans Circle.coe_one.symm)
        rcases hσ with rfl | rfl
        · simp only [Circle.coe_one, if_pos]
          exact ⟨hI₃', fun n => h₃.endEnergy_le n b⟩
        · simp only [Circle.coe_one, if_pos, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
          exact ⟨hI₁', fun n => h₁.endEnergy_le n b⟩
      · obtain rfl : r = circleNegI := Circle.ext h
        simp only [if_neg coe_circleNegI_ne_one]
        exact ⟨hI₂', fun n => h₂.endEnergy_le n b⟩
  have hlimU : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (diskExtension U (z : ℂ))) := fun z hz => by
    rw [diskExtension, dif_pos z.2]
    exact (hloc {z} isCompact_singleton (disjoint_singleton_left.2 hz)).tendsto_at rfl
  obtain ⟨x', hx', hendx⟩ := h₁.exists_end hφ hlimU
  obtain ⟨y', hy', hendy⟩ := h₂.exists_end hφ hlimU
  obtain ⟨v', hv', hendv⟩ := h₃.exists_end hφ hlimU
  have hx : U (endVertex 1 (-1) (Or.inr rfl)) = x' := eq_of_end 1 _ U hec hinj hendx
  have hy : U (endVertex circleNegI (-1) (Or.inr rfl)) = y' :=
    eq_of_end circleNegI _ U hec hinj hendy
  have hv : U (endVertex 1 1 (Or.inl rfl)) = v' := eq_of_end 1 _ U hec hinj hendv
  have hUv : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ) = -I → U z = x') ∧ ((z : ℂ) = -1 → U z = y') ∧
      ((z : ℂ) = I → U z = v') := fun z =>
    ⟨fun h => hx ▸ congrArg U (Subtype.ext (h.trans hv₁.symm)),
      fun h => hy ▸ congrArg U (Subtype.ext (h.trans hv₂.symm)),
      fun h => hv ▸ congrArg U (Subtype.ext (h.trans hv₃.symm))⟩
  -- the edges
  have hedge : ∀ (R : Set X), IsClosed R → ∀ z : closedBall (0 : ℂ) 1,
      (∀ n, u n z ∈ R) → ((z : ℂ) = -I → x' ∈ R) → ((z : ℂ) = -1 → y' ∈ R) →
      ((z : ℂ) = I → v' ∈ R) → U z ∈ R := by
    intro R hR z hun h1 h2 h3
    by_cases hz : (z : ℂ) ∈ triangleVertices
    · rcases hz with h | h | h
      · rw [(hUv z).1 h]; exact h1 h
      · rw [(hUv z).2.1 h]; exact h2 h
      · rw [(hUv z).2.2 h]; exact h3 h
    · have h := hlimU z hz
      rw [diskExtension, dif_pos z.2] at h
      exact hR.mem_of_tendsto h (Eventually.of_forall fun n => hun _)
  have hWU : IsWhitneyTriangle Tα Tβ Tγ x' y' v' U := by
    refine ⟨fun z => (hUv z).1, fun z => (hUv z).2.1, fun z => (hUv z).2.2,
      fun z hn hre => hedge _ h₁.target.isClosed_one z (fun n => (hW n).2.2.2.1 z hn hre)
        (fun _ => hx'.2) (fun h => ?_) fun _ => hv'.2,
      fun z hn hre him => hedge _ h₁.target.isClosed_zero z (fun n => (hW n).2.2.2.2.1 z hn hre him)
        (fun _ => hx'.1) (fun _ => hy'.2) fun h => ?_,
      fun z hn hre him => hedge _ h₃.target.isClosed_zero z (fun n => (hW n).2.2.2.2.2 z hn hre him)
        (fun h => ?_) (fun _ => hy'.1) fun _ => hv'.1⟩
    · rw [h] at hre; simp at hre; linarith
    · rw [h] at him; simp at him; linarith
    · rw [h] at him; simp at him; linarith
  have hsol₁ := h₁.isStripSolution_limit hφ hlimU
  have hsol₃ := h₃.isStripSolution_limit hφ hlimU
  simp only [Circle.coe_one] at hsol₁ hsol₃
  obtain ⟨-, hch₁⟩ := hchain 1 (-1) (Or.inr rfl) (Or.inl Circle.coe_one)
  obtain ⟨-, hch₂⟩ := hchain circleNegI (-1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨-, hch₃⟩ := hchain 1 1 (Or.inl rfl) (Or.inl Circle.coe_one)
  rw [hx, (hW 0).1 _ hv₁] at hch₁
  rw [hy, (hW 0).2.1 _ hv₂] at hch₂
  rw [hv, (hW 0).2.2.1 _ hv₃] at hch₃
  simp only [Circle.coe_one, if_pos, if_neg (by norm_num : (-1 : ℝ) ≠ 1)] at hch₁
  simp only [if_neg coe_circleNegI_ne_one] at hch₂
  simp only [Circle.coe_one, if_pos] at hch₃
  exact ⟨φ, U, x', y', v', b, C₁, C₂, C₃, hφ, hb, ⟨hx'.2, hx'.1⟩, ⟨hy'.2, hy'.1⟩,
    ⟨hv'.2, hv'.1⟩, hWU, contMDiffOn_of_cornerForm hsol₃ hsol₁,
    fun z hz => mfderiv_I_eq_of_cornerForm hJ' hsol₃ hz, hloc, hch₁, hch₂, hch₃⟩

end FloerAnalysis
