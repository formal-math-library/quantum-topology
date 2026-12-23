/-
The pieces as a sequentially compact family over a set of paths of structures.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Estimates
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TR.PiecesCompact

/-!
# The pieces as a compact family

Over a set of almost complex paths for which the two boundary sets are totally real, the discs in
the piece of level `K`, between any two common points of the sets, form a sequentially compact
family: the gradient bound gives bounds on all derivatives and these give a convergent
subsequence.

## Main definitions and results

* `FloerAnalysis.pieceSet`: the discs of a path in a piece, over all pairs of ends.
* `FloerAnalysis.isSeqCompactFamily_pieceSet`: compactness over the parameters.
* `FloerAnalysis.exists_mem_pieceSet`: every non-constant regular disc is in a piece.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The discs of the path `J` between common points of `T₁` and `T₀`, smooth up to the boundary,
in the piece of level `K`. -/
def pieceSet (T₁ T₀ : Set X) (e : X → W) (K : ℝ)
    (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) : Set C(closedBall (0 : ℂ) 1, X) :=
  {u | ∃ x ∈ T₁ ∩ T₀, ∃ y ∈ T₁ ∩ T₀, HeegaardFloer.IsWhitneyDisk T₁ T₀ x y u ∧
    HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J u ∧ IsSmoothUpToBoundary 𝓘(ℝ, E) u ∧
    IsPieceDisk e x y K u}

omit [FiniteDimensional ℝ E] in
/-- A non-constant disc that is smooth up to the boundary and converges exponentially at its
ends is in a piece of natural level. -/
theorem exists_mem_pieceSet {T₀ T₁ : Set X} {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hinj : Function.Injective e) {x y : X} (hx : x ∈ T₁ ∩ T₀) (hy : y ∈ T₁ ∩ T₀)
    {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hW : HeegaardFloer.IsWhitneyDisk T₁ T₀ x y u)
    (hhol : HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, E) u) (hends : HasExponentialEnds 𝓘(ℝ, E) u x y)
    (hne : ∃ z z', u z ≠ u z') : ∃ k : ℕ, u ∈ pieceSet T₁ T₀ e (k + 1) J := by
  have hne' : ∃ w, u w ≠ x := by
    obtain ⟨z, z', h⟩ := hne
    by_cases hz : u z = x
    · exact ⟨z', fun h' => h (hz.trans h'.symm)⟩
    · exact ⟨z, hz⟩
  have hs := (isStripSolution_stripForm hJ.1 hW hhol hsm).contMDiffOn
  rw [univ_inter] at hs
  obtain ⟨K, hK, hu⟩ := exists_isPieceDisk he hinj hs hends hne'
  exact ⟨⌈K⌉₊, x, hx, y, hy, hW, hhol, hsm,
    hu.mono hK ((Nat.le_ceil K).trans (le_add_of_nonneg_right zero_le_one))⟩

variable [FiniteDimensional ℝ W]

/-- **The pieces form a compact family** over almost complex paths for which the boundary sets
are totally real. -/
theorem isSeqCompactFamily_pieceSet [CompactSpace X] {T₀ T₁ : Set X} {e : X → W}
    (T : IsStripTarget (E := E) T₀ T₁ e) {𝒥 : Set (HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X)}
    (hac : ∀ J ∈ 𝒥, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    (h₀ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T₀ →
      ∀ J ∈ 𝒥, ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (fun z => J z.1) ((0, 0), y) v ∈ L → v = 0)
    (h₁ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T₁ →
      ∀ J ∈ 𝒥, ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (fun z => J z.1) ((1, 0), y) v ∈ L → v = 0)
    {K : ℝ} (hK : 0 < K) :
    TR.IsSeqCompactFamily fun J : 𝒥 =>
      pieceSet T₁ T₀ e K (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) := by
  intro J J' hlim u hu
  choose x hx y hy hW hhol hsm hp using hu
  have : Finite (↥(T₁ ∩ T₀)) := (inter_comm T₁ T₀ ▸ T.finite_inter :).to_subtype
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ q : ↥(T₁ ∩ T₀) × ↥(T₁ ∩ T₀),
      ∃ᶠ n in atTop, x n = q.1 ∧ y n = q.2 := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    exact hn (⟨x n, hx n⟩, ⟨y n, hy n⟩) ⟨rfl, rfl⟩
  obtain ⟨σ, hσ, hσab⟩ := extraction_of_frequently_atTop hab
  set P : OnePoint ℕ → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X :=
    fun i => i.elim (J' : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) fun n => (J (σ n)).1 with hP
  have hlim' : Tendsto (fun n => (J (σ n)).1) atTop (𝓝 J'.1) :=
    (tendsto_subtype_rng.1 hlim).comp hσ.tendsto_atTop
  have hPc : Continuous P := (OnePoint.continuous_iff_from_nat _).2 hlim'
  have hPmem : ∀ i, P i ∈ 𝒥 := fun i => by
    cases i with
    | infty => exact J'.2
    | coe n => exact (J (σ n)).2
  have hfam : IsStructureFamily T₀ T₁ (pathFamily P) :=
    isStructureFamily_pathFamily hPc (fun i => hac _ (hPmem i))
      (fun φ L hφ i => h₀ φ L hφ _ (hPmem i)) fun φ L hφ i => h₁ φ L hφ _ (hPmem i)
  have hfam' : IsStructureFamily T₀ T₁ (pathFamily fun n => (J (σ n)).1) :=
    ⟨fun n => hfam.sq_apply (n : OnePoint ℕ),
      fun φ hφ y r hr hsub => ⟨fun n => (hfam.bounded φ hφ y r hr hsub).1 (n : OnePoint ℕ),
        fun k hk => ((hfam.bounded φ hφ y r hr hsub).2 k hk).imp
          fun C hC n => hC (n : OnePoint ℕ)⟩,
      fun φ L hφ M hM hMc => (hfam.totallyReal_zero φ L hφ M hM hMc).imp
        fun c hc n => hc (n : OnePoint ℕ),
      fun φ L hφ M hM hMc => (hfam.totallyReal_one φ L hφ M hM hMc).imp
        fun c hc n => hc (n : OnePoint ℕ)⟩
  have hW' : ∀ n, HeegaardFloer.IsWhitneyDisk T₁ T₀ (a : X) b (u (σ n)) := fun n =>
    (hσab n).1 ▸ (hσab n).2 ▸ hW (σ n)
  have hp' : ∀ n, IsPieceDisk e (a : X) b K (u (σ n)) := fun n =>
    (hσab n).1 ▸ (hσab n).2 ▸ hp (σ n)
  have hsol : ∀ n, IsStripSolution T₀ T₁ (pathFamily (fun n => (J (σ n)).1) n) univ
      (stripForm (u (σ n))) := fun n =>
    isStripSolution_stripForm (hac _ (J (σ n)).2).1 (hW' n) (hhol _) (hsm _)
  have hbd : ∀ k : ℕ, ∃ C, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ k (e ∘ stripForm (u (σ n))) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C :=
    exists_deriv_bound_of_gradient_bound T hfam' hsol isCompact_univ (fun _ _ _ => mem_univ _)
      (G := K) fun n z hz => ((hp' n).norm_fderiv_le z hz).trans
        (mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hK.le)))
  obtain ⟨ψ, v, hψ, hv, hvW, hvh, hvs, hvp, -⟩ := exists_subseq_pieceDisk T a.2 b.2 hK
    (J := fun n => (J (σ n)).1) (fun n => hac _ (J (σ n)).2) (hac _ J'.2) hlim' hW'
    (fun n => hhol (σ n)) (fun n => hsm (σ n)) hp'
    fun z hz => ⟨1, one_pos, fun k => (hbd k).imp fun C hC => Eventually.of_forall
      fun n p hp => hC n p hp.1⟩
  exact ⟨σ ∘ ψ, v, hσ.comp hψ, ⟨a, a.2, b, b.2, hvW, hvh, hvs, hvp⟩, hv⟩

end FloerAnalysis
