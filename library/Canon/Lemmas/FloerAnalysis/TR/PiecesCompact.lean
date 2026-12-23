/-
Compactness of the pieces of the moduli spaces.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.TR.PiecesLimit
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Compactness of the pieces

For paths `J n → J` in the `C^∞` topology and holomorphic disks `u n` of `J n` in the piece of
level `K`, smooth up to the boundary and with locally bounded derivatives of all orders, a
subsequence converges uniformly, and with first derivatives locally uniformly on the strip, to a
holomorphic disk of `J` in the same piece.

## Main results

* `FloerAnalysis.tendsto_chartCoeff_of_tendsto`: convergent paths converge continuously in charts.
* `FloerAnalysis.exists_subseq_pieceDisk`: compactness.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A convergent sequence of almost complex paths converges continuously in every preferred
chart. -/
theorem tendsto_chartCoeff_of_tendsto {J : ℕ → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}
    {J' : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ n, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) (J n))
    (hJ' : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J') (hlim : Tendsto J atTop (𝓝 J'))
    (x : X) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {y : E}
    (hy : y ∈ (chartAt E x).target) :
    Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (pathFamily J p.1) (z, p.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun w => J' w.1) (z, y))) := by
  let P : OnePoint ℕ → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X :=
    fun i => i.elim J' J
  have hP : Continuous P := (OnePoint.continuous_iff_from_nat _).2 hlim
  have hac : ∀ i, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) (P i) := fun i => by
    cases i with
    | infty => exact hJ'
    | coe n => exact hJ n
  have hc := continuousOn_chartCoeff_pathFamily (φ := chartAt E x) hP hac
    (IsManifold.chart_mem_maximalAtlas x) z.2 ((OnePoint.infty : OnePoint ℕ), (z.1, y))
    ⟨mem_univ _, hz.1, hy⟩
  have hf : Tendsto (fun p : ℕ × E => ((p.1 : OnePoint ℕ), (z.1, p.2))) (atTop ×ˢ 𝓝 y)
      (𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (chartAt E x).target)] ((OnePoint.infty : OnePoint ℕ),
          (z.1, y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((OnePoint.tendsto_coe_infty.mono_left
        (by rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop])).comp
            tendsto_fst).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds tendsto_snd)
    · filter_upwards [tendsto_snd.eventually ((chartAt E x).open_target.mem_nhds hy)] with p hp
      exact ⟨mem_univ _, hz.1, hp⟩
  have key : ∀ F : OnePoint ℕ × (ℝ × E) → E →L[ℝ] E,
      ContinuousWithinAt F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (chartAt E x).target))
        ((OnePoint.infty : OnePoint ℕ), (z.1, y)) →
      Tendsto (fun p : ℕ × E => F ((p.1 : OnePoint ℕ), (z.1, p.2))) (atTop ×ˢ 𝓝 y)
        (𝓝 (F ((OnePoint.infty : OnePoint ℕ), (z.1, y)))) := fun F hF => hF.tendsto.comp hf
  exact key _ hc

/-- **Compactness of a piece.** -/
theorem exists_subseq_pieceDisk {T₀ T₁ : Set X} {e : X → W}
    (T : IsStripTarget (E := E) T₀ T₁ e) {x y : X} (hx : x ∈ T₁ ∩ T₀) (hy : y ∈ T₁ ∩ T₀)
    {K : ℝ} (hK : 0 < K) {J : ℕ → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}
    {J' : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ n, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) (J n))
    (hJ' : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J') (hlim : Tendsto J atTop (𝓝 J'))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hW : ∀ n, HeegaardFloer.IsWhitneyDisk T₁ T₀ x y (u n))
    (hhol : ∀ n, HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) (J n) (u n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, E) (u n)) (hu : ∀ n, IsPieceDisk e x y K (u n))
    (hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ r > 0, ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop,
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ ball z r,
        ‖iteratedFDerivWithin ℝ k (fun p => e (stripForm (u n) p))
          (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (v : C(closedBall (0 : ℂ) 1, X)), StrictMono ψ ∧
      Tendsto (fun n => u (ψ n)) atTop (𝓝 v) ∧
      HeegaardFloer.IsWhitneyDisk T₁ T₀ x y v ∧ HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J' v ∧
      IsSmoothUpToBoundary 𝓘(ℝ, E) v ∧ IsPieceDisk e x y K v ∧
      TendstoLocallyUniformlyOn
        (fun n => fderivWithin ℝ (e ∘ stripForm (u (ψ n))) (Icc (0 : ℝ) 1 ×ˢ univ))
        (fderivWithin ℝ (e ∘ stripForm v) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  obtain ⟨ψ, w, hψ, hw, hval, hder⟩ := T.exists_subseq_isStripSolution
    (J := pathFamily J) (J' := fun z => J' z.1) (v := fun n => stripForm (u n))
    (Dn := fun _ => univ) (D := univ)
    (fun x z hz y hy => tendsto_chartCoeff_of_tendsto hJ hJ' hlim x hz hy)
    (fun n => isStripSolution_stripForm (hJ n).1 (hW n) (hhol n) (hsm n)) isOpen_univ convex_univ
    (fun z hz => by
      obtain ⟨r, hr, h⟩ := hbd z hz.2
      exact ⟨r, hr, Eventually.of_forall fun n => subset_univ _, h⟩)
  rw [univ_inter] at hval
  have hd1 : TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ stripForm (u (ψ n))) S)
      (fderivWithin ℝ (fun p => e (w p)) S) atTop S := by
    have h := (hder 1).mono (show S ⊆ univ ∩ S from fun p hp => ⟨trivial, hp⟩)
    let c := continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
    have hc : ∀ (f : ℝ × ℝ → W) p, p ∈ S →
        c (iteratedFDerivWithin ℝ 1 f S p) = fderivWithin ℝ f S p := fun f p hp => by
      ext <;> simp [c, iteratedFDerivWithin_one_apply (hSu p hp)]
    intro U hU p hp
    have hc' : UniformContinuous c := c.isometry.uniformContinuous
    obtain ⟨t, ht, hev⟩ := h _ (hc' hU) p hp
    refine ⟨t ∩ S, inter_mem ht self_mem_nhdsWithin, hev.mono fun n hn q hq => ?_⟩
    have := hn q hq.1
    simp only [mem_preimage] at this
    rw [hc _ q hq.2, hc _ q hq.2] at this
    exact this
  obtain ⟨v, hv, hvlim, hvp, hvw⟩ := exists_pieceDisk_limit T.isClosedEmbedding T.isClosed_one
    T.isClosed_zero hx hy hK (fun n => hW (ψ n)) (fun n => hu (ψ n)) (g := fun p => e (w p))
    hval hd1
  have heq : ∀ z ∈ S, stripForm v z = w z := fun z hz =>
    T.isClosedEmbedding.injective (hvw z hz)
  refine ⟨ψ, v, hψ, hvlim, hv, ?_, ?_, hvp, hd1.congr_right fun z hz => ?_⟩
  · refine isHolomorphicDisk_of_strip hJ'.1 heq (hw.contMDiffOn.mono fun z hz =>
      ⟨trivial, Ioo_subset_Icc_self hz.1, trivial⟩) fun z hz => hw.equation z ⟨trivial, hz⟩
  · exact StripDisc.isSmoothUpToBoundary_of_stripForm
      ((hw.contMDiffOn.congr fun z hz => heq z hz.2).mono fun z hz => ⟨trivial, hz⟩)
  · exact fderivWithin_congr (fun p hp => (hvw p hp).symm) (hvw z hz).symm

end FloerAnalysis
