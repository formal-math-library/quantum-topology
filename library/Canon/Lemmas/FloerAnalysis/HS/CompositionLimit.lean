/-
Composition is continuous for convergence with all derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of compositions with all derivatives

Convergence with all derivatives at a point is read as the convergence of the derivatives of the
index and of nearby points together.  By the formula of Faa di Bruno it passes to compositions.
On a locally compact set it is uniform convergence of the derivatives on compact subsets.

## Main results

* `FloerAnalysis.tendsto_iteratedFDerivWithin_comp`: the derivatives of compositions.
* `FloerAnalysis.tendsto_iteratedFDerivWithin_prodMk`,
  `FloerAnalysis.tendsto_iteratedFDerivWithin_sum`: those of pairs and of sums.
* `FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn`,
  `FloerAnalysis.tendstoUniformlyOn_of_tendsto_prod_nhdsWithin`: the two readings.
-/

open Filter Set
open scoped ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}
  {l : Filter ι} {s : Set E} {t : Set F}

/-- When the derivatives of `f i` converge at `x` and those of `g i` at `f₀ x`, those of the
compositions converge at `x`. -/
theorem tendsto_iteratedFDerivWithin_comp (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) (hf₀ : ContDiffOn ℝ ∞ f₀ s)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) t) (hg₀ : ContDiffOn ℝ ∞ g₀ t)
    (hfm : ∀ i, MapsTo (f i) s t) (hf₀m : MapsTo f₀ s t) {x : E} (hx : x ∈ s)
    (hfl : ∀ j, Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (f p.1) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j f₀ s x)))
    (hgl : ∀ j, Tendsto (fun p : ι × F => iteratedFDerivWithin ℝ j (g p.1) t p.2)
      (l ×ˢ 𝓝[t] f₀ x) (𝓝 (iteratedFDerivWithin ℝ j g₀ t (f₀ x)))) (k : ℕ) :
    Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ k (g p.1 ∘ f p.1) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ k (g₀ ∘ f₀) s x)) := by
  have hev : ∀ᶠ p : ι × E in l ×ˢ 𝓝[s] x, p.2 ∈ s :=
    tendsto_snd.eventually eventually_mem_nhdsWithin
  have hval : Tendsto (fun p : ι × E => (p.1, f p.1 p.2)) (l ×ˢ 𝓝[s] x) (l ×ˢ 𝓝[t] f₀ x) := by
    refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2
      ⟨?_, hev.mono fun p hp => hfm p.1 hp⟩)
    have h := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp (hfl 0)
    simpa [Function.comp_def] using h
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [iteratedFDerivWithin_comp (hg₀ _ (hf₀m hx)) (hf₀ _ hx) ht hs hx hf₀m hk]
  refine Tendsto.congr' (f₁ := fun p : ι × E => (ftaylorSeriesWithin ℝ (g p.1) t
      (f p.1 p.2)).taylorComp (ftaylorSeriesWithin ℝ (f p.1) s p.2) k) ?_ ?_
  · filter_upwards [hev] with p hp
    exact (iteratedFDerivWithin_comp (hg p.1 _ (hfm p.1 hp)) (hf p.1 _ hp) ht hs hp
      (hfm p.1) hk).symm
  simp only [FormalMultilinearSeries.taylorComp]
  refine tendsto_finsetSum _ fun c _ => ?_
  exact ((c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear.tendsto
    _).comp (((hgl c.length).comp hval).prodMk_nhds
      (tendsto_pi_nhds.2 fun m => hfl (c.partSize m)))

/-- The derivatives of a single smooth map converge to themselves. -/
theorem tendsto_iteratedFDerivWithin_self (hs : UniqueDiffOn ℝ s) {f₀ : E → F}
    (hf₀ : ContDiffOn ℝ ∞ f₀ s) {x : E} (hx : x ∈ s) (j : ℕ) :
    Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j f₀ s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j f₀ s x)) :=
  ((hf₀.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs) x hx).tendsto.comp
    tendsto_snd

/-- When the derivatives of `f i` and of `g i` converge at `x`, those of the pairs converge. -/
theorem tendsto_iteratedFDerivWithin_prodMk (hs : UniqueDiffOn ℝ s)
    {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) (hf₀ : ContDiffOn ℝ ∞ f₀ s)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s) (hg₀ : ContDiffOn ℝ ∞ g₀ s) {x : E} (hx : x ∈ s) {j : ℕ}
    (hfl : Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (f p.1) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j f₀ s x)))
    (hgl : Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (g p.1) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j g₀ s x))) :
    Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (fun y => (f p.1 y, g p.1 y)) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j (fun y => (f₀ y, g₀ y)) s x)) := by
  have hk : ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [iteratedFDerivWithin_prodMk (hf₀ x hx) (hg₀ x hx) hs hx hk]
  refine (((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).continuous.tendsto
    _).comp (hfl.prodMk_nhds hgl)).congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  exact (iteratedFDerivWithin_prodMk (hf p.1 _ hp) (hg p.1 _ hp) hs hp hk).symm

/-- When the derivatives of finitely many sequences converge at `x`, those of their sums
converge. -/
theorem tendsto_iteratedFDerivWithin_sum (hs : UniqueDiffOn ℝ s) {κ : Type*} (u : Finset κ)
    {f : κ → ι → E → F} {f₀ : κ → E → F} (hf : ∀ k i, ContDiffOn ℝ ∞ (f k i) s)
    (hf₀ : ∀ k, ContDiffOn ℝ ∞ (f₀ k) s) {x : E} (hx : x ∈ s) {j : ℕ}
    (hfl : ∀ k ∈ u, Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (f k p.1) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j (f₀ k) s x))) :
    Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (fun y => ∑ k ∈ u, f k p.1 y) s p.2)
      (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j (fun y => ∑ k ∈ u, f₀ k y) s x)) := by
  have hk : ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [iteratedFDerivWithin_fun_sum_apply hs hx fun k _ => (hf₀ k x hx).of_le hk]
  refine (tendsto_finsetSum u hfl).congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  exact (iteratedFDerivWithin_fun_sum_apply hs hp fun k _ => (hf k p.1 _ hp).of_le hk).symm

variable {Y : Type*} [MetricSpace Y] {F' : ι → E → Y} {f' : E → Y}

omit [NormedSpace ℝ E] in
/-- Uniform convergence on a compact neighbourhood within `s` gives convergence at a point. -/
theorem tendsto_prod_nhdsWithin_of_tendstoUniformlyOn {K : Set E} {x : E} (hK : K ∈ 𝓝[s] x)
    (hc : ContinuousWithinAt f' s x) (h : TendstoUniformlyOn F' f' l K) :
    Tendsto (fun p : ι × E => F' p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f' x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)).prod_mk
    (inter_mem hK (Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)))] with p hp
  obtain ⟨h1, hpK, h2⟩ := hp
  have h3 := h1 p.2 hpK
  have h2' : dist (f' p.2) (f' x) < ε / 2 := h2
  calc dist (F' p.1 p.2) (f' x) ≤ dist (f' p.2) (F' p.1 p.2) + dist (f' p.2) (f' x) :=
        dist_triangle_left _ _ _
    _ < ε := by linarith

omit [NormedSpace ℝ E] in
/-- Convergence at every point of a compact subset of `s` is uniform there. -/
theorem tendstoUniformlyOn_of_tendsto_prod_nhdsWithin {K : Set E} (hK : IsCompact K)
    (hKs : K ⊆ s) (hc : ContinuousOn f' s)
    (h : ∀ x ∈ K, Tendsto (fun p : ι × E => F' p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f' x))) :
    TendstoUniformlyOn F' f' l K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_)
  have hle : l ×ˢ 𝓝[K] x ≤ l ×ˢ 𝓝[s] x :=
    Filter.prod_mono le_rfl (nhdsWithin_mono x hKs)
  have h1 : Tendsto (fun p : ι × E => f' p.2) (l ×ˢ 𝓝[K] x) (𝓝 (f' x)) :=
    ((hc x (hKs hx)).tendsto.comp tendsto_snd).mono_left hle
  exact (h1.prodMk_nhds ((h x hx).mono_left hle)).mono_right (nhds_le_uniformity _)

end FloerAnalysis
