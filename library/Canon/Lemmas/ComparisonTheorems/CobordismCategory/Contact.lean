import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Families of embeddings whose members touch a plane

In a continuous family of embeddings of a compact manifold all derivatives are continuous.  So the
curves `y = u n (t)` do not tend to the line `y = 0` if at some time their derivatives of order less
than `k` vanish and the one of order `k` is a constant that is not zero.

## Main results

* `ComparisonTheorems.CobordismCategory.iteratedFDerivWithin_comp_of_order`: the first derivative of a
  composite that does not vanish.
* `ComparisonTheorems.CobordismCategory.exists_critical`
-/

open CobordismProgram.Topological Filter Manifold Set
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- If a partition of `k` elements has `k` parts, all of them have one element. -/
theorem partSize_eq_one {k : ℕ} (c : OrderedFinpartition k) (h : c.length = k) (i : Fin c.length) :
    c.partSize i = 1 := by
  have h₁ : ∑ m, c.partSize m = ∑ _m : Fin c.length, 1 := by
    have := c.sum_sigma_eq_sum fun _ ↦ 1
    simpa [h] using this
  exact ((Finset.sum_eq_sum_iff_of_le fun m _ ↦ c.partSize_pos m).1 h₁.symm i
    (Finset.mem_univ i)).symm

/-- The number of partitions of `k` elements into `k` parts, in Faà di Bruno's formula. -/
def atomicCard (k : ℕ) : ℕ :=
  (Finset.univ.filter fun c : OrderedFinpartition k ↦ c.length = k).card

/-- There is such a partition: the one into single elements. -/
theorem atomicCard_ne_zero (k : ℕ) : atomicCard k ≠ 0 :=
  Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ (.atomic k), rfl⟩)

/-- The derivative of order `k` of a composite `u ∘ τ` where the derivatives of `u` of lower order
vanish. -/
theorem iteratedFDerivWithin_comp_of_order {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set F} (hT : UniqueDiffOn ℝ T) {τ : F → ℝ} (hτ : ContDiffOn ℝ ∞ τ T) {x : F} (hx : x ∈ T)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {k : ℕ} (hk : ∀ i < k, iteratedDeriv i u (τ x) = 0) (e : F) :
    iteratedFDerivWithin ℝ k (u ∘ τ) T x (fun _ ↦ e) = atomicCard k *
      (iteratedDeriv k u (τ x) * iteratedFDerivWithin ℝ 1 τ T x (fun _ ↦ e) ^ k) := by
  rw [iteratedFDerivWithin_comp (n := ∞) hu.contDiffAt.contDiffWithinAt (hτ x hx) uniqueDiffOn_univ
    hT hx (mapsTo_univ _ _) (mod_cast le_top)]
  change (∑ c : OrderedFinpartition k, FormalMultilinearSeries.compAlongOrderedFinpartition
    (ftaylorSeriesWithin ℝ u univ (τ x)) (ftaylorSeriesWithin ℝ τ T x) c) (fun _ ↦ e) = _
  rw [_root_.sum_apply, atomicCard, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  change iteratedFDerivWithin ℝ c.length u univ (τ x) _ = _
  rw [iteratedFDerivWithin_univ, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  split_ifs with h
  · have h₁ {m n : ℕ} (hmn : m = n) : iteratedFDerivWithin ℝ m τ T x (fun _ ↦ e) =
        iteratedFDerivWithin ℝ n τ T x fun _ ↦ e := by rw [hmn]
    have h₂ (i : Fin c.length) : c.applyOrderedFinpartition
        (fun m ↦ ftaylorSeriesWithin ℝ τ T x (c.partSize m)) (fun _ ↦ e) i =
          iteratedFDerivWithin ℝ 1 τ T x fun _ ↦ e := h₁ (partSize_eq_one c h i)
    rw [Finset.prod_congr rfl fun i _ ↦ h₂ i, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      h, smul_eq_mul, mul_comm]
  · rw [hk _ (c.length_le.lt_of_ne h), smul_zero]

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {Q : Type*}
  [TopologicalSpace Q]

/-- The derivatives of the coordinates of a continuous family of embeddings, read in a chart. -/
theorem continuous_iteratedFDerivWithin_coordinate {j : Q → Emb E I M} (hj : Continuous j)
    (L : E →L[ℝ] ℝ) (x : M) (k : ℕ) (e : F) :
    Continuous fun p : Q × (extChartAt I x).target ↦ iteratedFDerivWithin ℝ k
      (fun y ↦ L ((j p.1).1 ((extChartAt I x).symm y))) (extChartAt I x).target p.2 fun _ ↦ e := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ F) ℝ fun _ ↦ e).continuous.comp
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ F) E ℝ L).continuous.comp
      (continuous_emb_iff.1 hj x k))
  exact h.congr fun p ↦ (DFunLike.congr_fun (L.iteratedFDerivWithin_comp_left
    ((contMDiffOn_iff_contDiffOn.1 ((j p.1).1.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x))) p.2 p.2.2) (uniqueDiffOn_extChartAt_target x) p.2.2
        (mod_cast le_top)) fun _ ↦ e).symm

/-- Let some members of a continuous family of embeddings lie in graphs `L' = u n (L)` over a
coordinate `L`, where the first derivative of `u n` at `a` that does not vanish is the one of order
`k`, equal to `c`, and let them tend to an embedding with `L' = 0`. If they all meet `L = a`, then
`L` has a critical point in the limit. -/
theorem exists_critical [CompactSpace M] {j : Q → Emb E I M} (hj : Continuous j) {L L' : E →L[ℝ] ℝ}
    {u : ℕ → ℝ → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a c : ℝ} {k : ℕ} (hk : k ≠ 0) (hc : c ≠ 0)
    (h₀ : ∀ n, ∀ i < k, iteratedDeriv i (u n) a = 0) (h₁ : ∀ n, iteratedDeriv k (u n) a = c)
    {𝓕 : Ultrafilter Q} {q₀ : Q} (h𝓕 : ↑𝓕 ≤ 𝓝 q₀) {ν : Q → ℕ}
    (h : ∀ᶠ q in 𝓕, (∀ m, L' ((j q).1 m) = u (ν q) (L ((j q).1 m))) ∧ ∃ m, L ((j q).1 m) = a)
    (h' : ∀ m, L' ((j q₀).1 m) = 0) :
    ∃ m, ∀ v, mfderiv I 𝓘(ℝ, ℝ) (fun m ↦ L ((j q₀).1 m)) m v = 0 := by
  have : ∃ m : Q → M, ∀ᶠ q in 𝓕, L ((j q).1 (m q)) = a := by
    obtain ⟨q, -, m, -⟩ := h.exists
    classical
    refine ⟨fun q ↦ if h : ∃ m, L ((j q).1 m) = a then h.choose else m, ?_⟩
    filter_upwards [h] with q hq
    rw [dif_pos hq.2]
    exact hq.2.choose_spec
  obtain ⟨m, hm⟩ := this
  obtain ⟨m₀, -, hm₀⟩ := isCompact_univ.ultrafilter_le_nhds (𝓕.map m) (by simp)
  refine ⟨m₀, fun v ↦ ?_⟩
  set T := (extChartAt I m₀).target
  set x₀ := extChartAt I m₀ m₀
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target m₀
  have hx₀ : x₀ ∈ T := mem_extChartAt_target m₀
  classical
  let X : Q → T := fun q ↦ if h : m q ∈ (extChartAt I m₀).source then
    ⟨extChartAt I m₀ (m q), (extChartAt I m₀).map_source h⟩ else ⟨x₀, hx₀⟩
  have hs : ∀ᶠ q in 𝓕, m q ∈ (extChartAt I m₀).source :=
    hm₀ (extChartAt_source_mem_nhds (I := I) m₀)
  have hX' : ∀ᶠ q in 𝓕, (X q : F) = extChartAt I m₀ (m q) :=
    hs.mono fun q hq ↦ congrArg Subtype.val (dif_pos hq)
  have hX : Tendsto (fun q ↦ (q, X q)) 𝓕 (𝓝 (q₀, ⟨x₀, hx₀⟩)) := by
    refine Tendsto.prodMk_nhds h𝓕 (tendsto_subtype_rng.2 ?_)
    exact ((continuousAt_extChartAt (I := I) m₀).tendsto.comp
      (show Tendsto m 𝓕 (𝓝 m₀) from hm₀)).congr' (hX'.mono fun q hq ↦ hq.symm)
  have hD (L : E →L[ℝ] ℝ) (i : ℕ) :=
    ((continuous_iteratedFDerivWithin_coordinate hj L m₀ i v).tendsto (q₀, ⟨x₀, hx₀⟩)).comp hX
  have h₂ : Tendsto (fun q ↦ (atomicCard k : ℝ) * (c * (iteratedFDerivWithin ℝ 1
      (fun y ↦ L ((j q).1 ((extChartAt I m₀).symm y))) T (X q) fun _ ↦ v) ^ k)) 𝓕 (𝓝 0) := by
    refine ((hD L' k).congr' ?_).trans_eq ?_
    · filter_upwards [h, hm, hs, hX'] with q hq hqm hqs hqX
      have ha : L ((j q).1 ((extChartAt I m₀).symm (X q))) = a := by
        rw [hqX, (extChartAt I m₀).left_inv hqs, hqm]
      have hτ : ContDiffOn ℝ ∞ (fun y ↦ L ((j q).1 ((extChartAt I m₀).symm y))) T :=
        L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
          ((j q).1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)))
      have := iteratedFDerivWithin_comp_of_order hT hτ (X q).2 (hu (ν q)) (k := k)
        (fun i hi ↦ (congrArg _ ha).trans (h₀ _ i hi)) v
      rw [ha, h₁] at this
      refine (congrArg (fun f : F → ℝ ↦ iteratedFDerivWithin ℝ k f T (X q) fun _ ↦ v) ?_).trans this
      exact funext fun y ↦ hq.1 _
    · simp only [h', iteratedFDerivWithin_fun_zero]
      rfl
  have h₃ := tendsto_nhds_unique h₂ ((((hD L 1).pow k).const_mul c).const_mul (atomicCard k : ℝ))
  have h₄ : iteratedFDerivWithin ℝ 1 (fun y ↦ L ((j q₀).1 ((extChartAt I m₀).symm y))) T x₀
      (fun _ ↦ v) = 0 :=
    (pow_eq_zero_iff hk).1 ((mul_eq_zero.1 ((mul_eq_zero.1 h₃.symm).resolve_left
      (Nat.cast_ne_zero.2 (atomicCard_ne_zero k)))).resolve_left hc)
  have h₅ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun m ↦ L ((j q₀).1 m)) m₀ :=
    (L.contMDiff.comp (j q₀).1.contMDiff).mdifferentiable (n := ∞) (by simp) m₀
  have h₆ : ContDiffOn ℝ ∞ (fun y ↦ L ((j q₀).1 ((extChartAt I m₀).symm y))) T :=
    L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((j q₀).1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)))
  rw [h₅.mfderiv]
  exact (DFunLike.congr_fun (fderivWithin_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin m₀) I.uniqueDiffWithinAt_image
      (h₆.differentiableOn (by simp) x₀ hx₀)) v).trans
    ((iteratedFDerivWithin_one_apply (hT x₀ hx₀) fun _ ↦ v).symm.trans h₄)

end ComparisonTheorems.CobordismCategory
