/-
A functional applied to a smooth family of arrays gives a smooth function.
-/
import Canon.Lemmas.FieldTheory.BV.Localisation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Functionals applied to smooth families

The definition of a functional asks smooth dependence on parameters in a Euclidean space.  Chart by
chart this gives smooth dependence on parameters in the powers of the manifold.

## Main results

* `BVTheory.exists_global_chart_symm`: near a point, the inverse of a chart is a smooth map
  defined on the whole model space.
* `BVTheory.IsDistribution.contMDiff_apply_family`: smoothness in a Euclidean parameter and a
  point of `M^k` together.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- There is a smooth map from the whole model space that inverts a chart near its centre. -/
theorem exists_global_chart_symm (x₀ : M) :
    ∃ g : EuclideanSpace ℝ (Fin n) → M, ContMDiff (𝓡 n) (𝓡 n) ∞ g ∧
      ∀ᶠ x in 𝓝 x₀, g (extChartAt (𝓡 n) x₀ x) = x := by
  set e := extChartAt (𝓡 n) x₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target x₀) (e x₀)
    (mem_extChartAt_target x₀)
  let b : ContDiffBump (e x₀) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t => e x₀ + b t • (t - e x₀)
  have hmem : ∀ t, h t ∈ e.target := fun t => hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    rcases lt_or_ge ‖t - e x₀‖ R with ht | ht
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt ht
    · rw [b.zero_of_le_dist (by rw [dist_eq_norm]; change R / 2 ≤ _; linarith), zero_mul]
      exact hR
  refine ⟨fun t => e.symm (h t), (contMDiffOn_extChartAt_symm x₀).comp_contMDiff
    (contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))).contMDiff hmem, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x₀,
    (continuousAt_extChartAt (I := 𝓡 n) x₀).eventually b.eventuallyEq_one] with x hx hb
  have : h (e x) = e x := by
    show e x₀ + b (e x) • (e x - e x₀) = e x
    rw [hb, Pi.one_apply, one_smul, add_sub_cancel]
  rw [this, e.left_inv hx]

variable {E : FieldBundle n M} {k l : ℕ} {G : Functional E l}

/-- A functional with compact support applied to a smooth family is smooth at a point, given
linear coordinates on the parameters. -/
theorem IsDistribution.contMDiffAt_apply_family (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {m N : ℕ}
    (e : (EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N))
    (Φ : EuclideanSpace ℝ (Fin m) → (Fin k → M) → Kernel E l)
    (hΦ : ContMDiff (((𝓡 m).prod (powModel n k)).prod (powModel n l))
      𝓘(ℝ, (Fin l → Fin E.size) → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × (Fin l → M) => Φ q.1.1 q.1.2 q.2)
    (t₀ : EuclideanSpace ℝ (Fin m)) (x₀ : Fin k → M) :
    ContMDiffAt ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => G (Φ p.1 p.2)) (t₀, x₀) := by
  choose g hg hinv using fun i => exists_global_chart_symm (n := n) (x₀ i)
  let σ : EuclideanSpace ℝ (Fin N) → Kernel E l :=
    fun τ => Φ (e.symm τ).1 fun i => g i ((e.symm τ).2 i)
  have hσ : ContMDiff ((𝓡 N).prod (powModel n l)) 𝓘(ℝ, (Fin l → Fin E.size) → ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin N) × (Fin l → M) => σ q.1 q.2) := by
    refine hΦ.comp (ContMDiff.prodMk (ContMDiff.prodMk ?_ ?_) contMDiff_snd)
    · exact (contDiff_fst.comp e.symm.contDiff).contMDiff.comp contMDiff_fst
    · exact contMDiff_pow_iff.2 fun i => (hg i).comp
        (((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp
          (contDiff_snd.comp e.symm.contDiff)).contMDiff.comp contMDiff_fst)
  have hsm := (hG.contDiff_family N σ hσ fun _ => ⟨univ, Filter.univ_mem, _, hGc,
    fun _ _ => inter_subset_right⟩).contMDiff
  -- the chart of the parameters
  let c : EuclideanSpace ℝ (Fin m) × (Fin k → M) → EuclideanSpace ℝ (Fin N) :=
    fun p => e (p.1, fun i => extChartAt (𝓡 n) (x₀ i) (p.2 i))
  have hchart : ∀ i, ContMDiffAt ((𝓡 m).prod (powModel n k)) (𝓡 n) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => extChartAt (𝓡 n) (x₀ i) (p.2 i))
      (t₀, x₀) := fun i => by
    have h1 : ContMDiff ((𝓡 m).prod (powModel n k)) (𝓡 n) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => p.2 i :=
      (contMDiff_pow_apply (n := n) i).comp contMDiff_snd
    exact ContMDiffAt.comp (x := (t₀, x₀)) (g := extChartAt (𝓡 n) (x₀ i))
      (contMDiffAt_extChartAt (x := x₀ i)) h1.contMDiffAt
  have hpi : ContMDiffAt ((𝓡 m).prod (powModel n k))
      𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) =>
        fun i => extChartAt (𝓡 n) (x₀ i) (p.2 i)) (t₀, x₀) :=
    contMDiffAt_pi_space.2 hchart
  have hpair : ContMDiffAt ((𝓡 m).prod (powModel n k))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n))) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) =>
        (p.1, fun i => extChartAt (𝓡 n) (x₀ i) (p.2 i))) (t₀, x₀) :=
    contMDiffAt_fst.prodMk_space hpi
  have hc : ContMDiffAt ((𝓡 m).prod (powModel n k)) (𝓡 N) ∞ c (t₀, x₀) :=
    ContMDiffAt.comp (x := (t₀, x₀)) (g := e) e.contDiff.contMDiff.contMDiffAt hpair
  refine (hsm.contMDiffAt.comp _ hc).congr_of_eventuallyEq ?_
  filter_upwards [Filter.eventually_all.2 fun i =>
    (((continuous_apply i).comp continuous_snd).continuousAt
      (x := (t₀, x₀))).eventually (hinv i)] with p hp
  simp only [Function.comp_apply, σ, c, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg G (congrArg (Φ p.1) (funext hp).symm)

/-- **A functional with compact support applied to a smooth family of arrays**, with parameters
in a Euclidean space and in `M^k`, gives a smooth function. -/
theorem IsDistribution.contMDiff_apply_family (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → (Fin k → M) → Kernel E l)
    (hΦ : ContMDiff (((𝓡 m).prod (powModel n k)).prod (powModel n l))
      𝓘(ℝ, (Fin l → Fin E.size) → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × (Fin l → M) => Φ q.1.1 q.1.2 q.2) :
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => G (Φ p.1 p.2)  :=
  fun p => hG.contMDiffAt_apply_family hGc toEuclidean Φ hΦ p.1 p.2

end BVTheory
