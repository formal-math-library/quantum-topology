import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Pushing the points of a manifold along a chart

## Main result

* `AdditionalLemmas.NormalDiscs.exists_push`: a smooth family of self-maps of a compact manifold with
  boundary that adds small multiples of given vectors to the coordinates in a chart.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.NormalDiscs

/-- A smooth self-map of a vector space that is the identity near zero and has small values. -/
theorem exists_contDiff_eq_self_near_zero (P : Type*) [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : P → P, ContDiff ℝ ∞ θ ∧ (∀ᶠ c in 𝓝 0, θ c = c) ∧ ∀ c, ‖θ c‖ < δ := by
  let χ : ContDiffBump (0 : P) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  refine ⟨fun c => χ c • c, χ.contDiff.smul contDiff_id, ?_, fun c => ?_⟩
  · filter_upwards [χ.eventuallyEq_one] with c hc
    rw [hc, Pi.one_apply, one_smul]
  · by_cases hc : ‖c‖ < δ / 2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      calc χ c * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg c)
        _ < δ := by rw [one_mul]; linarith
    · show ‖χ c • c‖ < δ
      rwa [χ.zero_of_le_dist (by simpa using not_lt.1 hc), zero_smul, norm_zero]

variable {n : ℕ} [NeZero n] {W P : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [CompactSpace W] [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Pushing the points of a manifold along a chart.**  The points move by `ρ x • L c`, for small
`c`, where `L c` is parallel to the boundary. -/
theorem exists_push {φ : OpenPartialHomeomorph W (EuclideanHalfSpace n)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ W) {ρ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ ρ) (hρφ : tsupport ρ ⊆ φ.source)
    {L : P →L[ℝ] EuclideanSpace ℝ (Fin n)} (hL : ∀ c, L c 0 = 0) :
    ∃ F : W × P → W, ContMDiff ((𝓡∂ n).prod 𝓘(ℝ, P)) (𝓡∂ n) ∞ F ∧ (∀ x, F (x, 0) = x) ∧
      (∀ x ∉ tsupport ρ, ∀ c, F (x, c) = x) ∧
        ∀ᶠ c in 𝓝 0, ∀ x ∈ φ.source, F (x, c) ∈ φ.source ∧
          (φ (F (x, c))).1 = (φ x).1 + ρ x • L c := by
  classical
  let w : W × P → EuclideanHalfSpace n := fun p => (𝓡∂ n).symm ((φ p.1).1 + ρ p.1 • L p.2)
  have hw0 : ∀ x c, ρ x = 0 ∨ c = 0 → w (x, c) = φ x := by
    rintro x c h
    have h' : ρ x • L c = 0 := by rcases h with h | rfl <;> simp [*]
    show (𝓡∂ n).symm ((φ x).1 + ρ x • L c) = φ x
    rw [h', add_zero]
    exact (𝓡∂ n).left_inv _
  -- short pushes stay in the chart
  have hsmall : ∀ᶠ c in 𝓝 (0 : P), ∀ x ∈ tsupport ρ, w (x, c) ∈ φ.target := by
    refine (isClosed_tsupport ρ).isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have hφx := φ.continuousAt (hρφ hx)
    have hc : ContinuousAt (fun p : P × W => w (p.2, p.1)) (0, x) := by
      refine (𝓡∂ n).continuous_symm.continuousAt.comp ?_
      refine (continuous_subtype_val.continuousAt.comp (hφx.comp continuousAt_snd)).add ?_
      exact (hρ.continuous.comp continuous_snd).continuousAt.smul
        (L.continuous.comp continuous_fst).continuousAt
    refine hc.eventually (φ.open_target.mem_nhds ?_)
    show w (x, 0) ∈ φ.target
    rw [hw0 x 0 (.inr rfl)]
    exact φ.map_source (hρφ hx)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  obtain ⟨θ, hθ, hθ0, hθδ⟩ := exists_contDiff_eq_self_near_zero P hδ
  have hwt : ∀ x ∈ φ.source, ∀ c, w (x, θ c) ∈ φ.target := by
    intro x hx c
    by_cases hxρ : x ∈ tsupport ρ
    · exact hδ' _ (mem_ball_zero_iff.2 (hθδ c)) x hxρ
    · rw [hw0 x _ (.inl (image_eq_zero_of_notMem_tsupport hxρ))]
      exact φ.map_source hx
  have hwv : ∀ x c, (w (x, c)).1 = (φ x).1 + ρ x • L c := by
    intro x c
    refine (𝓡∂ n).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ ((φ x).1 + ρ x • L c) 0
    rw [PiLp.add_apply, PiLp.smul_apply, hL, smul_zero, add_zero]
    exact (φ x).2
  let F : W × P → W := fun p => if p.1 ∈ φ.source then φ.symm (w (p.1, θ p.2)) else p.1
  have hFs : ∀ x ∈ φ.source, ∀ c, F (x, c) = φ.symm (w (x, θ c)) := fun x hx c => if_pos hx
  have hFρ : ∀ x ∉ tsupport ρ, ∀ c, F (x, c) = x := by
    intro x hx c
    by_cases hxs : x ∈ φ.source
    · rw [hFs x hxs, hw0 x _ (.inl (image_eq_zero_of_notMem_tsupport hx)), φ.left_inv hxs]
    · exact if_neg hxs
  refine ⟨F, fun p => ?_, fun x => ?_, hFρ, ?_⟩
  · by_cases hp : p.1 ∈ φ.source
    · have h1 : ContMDiffOn ((𝓡∂ n).prod 𝓘(ℝ, P)) (𝓡∂ n) ∞ (fun p : W × P => w (p.1, θ p.2))
          (φ.source ×ˢ univ) := by
        refine (𝓡∂ n).contMDiffOn_symm.comp (t := range (𝓡∂ n)) ?_ ?_
        · have e1 : ContMDiffOn ((𝓡∂ n).prod 𝓘(ℝ, P)) (𝓡 n) ∞ (fun p : W × P => (φ p.1).1)
              (φ.source ×ˢ univ) :=
            ((𝓡∂ n).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hφ)).comp
              contMDiffOn_fst fun p hp => hp.1
          have e2 : ContMDiff ((𝓡∂ n).prod 𝓘(ℝ, P)) (𝓡 n) ∞ fun p : W × P => ρ p.1 • L (θ p.2) :=
            (hρ.comp contMDiff_fst).smul ((L.contDiff.comp hθ).contMDiff.comp contMDiff_snd)
          exact e1.add e2.contMDiffOn
        · rintro p -
          rw [range_modelWithCornersEuclideanHalfSpace]
          show 0 ≤ ((φ p.1).1 + ρ p.1 • L (θ p.2)) 0
          rw [PiLp.add_apply, PiLp.smul_apply, hL, smul_zero, add_zero]
          exact (φ p.1).2
      have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp h1 fun p hp => hwt p.1 hp.1 p.2
      have h3 : φ.source ×ˢ univ ∈ 𝓝 p := (φ.open_source.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
      refine (h2.contMDiffAt h3).congr_of_eventuallyEq ?_
      filter_upwards [h3] with q hq using hFs q.1 hq.1 q.2
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.preimage continuous_fst |>.mem_nhds
        fun h => hp (hρφ h)] with q hq using hFρ q.1 hq q.2
  · by_cases hx : x ∈ φ.source
    · rw [hFs x hx, hθ0.self_of_nhds, hw0 x 0 (.inr rfl), φ.left_inv hx]
    · exact if_neg hx
  · filter_upwards [hθ0] with c hc x hx
    rw [hFs x hx, hc]
    have h := hwt x hx c
    rw [hc] at h
    exact ⟨φ.map_target h, by rw [φ.right_inv h, hwv]⟩

end AdditionalLemmas.NormalDiscs
