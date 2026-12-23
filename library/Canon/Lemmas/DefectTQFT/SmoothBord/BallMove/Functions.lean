/-
The functions whose largest ones decorate the balls of a Pachner move.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The functions of a Pachner move

Let `n + 2` points of `ℝ^n` be in general position, with the affine relation `c`. They have two
triangulations, the two sides of a Pachner move. The dual of each is the set where two of the affine
functions `x ↦ ⟪p v, x⟫ + s * c v` are the largest, for small `s` of either sign. Far from the
origin `s` is replaced by zero.

## Main definition

* `DefectTQFT.raisedFunctions`

## Main result

* `DefectTQFT.eventually_affineIndependent`
-/

open Filter Topology OrientedStratified

noncomputable section

namespace DefectTQFT

/-- A smooth function that is `1` near the origin and `0` near the unit sphere. -/
def ballBump (n : ℕ) : ContDiffBump (0 : Euc n) := ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩

/-- The functions `x ↦ ⟪p v, x⟫`, raised by `h v` near the origin. -/
def raisedFunctions {V : Type*} {n : ℕ} (p : V → Euc n) (h : V → ℝ) (x : Euc n) (v : V) : ℝ :=
  inner ℝ (p v) x + ballBump n x * h v

theorem fderiv_raisedFunctions {V : Type*} {n : ℕ} (p : V → Euc n) (h : V → ℝ) (x : Euc n) (v : V) :
    fderiv ℝ (fun y => raisedFunctions p h y v) x =
      innerSL ℝ (p v) + h v • fderiv ℝ (ballBump n) x := by
  have h1 : HasFDerivAt (ballBump n) (fderiv ℝ (ballBump n) x) x :=
    ((ballBump n).contDiff.differentiable (n := 1) one_ne_zero x).hasFDerivAt
  exact ((innerSL ℝ (p v)).hasFDerivAt.add (h1.mul_const (h v))).fderiv

/-- If `n + 2` points of `ℝ^n` are in general position, then only the origin has the same inner
product with all of them. -/
theorem eq_zero_of_forall_inner_eq {n : ℕ} {p : Fin (n + 2) → Euc n}
    (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 2) // w ≠ v} => p w) {x : Euc n}
    (h : ∀ v w, inner ℝ (p v) x = inner ℝ (p w) x) : x = 0 := by
  have h1 : vectorSpan ℝ (Set.range fun w : {w : Fin (n + 2) // w ≠ 0} => p w) = ⊤ := by
    apply (hp 0).vectorSpan_eq_top_of_card_eq_finrank_add_one
    simp
  have h2 : vectorSpan ℝ (Set.range fun w : {w : Fin (n + 2) // w ≠ 0} => p w) ≤ (ℝ ∙ x)ᗮ := by
    rw [vectorSpan, Submodule.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by simp [inner_sub_left, h v w])
  rw [h1, top_le_iff] at h2
  exact inner_self_eq_zero.1
    (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h2 ▸ Submodule.mem_top (x := x)))

/-- At no point are all the functions equal. -/
theorem exists_notMem_largest {n : ℕ} {p : Fin (n + 2) → Euc n} {c : Fin (n + 2) → ℝ}
    (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 2) // w ≠ v} => p w) (hc : c ≠ 0)
    (hc₀ : ∑ v, c v = 0) (hcp : ∑ v, c v • p v = 0) {s : ℝ} (hs : s ≠ 0) (x : Euc n) :
    ∃ v, v ∉ largest (raisedFunctions p (s • c) x) := by
  by_contra! hall
  have heq : ∀ v w, raisedFunctions p (s • c) x v = raisedFunctions p (s • c) x w := fun v w =>
    le_antisymm (mem_largest.1 (hall w) v) (mem_largest.1 (hall v) w)
  have h1 : ∑ v, c v * raisedFunctions p (s • c) x v = 0 := by
    simp_rw [fun v => heq v 0, ← Finset.sum_mul, hc₀, zero_mul]
  have h2 : ∑ v, c v * raisedFunctions p (s • c) x v = ballBump n x * s * ∑ v, c v ^ 2 := by
    have h3 : ∑ v, c v * inner ℝ (p v) x = 0 := by
      simpa [sum_inner, inner_smul_left] using congrArg (fun y => inner ℝ y x) hcp
    simp only [raisedFunctions, mul_add, Finset.sum_add_distrib, h3, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp; ring
  have h3 : 0 < ∑ v, c v ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hc
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨v, Finset.mem_univ v, sq_pos_of_ne_zero hv⟩
  have h4 : ballBump n x = 0 := by
    rw [h2] at h1
    simpa [hs, h3.ne'] using h1
  have h5 : x = 0 := eq_zero_of_forall_inner_eq hp fun v w => by
    simpa [raisedFunctions, h4] using heq v w
  rw [h5, (ballBump n).one_of_mem_closedBall (Metric.mem_closedBall_self (ballBump n).rIn_pos.le)]
    at h4
  exact one_ne_zero h4

/-- If `n + 2` points of `ℝ^n` are in general position and `c` is their affine relation, then for
small `s ≠ 0` the differentials of the largest functions are everywhere affinely independent. -/
theorem eventually_affineIndependent {n : ℕ} {p : Fin (n + 2) → Euc n} {c : Fin (n + 2) → ℝ}
    (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 2) // w ≠ v} => p w) (hc : c ≠ 0)
    (hc₀ : ∑ v, c v = 0) (hcp : ∑ v, c v • p v = 0) : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x,
      AffineIndependent ℝ fun v : largest (raisedFunctions p (s • c) x) =>
        fderiv ℝ (fun y => raisedFunctions p (s • c) y v) x := by
  obtain ⟨C, hC⟩ := ((ballBump n).contDiff.continuous_fderiv (n := 1)
    one_ne_zero).bounded_above_of_compact_support ((ballBump n).hasCompactSupport.fderiv (𝕜 := ℝ))
  have := FiniteDimensional.proper ℝ (Euc n →L[ℝ] ℝ)
  have h1 : ∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 2) // w ≠ v} => innerSL ℝ (p w) :=
    fun v => (hp v).map' (innerSL ℝ).toLinearMap.toAffineMap
      (InnerProductSpace.toDualMap ℝ (Euc n)).injective
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ D ∈ Metric.closedBall (0 : Euc n →L[ℝ] ℝ) C, ∀ v,
      AffineIndependent ℝ fun w : {w : Fin (n + 2) // w ≠ v} =>
        innerSL ℝ (p w) + (s * c w) • D := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun D _ => ?_
    refine eventually_all.2 fun v => ?_
    have h3 : Continuous fun (z : ℝ × (Euc n →L[ℝ] ℝ)) (w : {w : Fin (n + 2) // w ≠ v}) =>
        innerSL ℝ (p w) + (z.1 * c w) • z.2 := by fun_prop
    exact h3.continuousAt.eventually
      (isOpen_setOfPred_affineIndependent.mem_nhds (by simpa using h1 v))
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h3 hs x
  obtain ⟨v, hv⟩ := exists_notMem_largest hp hc hc₀ hcp hs x
  have h4 := (h3 (fderiv ℝ (ballBump n) x) (by simpa using hC x) v).comp_embedding
    (Subtype.impEmbedding (· ∈ largest (raisedFunctions p (s • c) x)) (· ≠ v)
      fun w hw h => hv (h ▸ hw))
  simpa [fderiv_raisedFunctions, Function.comp_def] using h4

end DefectTQFT

end
