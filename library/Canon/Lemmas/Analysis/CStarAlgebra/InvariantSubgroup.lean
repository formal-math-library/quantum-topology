/-
Solutions of linear equations stay in closed groups of unitary elements.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Equations with coefficients in the Lie algebra of a closed group

Let `K` be a closed monoid of unitary elements of a C⋆-algebra and `a t` vectors whose one-parameter
groups lie in `K`.  A solution of `h' = h a t` that is in `K` at zero is in `K` at all times: the
distance to `K` cannot increase, multiplication by a unitary element being an isometry.

## Main results

* `UnitaryEquation.mem_of_hasDerivAt`: the invariance.
-/

open Filter Function Topology Metric Set NormedSpace

noncomputable section

namespace UnitaryEquation

variable {A : Type*} [CStarAlgebra A] {K : Submonoid A}

/-- The invariance forwards in time. -/
theorem mem_of_hasDerivAt_of_nonneg (hKc : IsClosed (K : Set A)) (hKu : ∀ x ∈ K, x ∈ unitary A)
    {a h : ℝ → A} (ha : ∀ t δ : ℝ, exp (δ • a t) ∈ K) (h0 : h 0 ∈ K)
    (hd : ∀ t, HasDerivAt h (h t * a t) t) {t : ℝ} (ht : 0 ≤ t) : h t ∈ K := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hne : (K : Set A).Nonempty := ⟨1, K.one_mem⟩
  suffices hle : infDist (h t) (K : Set A) ≤ 0 by
    exact (hKc.mem_iff_infDist_zero hne).2 (le_antisymm hle infDist_nonneg)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have key : ∀ x ∈ Icc 0 t, infDist (h x) (K : Set A) ≤ (ε / (t + 1)) * x := by
    refine image_le_of_liminf_slope_right_lt_deriv_boundary
      (f' := fun _ => 0) ((continuous_infDist_pt _).comp
        (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt)).continuousOn
      (fun u _ r hr => ?_) (by simp [infDist_zero_of_mem h0])
      (fun x => by simpa using (hasDerivAt_id x).const_mul (ε / (t + 1)))
      (fun _ _ _ => by positivity)
    set v : ℝ → A := fun z => h u * exp ((z - u) • a u) with hv
    have hvd : HasDerivAt v (h u * a u) u := by
      have h1 : HasDerivAt (fun z : ℝ => exp (z • a u)) (a u) (u - u) := by
        rw [sub_self]
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (a u) (0 : ℝ)
      simpa [hv, Function.comp_def] using
        (h1.scomp u (h := fun z => z - u) ((hasDerivAt_id u).sub_const u)).const_mul (h u)
    have hsmall := ((hd u).sub hvd).isLittleO.def (half_pos hr)
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with z hz hzu
    have hzu : 0 < z - u := sub_pos.2 hzu
    have hz' : ‖h z - v z‖ ≤ r / 2 * (z - u) := by
      simpa [hv, abs_of_pos hzu] using hz
    have h1 : infDist (v z) (K : Set A) ≤ infDist (h u) (K : Set A) := by
      refine (le_infDist hne).2 fun k hk => ?_
      refine (infDist_le_dist_of_mem (K.mul_mem hk (ha u (z - u)))).trans ?_
      rw [dist_eq_norm, dist_eq_norm, hv, ← sub_mul]
      refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      obtain hA | hA := subsingleton_or_nontrivial A
      · simp [Subsingleton.elim (exp ((z - u) • a u)) 0]
      · exact (CStarRing.norm_of_mem_unitary (hKu _ (ha u (z - u)))).le
    have h2 : infDist (h z) (K : Set A) ≤ infDist (h u) (K : Set A) + r / 2 * (z - u) :=
      infDist_le_infDist_add_dist.trans (add_le_add h1 (by rwa [dist_eq_norm]))
    rw [slope_def_field, div_lt_iff₀ hzu]
    simp only [Function.comp_apply]
    linarith [mul_pos hr hzu]
  refine (key t ⟨ht, le_rfl⟩).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith [mul_nonneg hε.le ht]

/-- **Invariance.** A solution of `h' = h a t` in a closed group of unitary elements at zero stays
in it when the one-parameter groups of the `a t` lie in it. -/
theorem mem_of_hasDerivAt (hKc : IsClosed (K : Set A)) (hKu : ∀ x ∈ K, x ∈ unitary A)
    {a h : ℝ → A} (ha : ∀ t δ : ℝ, exp (δ • a t) ∈ K) (h0 : h 0 ∈ K)
    (hd : ∀ t, HasDerivAt h (h t * a t) t) (t : ℝ) : h t ∈ K := by
  rcases le_total 0 t with ht | ht
  · exact mem_of_hasDerivAt_of_nonneg hKc hKu ha h0 hd ht
  · have h := mem_of_hasDerivAt_of_nonneg hKc hKu (a := fun u => -a (-u))
      (h := fun u => h (-u)) (fun u δ => by simpa [neg_smul, smul_neg] using ha (-u) (-δ))
      (by simpa using h0) (fun u => by
        simpa [Function.comp_def] using (hd (-u)).scomp u (hasDerivAt_neg u))
      (neg_nonneg.2 ht)
    simpa using h

end UnitaryEquation
