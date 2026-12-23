/-
The filter of the horoballs at a null vector.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.Horoball

/-!
# The filter of the horoballs at a null vector

The horoballs at a null vector `x` of the future form a filter on the hyperbolic plane, which says
what it means that a curve runs into the cusp at `x`.

## Main results

* `ComplementaryLemmas.CuspEnds.exists_isPreconnected_of_mem_horoballs`: the horoballs are connected.
* `ComplementaryLemmas.CuspEnds.tendsto_direction`: the points of the small horoballs lie in the direction
  of `x` from the origin.
-/

noncomputable section

open Hyperboloid Matrix Set Topology Filter
open scoped unitInterval

namespace ComplementaryLemmas.CuspEnds

/-- There are points in every horoball. -/
theorem exists_neg_form_lt {x : Fin 3 → ℝ} (hx : minkowskiForm (n := 2) x x = 0) (hx0 : 0 < x 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ ξ : upperSheet 2, -minkowskiForm (n := 2) ξ.1 x < ε := by
  obtain ⟨s, t, hs, ht, hst, h⟩ : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 4 * s * t * x 0 ^ 2 = 1 ∧
      2 * t * x 0 ^ 2 < ε := by
    refine ⟨1 / ε, ε / (4 * x 0 ^ 2), by positivity, by positivity, by field_simp, ?_⟩
    field_simp
    norm_num
  refine ⟨⟨![(s + t) * x 0, (s - t) * x 1, (s - t) * x 2], ?_, ?_⟩, ?_⟩
  · simp only [form_apply, cons_val] at hx ⊢
    linear_combination (s - t) ^ 2 * hx - hst
  · simp only [cons_val]
    positivity
  · simp only [form_apply, cons_val] at hx ⊢
    linarith [mul_comm t (x 0 ^ 2), congrArg (fun r => (s - t) * r) hx]

/-- The product with a fixed vector is continuous. -/
theorem continuous_form (x : Fin 3 → ℝ) :
    Continuous fun ξ : upperSheet 2 => minkowskiForm (n := 2) ξ.1 x := by
  have h : ∀ i, Continuous fun ξ : upperSheet 2 => ξ.1 i * x i := fun i =>
    ((continuous_apply i).comp continuous_subtype_val).mul_const _
  simp only [form_apply]
  exact (h 0).neg.add ((h 1).add (h 2))

/-- The filter of the horoballs at a null vector. -/
def horoballs (x : Fin 3 → ℝ) : Filter (upperSheet 2) :=
  comap (fun ξ => minkowskiForm (n := 2) ξ.1 x) (𝓝 0)

attribute [local instance] sheetAction in
/-- An isometry carries the horoballs at a null vector to those at its image. -/
theorem tendsto_smul_horoballs {Γ : Subgroup (isometryGroup 2)} (g : Γ) (x : Fin 3 → ℝ) :
    Tendsto (g • ·) (horoballs x) (horoballs (g.1.1.1 *ᵥ x)) :=
  tendsto_comap_iff.2 (tendsto_comap.congr fun ξ => (minkowskiForm_mulVec_eq g.1.2 ξ.1 x).symm)

/-- The product of two points of the upper sheet is at most `-1`. -/
theorem form_le_neg_one {ξ ζ : Fin 3 → ℝ} (hξ : ξ ∈ upperSheet 2) (hζ : ζ ∈ upperSheet 2) :
    minkowskiForm (n := 2) ξ ζ ≤ -1 := by
  have h1 := apply_zero_le hξ (by linarith [hζ.1]) hζ.2
  have h2 := hξ.1
  have h3 := hζ.1
  obtain ⟨a, ha⟩ : ∃ a, minkowskiForm (n := 2) ξ ζ = a := ⟨_, rfl⟩
  have h4 := form_self_nonneg (w := ζ + a • ξ) hξ (by
    simp only [form_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha h2 ⊢
    linear_combination ha + a * h2)
  have h5 : minkowskiForm (n := 2) (ζ + a • ξ) (ζ + a • ξ) = a ^ 2 - 1 := by
    simp only [form_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha h2 h3 ⊢
    linear_combination h3 + 2 * a * ha + a ^ 2 * h2
  rw [ha] at h1 ⊢
  have h6 : a < 0 := neg_pos.1 (pos_of_mul_pos_right (hζ.2.trans_le h1) (by linarith [hξ.2]))
  nlinarith

variable {x : Fin 3 → ℝ} (hx : minkowskiForm (n := 2) x x = 0) (hx0 : 0 < x 0)

include hx hx0

/-- The horoballs are connected. -/
theorem isPreconnected_horoball (ε : ℝ) :
    IsPreconnected {ξ : upperSheet 2 | -minkowskiForm (n := 2) ξ.1 x < ε} := by
  refine isPreconnected_of_forall_pair fun ξ hξ ζ hζ => ?_
  have h1 := form_le_neg_one ξ.2 ζ.2
  have h2 := ξ.2.1
  have h3 := ζ.2.1
  let v : I → Fin 3 → ℝ := fun s => (1 - s : ℝ) • ξ.1 + (s : ℝ) • ζ.1
  have hv : ∀ s, minkowskiForm (n := 2) (v s) (v s) =
      -1 + 2 * (1 - s) * s * (minkowskiForm (n := 2) ξ.1 ζ.1 + 1) := fun s => by
    simp only [v, form_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
    linear_combination (1 - s.1) ^ 2 * h2 + s.1 ^ 2 * h3
  have hq : ∀ s, 1 ≤ √(-minkowskiForm (n := 2) (v s) (v s)) := fun s => by
    rw [Real.one_le_sqrt, hv]
    nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) s.2.1]
  have hvc : ∀ i, Continuous fun s => v s i := fun i => by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hr : Continuous fun s => √(-minkowskiForm (n := 2) (v s) (v s)) := by
    simp only [hv]
    fun_prop
  let φ : I → upperSheet 2 := fun s => ⟨(√(-minkowskiForm (n := 2) (v s) (v s)))⁻¹ • v s, by
    have h4 : √(-minkowskiForm (n := 2) (v s) (v s)) ^ 2 = -minkowskiForm (n := 2) (v s) (v s) :=
      Real.sq_sqrt (Real.sqrt_pos.1 (one_pos.trans_le (hq s))).le
    have h5 := (one_pos.trans_le (hq s)).ne'
    generalize √(-minkowskiForm (n := 2) (v s) (v s)) = r at h4 h5
    simp only [form_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
    field_simp
    linarith, mul_pos (inv_pos.2 (one_pos.trans_le (hq s)))
      (convex_Ioi (0 : ℝ) ξ.2.2 ζ.2.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel ..))⟩
  have hφ : Continuous φ := continuous_induced_rng.2 (continuous_pi fun i =>
    (hr.inv₀ fun s => (one_pos.trans_le (hq s)).ne').mul (hvc i))
  refine ⟨range φ, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩, isPreconnected_range hφ⟩
  · rintro _ ⟨s, rfl⟩
    have h4 : -minkowskiForm (n := 2) (v s) x < ε := by
      refine Eq.trans_lt ?_ (show _ < ε from
        convex_Iio ε hξ hζ (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel ..))
      simp only [v, form_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h5 := form_neg (φ s).2 hx hx0
    have h6 : minkowskiForm (n := 2) (φ s).1 x =
        (√(-minkowskiForm (n := 2) (v s) (v s)))⁻¹ * minkowskiForm (n := 2) (v s) x := by
      simp only [φ, form_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h7 := inv_le_one_of_one_le₀ (hq s)
    have h8 : minkowskiForm (n := 2) (v s) x < 0 := by
      rw [h6] at h5
      exact neg_of_mul_neg_right h5 (inv_nonneg.2 (Real.sqrt_nonneg _))
    show -minkowskiForm (n := 2) (φ s).1 x < ε
    rw [h6]
    nlinarith
  · exact Subtype.ext (by simp [φ, v, h2])
  · exact Subtype.ext (by simp [φ, v, h3])

/-- There are points in every horoball. -/
theorem neBot_horoballs : (horoballs x).NeBot := by
  refine comap_neBot fun u hu => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨ξ, hξ⟩ := exists_neg_form_lt hx hx0 hε
  exact ⟨ξ, h (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_neg (form_neg ξ.2 hx hx0)])⟩

/-- The filter of the horoballs has a basis of connected sets. -/
theorem exists_isPreconnected_of_mem_horoballs {s : Set (upperSheet 2)} (hs : s ∈ horoballs x) :
    ∃ t ∈ horoballs x, t ⊆ s ∧ IsPreconnected t := by
  obtain ⟨u, hu, hus⟩ := hs
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨_, ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, fun ξ hξ => ?_⟩, fun ξ hξ => hus (h ?_),
    isPreconnected_horoball hx hx0 ε⟩
  · exact (neg_le_abs _).trans_lt (mem_ball_zero_iff.1 hξ)
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_neg (form_neg ξ.2 hx hx0)]
    exact hξ

/-- In the small horoballs at `x`, the direction from the origin is close to that of `x`. -/
theorem tendsto_direction :
    Tendsto (fun ξ => (ξ.1 0)⁻¹ • ξ.1) (horoballs x) (𝓝 ((x 0)⁻¹ • x)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun ξ : upperSheet 2 => √(2 * -minkowskiForm (n := 2) ξ.1 x / x 0))
      (horoballs x) (𝓝 0) := by
    have h := (((tendsto_comap (f := fun ξ : upperSheet 2 => minkowskiForm (n := 2) ξ.1 x)
      (x := 𝓝 0)).neg.const_mul 2).div_const (x 0)).sqrt
    simpa [horoballs] using h
  refine squeeze_zero (fun _ => dist_nonneg) (fun ξ => ?_) h1
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt ?_
  have hξ := ξ.2.1
  have hξ0 := ξ.2.2
  have h2 := form_neg ξ.2 hx hx0
  have h3 : 1 ≤ ξ.1 0 := by
    obtain rfl | h := eq_or_ne ξ origin
    exacts [le_rfl, (one_lt_height h).le]
  have h4 : (ξ.1 0)⁻¹ * ξ.1 0 = 1 := inv_mul_cancel₀ hξ0.ne'
  have h5 : (x 0)⁻¹ * x 0 = 1 := inv_mul_cancel₀ hx0.ne'
  have h6 := inv_le_one_of_one_le₀ h3
  have h7 : 0 < (x 0)⁻¹ := inv_pos.2 hx0
  rw [div_eq_mul_inv]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize (ξ.1 0)⁻¹ = a at *
  generalize (x 0)⁻¹ = b at *
  have h8 : (a * ξ.1 1 - b * x 1) ^ 2 + (a * ξ.1 2 - b * x 2) ^ 2 + a ^ 2 =
      2 * -minkowskiForm (n := 2) ξ.1 x * b * a := by
    simp only [form_apply] at hξ hx ⊢
    linear_combination a ^ 2 * hξ + b ^ 2 * hx + (a * ξ.1 0 - b * x 0) * (h4 - h5)
  have h9 : 2 * -minkowskiForm (n := 2) ξ.1 x * b * a ≤
      2 * -minkowskiForm (n := 2) ξ.1 x * b := mul_le_of_le_one_right (by nlinarith) h6
  fin_cases i
  · show (a * ξ.1 0 - b * x 0) ^ 2 ≤ _
    rw [h4, h5]
    nlinarith
  · show (a * ξ.1 1 - b * x 1) ^ 2 ≤ _
    nlinarith
  · show (a * ξ.1 2 - b * x 2) ^ 2 ≤ _
    nlinarith

end ComplementaryLemmas.CuspEnds
