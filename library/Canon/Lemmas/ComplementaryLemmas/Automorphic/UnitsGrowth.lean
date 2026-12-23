import Canon.Lemmas.ComplementaryLemmas.Automorphic.LinearNorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Functions of moderate growth on `ℝˣ`

A norm composed with a surjective homomorphism with finite kernel is a norm again. In particular
`(x² + x⁻²)^{1/2}` is a norm on `ℝˣ` for each subgroup of `{±1}`. Hence a function on `ℝˣ` is slowly
increasing if and only if it is bounded by a multiple of a power of `|x| + |x⁻¹|`. The exponential
function is not.

## Main results

* `ComplementaryLemmas.isNorm_comp`: norms are pulled back along surjections with finite kernel.
* `ComplementaryLemmas.isNorm_units`: the norm `(x² + x⁻²)^{1/2}` on `ℝˣ`.
* `ComplementaryLemmas.isSlowlyIncreasingFor_units_iff`: the functions of moderate growth on `ℝˣ`.
* `ComplementaryLemmas.not_isSlowlyIncreasingFor_exp`: the exponential function is not among them.
-/

open AutomorphicForm Function Set Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

/-- A semisimple representation composed with a surjective homomorphism is semisimple. -/
theorem isSemisimpleRepresentation_comp {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] {ρ : Representation k H V} (h : ρ.IsSemisimpleRepresentation)
    {e : G →* H} (he : Surjective e) : Representation.IsSemisimpleRepresentation (ρ.comp e) where
  exists_isCompl W := by
    obtain ⟨U, hU⟩ := h.exists_isCompl ⟨W.toSubmodule, fun g v hv => by
      obtain ⟨g, rfl⟩ := he g
      exact W.apply_mem_toSubmodule g hv⟩
    refine ⟨⟨U.toSubmodule, fun g v hv => U.apply_mem_toSubmodule (e g) hv⟩, IsCompl.of_eq ?_ ?_⟩
    · exact Subrepresentation.toSubmodule_injective
        (congrArg Subrepresentation.toSubmodule hU.inf_eq_bot :)
    · exact Subrepresentation.toSubmodule_injective
        (congrArg Subrepresentation.toSubmodule hU.sup_eq_top :)

/-- A norm composed with a continuous surjective homomorphism with finite kernel is a norm. -/
theorem isNorm_comp {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {K : Subgroup H} {ht : H → ℝ} (h : IsNorm K ht) {e : G →* H} (he : Continuous e)
    (hs : Surjective e) (hk : (e.ker : Set G).Finite) : IsNorm (K.comap e) fun g => ht (e g) := by
  obtain ⟨n, σ, hσ, hσk, hσc, hσs, hσu, hσt⟩ := h
  refine ⟨n, σ.comp e, hσ.comp he, ?_, ?_, isSemisimpleRepresentation_comp hσs hs,
    fun k hk => hσu _ hk, fun g => hσt _⟩
  · refine hσk.preimage' fun x hx => ?_
    obtain ⟨g, rfl⟩ := hs x
    refine (hk.image (g * ·)).subset fun y hy => ⟨g⁻¹ * y, ?_, mul_inv_cancel_left g y⟩
    have hy : e y = e g := hy
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  · have := hs.range_comp fun g => (σ g : Matrix (Fin n) (Fin n) ℂ)
    exact this ▸ hσc

/-- The isomorphism from `Rˣ` to `GL_1(R)`. -/
def unitsToMatrix (R : Type*) [CommRing R] : Rˣ →* GL (Fin 1) R :=
  (Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm.toMulEquiv).toMonoidHom

/-- The map from `Rˣ` to `GL_1(R)` is bijective. -/
theorem bijective_unitsToMatrix (R : Type*) [CommRing R] : Bijective (unitsToMatrix R) :=
  (Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm.toMulEquiv).bijective

/-- The map from `Rˣ` to `GL_1(R)` is continuous. -/
theorem continuous_unitsToMatrix (R : Type*) [CommRing R] [TopologicalSpace R] :
    Continuous (unitsToMatrix R) :=
  Continuous.units_map _ (continuous_pi fun _ => continuous_pi fun _ => continuous_id)

/-- The entry of the matrix of `x`. -/
@[simp]
theorem unitsToMatrix_apply {R : Type*} [CommRing R] (x : Rˣ) (i j : Fin 1) :
    (unitsToMatrix R x : Matrix (Fin 1) (Fin 1) R) i j = x := rfl

/-- The norm `(x² + x⁻²)^{1/2}` on `ℝˣ`, for each subgroup of `{±1}`. -/
theorem isNorm_units {K : Subgroup ℝˣ} (hK : ∀ k ∈ K, |(k : ℝ)| = 1) :
    IsNorm K fun x : ℝˣ => √((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2) := by
  have hb := bijective_unitsToMatrix ℝ
  have h := isNorm_comp (isNorm_generalLinearGroup (K := K.map (unitsToMatrix ℝ)) ?_)
    (continuous_unitsToMatrix ℝ) hb.2 ?_
  · rw [Subgroup.comap_map_eq_self_of_injective hb.1] at h
    convert h using 3 with x
    simp [← map_inv]
  · rintro _ ⟨k, hk, rfl⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have h1 : (k : ℝ) * k = 1 := by rw [← abs_mul_abs_self, hK k hk, one_mul]
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.mul_apply] using h1
  · rw [(MonoidHom.ker_eq_bot_iff _).2 hb.1]
    exact Set.finite_singleton 1

/-- A function on `ℝˣ` is slowly increasing if and only if it is bounded by a multiple of a power of
`|x| + |x⁻¹|`. -/
theorem isSlowlyIncreasingFor_units_iff {K : Subgroup ℝˣ} (hK : ∀ k ∈ K, |(k : ℝ)| = 1)
    {φ : ℝˣ → ℂ} : IsSlowlyIncreasingFor K φ ↔
      ∃ (C : ℝ) (N : ℕ), ∀ x : ℝˣ, ‖φ x‖ ≤ C * (|(x : ℝ)| + |(x : ℝ)⁻¹|) ^ N := by
  have h0 := isNorm_units hK
  constructor
  · rintro ⟨ht, h, hφ⟩
    obtain ⟨C, N, hC⟩ := isSlowlyIncreasing_of_isNorm h h0 hφ 1
    refine ⟨|C|, N, fun x => ?_⟩
    have h1 := hC x
    rw [mul_one] at h1
    have h2 : √((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2) ≤ |(x : ℝ)| + |(x : ℝ)⁻¹| := by
      rw [Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (x : ℝ)) (abs_nonneg (x : ℝ)⁻¹)]
    exact h1.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 N)
      (pow_nonneg (Real.sqrt_nonneg _) N) (abs_nonneg C))
  · rintro ⟨C, N, hC⟩
    refine ⟨_, h0, fun y => ⟨|C| * (2 * (|(y : ℝ)| + |(y : ℝ)⁻¹|)) ^ N, N, fun x => ?_⟩⟩
    have h1 : |(x : ℝ)| ≤ √((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2) :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : |(x : ℝ)⁻¹| ≤ √((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2) :=
      Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    refine (hC (x * y)).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ N) (by positivity)
      (abs_nonneg C)
    rw [Units.val_mul, mul_inv, abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (y : ℝ)),
      mul_le_mul_of_nonneg_right h2 (abs_nonneg (y : ℝ)⁻¹),
      mul_nonneg (Real.sqrt_nonneg ((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2)) (abs_nonneg (y : ℝ)),
      mul_nonneg (Real.sqrt_nonneg ((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2)) (abs_nonneg (y : ℝ)⁻¹)]

/-- The exponential function is not slowly increasing. -/
theorem not_isSlowlyIncreasingFor_exp (K : Subgroup ℝˣ) :
    ¬ IsSlowlyIncreasingFor K fun x : ℝˣ => (Real.exp x : ℂ) := by
  rintro ⟨ht, h, hφ⟩
  have hK : ∀ k ∈ (⊥ : Subgroup ℝˣ), |(k : ℝ)| = 1 := fun k hk => by
    rw [Subgroup.mem_bot.1 hk, Units.val_one, abs_one]
  obtain ⟨C, N, hC⟩ := (isSlowlyIncreasingFor_units_iff hK).1
    ⟨_, isNorm_units hK, isSlowlyIncreasing_of_isNorm h (isNorm_units hK) hφ⟩
  have h1 := Real.tendsto_exp_div_pow_atTop N
  obtain ⟨x, hx, hx1⟩ := ((h1.eventually_gt_atTop (|C| * 2 ^ N)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hx0 : 0 < x := one_pos.trans_le hx1
  rw [lt_div_iff₀ (pow_pos hx0 N)] at hx
  have h2 : |x| + |x⁻¹| ≤ 2 * x := by
    rw [abs_of_pos hx0, abs_of_pos (inv_pos.2 hx0)]
    linarith [inv_le_one_of_one_le₀ hx1]
  refine (hx.trans_le ?_).false
  calc Real.exp x = ‖(Real.exp x : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]
    _ ≤ C * (|x| + |x⁻¹|) ^ N := hC (Units.mk0 x hx0.ne')
    _ ≤ |C| * (2 * x) ^ N := mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h2 N)
        (by positivity) (abs_nonneg C)
    _ = |C| * 2 ^ N * x ^ N := by rw [mul_pow, mul_assoc]

end ComplementaryLemmas
