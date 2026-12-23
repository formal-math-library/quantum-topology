/-
Spectral gaps of bounded self-adjoint operators on a real or complex Hilbert space.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral gaps of bounded self-adjoint operators

Let `T` be a bounded self-adjoint operator on a Hilbert space over `𝕜 = ℝ` or `ℂ`.  This file
proves, without functional calculus and for both scalar fields at once, the facts about gaps in
the spectrum of `T` that make the number of eigenvalues in a window stable under perturbation.

## Main results

* `ContinuousLinearMap.isUnit_of_isSelfAdjoint_of_forall_le_norm`: a self-adjoint operator that
  is bounded below is invertible.
* `ContinuousLinearMap.exists_abs_eq_norm_and_mem_spectrum`: the norm of a self-adjoint operator
  is the absolute value of a real point of its spectrum.
* `ContinuousLinearMap.le_norm_apply_sub_smul_of_forall_notMem_spectrum`: if the spectrum of `T`
  does not meet the open interval of radius `ρ` about the real number `c`, then
  `ρ ‖v‖ ≤ ‖T v - c v‖` for all `v`.
* `ContinuousLinearMap.le_norm_apply_of_mem_orthogonal_ker`: if zero is the only point of the
  spectrum of `A` in the open interval of radius `ε` about zero, then `ε ‖v‖ ≤ ‖A v‖` for all
  `v` orthogonal to the kernel of `A`.
* `ContinuousLinearMap.notMem_spectrum_of_eigenspace_eq_bot`: a real number that is isolated
  from the rest of the spectrum of `T` and is not an eigenvalue is not in the spectrum.
-/

open Set Module

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

omit [CompleteSpace 𝓗] in
/-- An invertible operator is bounded below. -/
theorem exists_pos_forall_le_norm_of_isUnit {S : 𝓗 →L[𝕜] 𝓗} (hS : IsUnit S) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖S v‖ := by
  obtain ⟨u, rfl⟩ := hS
  refine ⟨(‖(↑u⁻¹ : 𝓗 →L[𝕜] 𝓗)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
  have h1 : (↑u⁻¹ : 𝓗 →L[𝕜] 𝓗) ((u : 𝓗 →L[𝕜] 𝓗) v) = v := by
    have : ((↑u⁻¹ : 𝓗 →L[𝕜] 𝓗) * (u : 𝓗 →L[𝕜] 𝓗)) v = v := by
      rw [Units.inv_mul]
      rfl
    exact this
  have h2 : ‖v‖ ≤ ‖(↑u⁻¹ : 𝓗 →L[𝕜] 𝓗)‖ * ‖(u : 𝓗 →L[𝕜] 𝓗) v‖ := by
    conv_lhs => rw [← h1]
    exact ContinuousLinearMap.le_opNorm _ _
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg ((u : 𝓗 →L[𝕜] 𝓗) v), norm_nonneg (↑u⁻¹ : 𝓗 →L[𝕜] 𝓗)]

/-- A self-adjoint operator that is bounded below is invertible. -/
theorem isUnit_of_isSelfAdjoint_of_forall_le_norm {S : 𝓗 →L[𝕜] 𝓗} (hS : IsSelfAdjoint S) {c : ℝ}
    (hc : 0 < c) (h : ∀ v, c * ‖v‖ ≤ ‖S v‖) : IsUnit S := by
  have hker : LinearMap.ker (S : 𝓗 →ₗ[𝕜] 𝓗) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h1 := h v
    rw [ContinuousLinearMap.coe_coe] at hv
    rw [hv, norm_zero] at h1
    have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.mp h2
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  constructor
  · rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
      hS.adjoint_eq, hker]
  · refine ⟨Real.toNNReal c⁻¹, ContinuousLinearMap.antilipschitz_of_bound S fun v => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h v

/-- The norm of a self-adjoint operator on a non-zero Hilbert space is the absolute value of a
real number of its spectrum. -/
theorem exists_abs_eq_norm_and_mem_spectrum [Nontrivial 𝓗] {S : 𝓗 →L[𝕜] 𝓗}
    (hS : IsSelfAdjoint S) : ∃ ν : ℝ, |ν| = ‖S‖ ∧ (ν : 𝕜) ∈ spectrum 𝕜 S := by
  by_contra hcon'
  have hcon : ∀ ν : ℝ, |ν| = ‖S‖ → (ν : 𝕜) ∉ spectrum 𝕜 S := fun ν h1 h2 => hcon' ⟨ν, h1, h2⟩
  have hM : 0 ≤ ‖S‖ := norm_nonneg S
  have h1 := hcon ‖S‖ (abs_of_nonneg hM)
  have h2 := hcon (-‖S‖) (by rw [abs_neg, abs_of_nonneg hM])
  rw [spectrum.mem_iff, not_not] at h1 h2
  -- the product of the two units is `S * S - ‖S‖ ^ 2`
  have hU : IsUnit (S * S - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : 𝕜) ^ 2)) := by
    have h3 := h1.mul h2
    have hcomm : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : ℝ) : 𝕜) * S =
        S * algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : ℝ) : 𝕜) := Algebra.commutes _ _
    have h4 : (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : ℝ) : 𝕜) - S) *
        (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((-‖S‖ : ℝ) : 𝕜) - S) =
        S * S - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : 𝕜) ^ 2) := by
      rw [RCLike.ofReal_neg, map_neg, map_pow, sq]
      simp only [sub_mul, mul_sub, mul_neg, hcomm]
      abel
    rwa [h4] at h3
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_le_norm_of_isUnit hU
  -- the key estimate
  have key : ∀ x : 𝓗, ‖(S * S - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : 𝕜) ^ 2)) x‖ ^ 2 ≤
      ‖S‖ ^ 2 * (‖S‖ ^ 2 * ‖x‖ ^ 2 - ‖S x‖ ^ 2) := by
    intro x
    have e1 : (S * S - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : 𝕜) ^ 2)) x =
        S (S x) - ((‖S‖ ^ 2 : ℝ) : 𝕜) • x := by
      rw [RCLike.ofReal_pow, Algebra.algebraMap_eq_smul_one]
      rfl
    have e2 : RCLike.re (inner 𝕜 (S (S x)) (((‖S‖ ^ 2 : ℝ) : 𝕜) • x)) =
        ‖S‖ ^ 2 * ‖S x‖ ^ 2 := by
      rw [inner_smul_right, RCLike.re_ofReal_mul]
      have : inner 𝕜 (S (S x)) x = inner 𝕜 (S x) (S x) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
      rw [this, inner_self_eq_norm_sq (𝕜 := 𝕜)]
    have e3 : ‖((‖S‖ ^ 2 : ℝ) : 𝕜) • x‖ = ‖S‖ ^ 2 * ‖x‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have e4 : ‖S (S x)‖ ≤ ‖S‖ * ‖S x‖ := S.le_opNorm _
    rw [e1, @norm_sub_sq 𝕜, e2, e3]
    nlinarith [norm_nonneg (S (S x)), norm_nonneg (S x), mul_nonneg hM (norm_nonneg (S x))]
  rcases hM.eq_or_lt with h0 | hpos
  · -- `S = 0`
    obtain ⟨x, hx⟩ := exists_ne (0 : 𝓗)
    have hk := key x
    have h5 := hbound x
    have hz : ‖S‖ ^ 2 * (‖S‖ ^ 2 * ‖x‖ ^ 2 - ‖S x‖ ^ 2) = 0 := by
      rw [← h0]
      ring
    rw [hz] at hk
    have h6 : ‖(S * S - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((‖S‖ : 𝕜) ^ 2)) x‖ = 0 :=
      pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hk (sq_nonneg _))
    rw [h6] at h5
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith
  · -- choose `x` with `‖S x‖` close to `‖S‖ ‖x‖`
    set M := ‖S‖ with hMdef
    have hη : 0 < min M (c ^ 2 / (4 * M ^ 3)) := lt_min hpos (by positivity)
    set η := min M (c ^ 2 / (4 * M ^ 3)) with hηdef
    have hηM : η ≤ M := min_le_left _ _
    have hηc : η ≤ c ^ 2 / (4 * M ^ 3) := min_le_right _ _
    obtain ⟨x, hx⟩ := S.exists_mul_lt_of_lt_opNorm (r := M - η) (by linarith) (by linarith)
    have hxpos : 0 < ‖x‖ := by
      by_contra h
      have : ‖x‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg x)
      rw [this, norm_eq_zero.mp this, map_zero, norm_zero, mul_zero] at hx
      exact lt_irrefl _ hx
    have h5 := hbound x
    have h6 := key x
    have h7 : (M - η) ^ 2 * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 := by
      have : 0 ≤ (M - η) * ‖x‖ := mul_nonneg (by linarith) (norm_nonneg x)
      nlinarith
    have h8 : c ^ 2 * ‖x‖ ^ 2 ≤ M ^ 2 * (M ^ 2 * ‖x‖ ^ 2 - ‖S x‖ ^ 2) := by
      have : (c * ‖x‖) ^ 2 ≤
          ‖(S * S - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((M : 𝕜) ^ 2)) x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h5 2
      nlinarith
    -- `M² (M² - (M - η)²) ‖x‖² ≤ 2 M³ η ‖x‖² ≤ c²/2 ‖x‖²`
    have h9 : M ^ 2 * (M ^ 2 * ‖x‖ ^ 2 - ‖S x‖ ^ 2) ≤ 2 * M ^ 3 * η * ‖x‖ ^ 2 := by
      have : M ^ 2 * ‖x‖ ^ 2 - ‖S x‖ ^ 2 ≤ 2 * M * η * ‖x‖ ^ 2 := by nlinarith [sq_nonneg η]
      nlinarith [sq_nonneg M]
    have h10 : 2 * M ^ 3 * η ≤ c ^ 2 / 2 := by
      have : η * (4 * M ^ 3) ≤ c ^ 2 := by
        rwa [le_div_iff₀ (by positivity)] at hηc
      nlinarith
    have h11 : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h10 h11.le, mul_pos (pow_pos hc 2) h11]

/-- If no real number at distance less than `ρ` from the real number `c` is in the spectrum of
the self-adjoint operator `T`, then `T - c` is bounded below by `ρ`. -/
theorem le_norm_apply_sub_smul_of_forall_notMem_spectrum {T : 𝓗 →L[𝕜] 𝓗} (hT : IsSelfAdjoint T)
    {c ρ : ℝ} (hρ : 0 < ρ) (h : ∀ μ : ℝ, |μ - c| < ρ → (μ : 𝕜) ∉ spectrum 𝕜 T) (v : 𝓗) :
    ρ * ‖v‖ ≤ ‖T v - (c : 𝕜) • v‖ := by
  rcases subsingleton_or_nontrivial 𝓗 with hsub | hnt
  · rw [Subsingleton.elim v 0]
    simp
  have hc : (c : 𝕜) ∉ spectrum 𝕜 T := h c (by rwa [sub_self, abs_zero])
  rw [spectrum.mem_iff, not_not] at hc
  -- the resolvent `R` of `T` at `c`
  obtain ⟨u, hu⟩ := hc.neg
  rw [neg_sub] at hu
  set R : 𝓗 →L[𝕜] 𝓗 := (↑u⁻¹ : 𝓗 →L[𝕜] 𝓗) with hRdef
  have hRu : R * (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜)) = 1 := by
    rw [← hu, hRdef, Units.inv_mul]
  have huR : (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜)) * R = 1 := by
    rw [← hu, hRdef, Units.mul_inv]
  have hsa : IsSelfAdjoint (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜)) := by
    exact hT.sub (IsSelfAdjoint.algebraMap _ (RCLike.conj_ofReal c))
  have hR : IsSelfAdjoint R := by
    have h1 : star R * (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜)) = 1 := by
      have := congrArg star huR
      rwa [star_mul, hsa.star_eq, star_one] at this
    calc star R = star R * ((T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜)) * R) := by
          rw [huR, mul_one]
      _ = R := by rw [← mul_assoc, h1, one_mul]
  obtain ⟨ν, hν, hνR⟩ := exists_abs_eq_norm_and_mem_spectrum hR
  have hν0 : ν ≠ 0 := by
    rintro rfl
    rw [spectrum.mem_iff, RCLike.ofReal_zero, map_zero, zero_sub] at hνR
    exact hνR (u⁻¹).isUnit.neg
  -- `c + ν⁻¹` is in the spectrum of `T`
  have hmem : ((c + ν⁻¹ : ℝ) : 𝕜) ∈ spectrum 𝕜 T := by
    rw [spectrum.mem_iff]
    intro hunit
    apply (spectrum.mem_iff.mp hνR)
    have hfac : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (ν : 𝕜) - R =
        (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (-(ν : 𝕜)) * R) *
          (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((c + ν⁻¹ : ℝ) : 𝕜) - T) := by
      have e1 : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((c + ν⁻¹ : ℝ) : 𝕜) - T =
          algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((ν : 𝕜)⁻¹) - (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜)) := by
        rw [RCLike.ofReal_add, RCLike.ofReal_inv, map_add]
        abel
      have e2 : R * algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((ν : 𝕜)⁻¹) =
          algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((ν : 𝕜)⁻¹) * R := (Algebra.commutes _ _).symm
      have hνk : (ν : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hν0
      rw [e1, mul_sub, mul_assoc, mul_assoc, hRu, e2, ← mul_assoc, ← map_mul, neg_mul,
        mul_inv_cancel₀ hνk, map_neg, map_one, neg_mul, one_mul, mul_one, map_neg]
      abel
    rw [hfac]
    refine (IsUnit.mul ?_ (u⁻¹).isUnit).mul hunit
    exact (IsUnit.mk0 _ (neg_ne_zero.mpr (RCLike.ofReal_ne_zero.mpr hν0))).map _
  have hνρ : ρ ≤ |ν⁻¹| := by
    by_contra hlt
    exact h (c + ν⁻¹) (by rwa [add_sub_cancel_left, ← not_le]) hmem
  have hRnorm : ‖R‖ ≤ ρ⁻¹ := by
    rw [← hν, ← inv_inv |ν|, ← abs_inv]
    exact inv_anti₀ hρ hνρ
  have h1 : R (T v - (c : 𝕜) • v) = v := by
    have : (R * (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (c : 𝕜))) v = v := by
      rw [hRu]
      rfl
    rw [Algebra.algebraMap_eq_smul_one] at this
    exact this
  have h2 : ‖v‖ ≤ ρ⁻¹ * ‖T v - (c : 𝕜) • v‖ := by
    conv_lhs => rw [← h1]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _))
  rwa [inv_mul_eq_div, le_div_iff₀ hρ, mul_comm] at h2

/-- If zero is the only real number of absolute value less than `ε` that may lie in the spectrum
of the self-adjoint operator `A`, then `A` is bounded below by `ε` on the orthogonal complement
of its kernel. -/
theorem le_norm_apply_of_mem_orthogonal_ker {A : 𝓗 →L[𝕜] 𝓗} (hA : IsSelfAdjoint A) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ μ : ℝ, μ ≠ 0 → |μ| < ε → (μ : 𝕜) ∉ spectrum 𝕜 A) {v : 𝓗}
    (hv : v ∈ (LinearMap.ker (A : 𝓗 →ₗ[𝕜] 𝓗))ᗮ) : ε * ‖v‖ ≤ ‖A v‖ := by
  have hAA : IsSelfAdjoint (A * A) := (hA.commute_iff hA).mp (Commute.refl A)
  -- the spectrum of `A * A` does not meet `(0, ε ^ 2)`
  have hspec : ∀ κ : ℝ, |κ - ε ^ 2 / 2| < ε ^ 2 / 2 → (κ : 𝕜) ∉ spectrum 𝕜 (A * A) := by
    intro κ hκ
    rw [abs_lt] at hκ
    have hκ0 : 0 < κ := by linarith
    have hκε : κ < ε ^ 2 := by linarith
    set m := Real.sqrt κ with hm
    have hm0 : 0 < m := Real.sqrt_pos.mpr hκ0
    have hmm : m * m = κ := Real.mul_self_sqrt hκ0.le
    have hmε : m < ε := by
      by_contra hle
      have : ε * ε ≤ m * m := mul_self_le_mul_self hε.le (not_lt.mp hle)
      nlinarith
    have h1 := h m hm0.ne' (by rwa [abs_of_pos hm0])
    have h2 := h (-m) (neg_ne_zero.mpr hm0.ne') (by rwa [abs_neg, abs_of_pos hm0])
    rw [spectrum.mem_iff, not_not] at h1 h2 ⊢
    have hcomm : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (m : 𝕜) * A = A * algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (m : 𝕜) :=
      Algebra.commutes _ _
    have hfac : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (κ : 𝕜) - A * A =
        -((algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (m : 𝕜) - A) *
          (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((-m : ℝ) : 𝕜) - A)) := by
      rw [← hmm, RCLike.ofReal_mul, map_mul, RCLike.ofReal_neg, map_neg]
      simp only [sub_mul, mul_sub, mul_neg, hcomm]
      abel
    rw [hfac]
    exact (h1.mul h2).neg
  -- `A` is bounded below on its range
  have hrange : ∀ u : 𝓗, ε * ‖A u‖ ≤ ‖A (A u)‖ := by
    intro u
    have h1 := le_norm_apply_sub_smul_of_forall_notMem_spectrum hAA (by positivity) hspec u
    have h2 : (ε ^ 2 / 2 * ‖u‖) ^ 2 ≤ ‖(A * A) u - ((ε ^ 2 / 2 : ℝ) : 𝕜) • u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have e2 : RCLike.re (inner 𝕜 ((A * A) u) (((ε ^ 2 / 2 : ℝ) : 𝕜) • u)) =
        ε ^ 2 / 2 * ‖A u‖ ^ 2 := by
      rw [inner_smul_right, RCLike.re_ofReal_mul]
      have : inner 𝕜 ((A * A) u) u = inner 𝕜 (A u) (A u) := by
        have e : (A * A) u = A (A u) := rfl
        rw [e, ← ContinuousLinearMap.adjoint_inner_right A (A u) u, hA.adjoint_eq]
      rw [this, inner_self_eq_norm_sq (𝕜 := 𝕜)]
    have e3 : ‖((ε ^ 2 / 2 : ℝ) : 𝕜) • u‖ = ε ^ 2 / 2 * ‖u‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    rw [@norm_sub_sq 𝕜, e2, e3] at h2
    have h3 : (ε * ‖A u‖) ^ 2 ≤ ‖A (A u)‖ ^ 2 := by
      have : (A * A) u = A (A u) := rfl
      rw [this] at h2
      nlinarith
    exact le_of_sq_le_sq h3 (norm_nonneg _)
  -- extend to the closure of the range, which is the orthogonal complement of the kernel
  have hclosed : IsClosed {w : 𝓗 | ε * ‖w‖ ≤ ‖A w‖} :=
    isClosed_le (continuous_const.mul continuous_norm) (A.continuous.norm)
  have hsub : ((LinearMap.range (A : 𝓗 →ₗ[𝕜] 𝓗)).topologicalClosure : Set 𝓗) ⊆
      {w : 𝓗 | ε * ‖w‖ ≤ ‖A w‖} := by
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ hclosed
    rintro _ ⟨u, rfl⟩
    exact hrange u
  apply hsub
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ContinuousLinearMap.orthogonal_range,
    hA.adjoint_eq]
  exact hv

/-- A real number which is isolated from the rest of the spectrum of the self-adjoint operator
`T` and is not an eigenvalue of `T` is not in the spectrum of `T`. -/
theorem notMem_spectrum_of_eigenspace_eq_bot {T : 𝓗 →L[𝕜] 𝓗} (hT : IsSelfAdjoint T) {μ ε : ℝ}
    (hε : 0 < ε) (h : ∀ ν : ℝ, ν ≠ μ → |ν - μ| < ε → (ν : 𝕜) ∉ spectrum 𝕜 T)
    (hμ : End.eigenspace (T : End 𝕜 𝓗) (μ : 𝕜) = ⊥) : (μ : 𝕜) ∉ spectrum 𝕜 T := by
  set A : 𝓗 →L[𝕜] 𝓗 := T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (μ : 𝕜) with hAdef
  have hA : IsSelfAdjoint A := by
    exact hT.sub (IsSelfAdjoint.algebraMap _ (RCLike.conj_ofReal μ))
  have hshift : ∀ ν : ℝ, algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (ν : 𝕜) - A =
      algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((ν + μ : ℝ) : 𝕜) - T := by
    intro ν
    rw [hAdef, RCLike.ofReal_add, map_add]
    abel
  have hgap : ∀ ν : ℝ, ν ≠ 0 → |ν| < ε → (ν : 𝕜) ∉ spectrum 𝕜 A := by
    intro ν hν0 hνε
    have := h (ν + μ) (by intro h0; exact hν0 (by linarith)) (by rwa [add_sub_cancel_right])
    rwa [spectrum.mem_iff, ← hshift, ← spectrum.mem_iff] at this
  have hker : LinearMap.ker (A : 𝓗 →ₗ[𝕜] 𝓗) = ⊥ := by
    rw [← hμ, End.eigenspace_def]
    congr 1
  have hunit : IsUnit A := by
    refine isUnit_of_isSelfAdjoint_of_forall_le_norm hA hε fun v => ?_
    exact le_norm_apply_of_mem_orthogonal_ker hA hε hgap (by rw [hker]; simp)
  rw [spectrum.mem_iff, not_not]
  have : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (μ : 𝕜) - T = -A := by
    rw [hAdef]
    abel
  rw [this]
  exact hunit.neg

end ContinuousLinearMap
