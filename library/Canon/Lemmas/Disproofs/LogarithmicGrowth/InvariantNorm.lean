/-
The absolute value of the quantum invariant of the tree of rings.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.KinkNorm
import Canon.Lemmas.Disproofs.LogarithmicGrowth.TangentGrowth
import Canon.Lemmas.Disproofs.LogarithmicGrowth.TreeTangent

/-!
# The quantum invariant of the tree of rings

At a root of unity `ζ` with `ζ ^ 2 = exp (πi / r)` the surgery formula of `sl₂` has on the tree of
rings an absolute value that is a power of `r` and of `sin (π / r)` times the sum of tangents
`tanSum r`; its value on the unknot with the framing `0` is here too.
-/

namespace Disproofs

open Finset QuantumGroup QuantumInvariant CartanDatum WRT.Lie
open scoped Manifold Real

/-- The number of the eigenvalues of the linking matrix of the tree of rings that are not zero. -/
noncomputable def treeRank : ℕ :=
  ((ReshetikhinTuraev.linkingMatrix treeWord).map (Int.cast : ℤ → ℝ)).posInertia +
    ((ReshetikhinTuraev.linkingMatrix treeWord).map (Int.cast : ℤ → ℝ)).negInertia

variable {r : ℕ} {ζ : ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The closure of the word without letters on one strand is the unknot with the framing `0`. -/
theorem isFramedClosure_nil : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
    (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
  obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
  refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
    fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
  rw [ReshetikhinTuraev.linkingMatrix_nil]
  rfl

theorem orderOf_pow_four (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r))) :
    orderOf (ζ ^ 4) = r :=
  (hζ.pow (by omega) (show 2 * (2 * r) = 4 * r by ring)).eq_orderOf.symm

/-- The sums of powers of `ζ` in the invariants of the unknots. -/
theorem sub_mul_sum_zpow (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r))) (k : ℕ) :
    ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) *
        ∑ j ∈ range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k)) =
      (ζ ^ 2) ^ ((k : ℤ) + 1) - (ζ ^ 2) ^ (-((k : ℤ) + 1)) := by
  have h1 := sub_mul_weightSum hr (hζ.ne_zero (by omega)) (hζ.pow (by omega) rfl) 1 k
  rw [one_mul] at h1
  rw [← h1, weightSum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The absolute value of the Kirby colour on the unknots with the framings `1` and `-1`. -/
theorem norm_kirbyValue_kink (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r)))
    (h : IsColourModule (typeA 1) ζ ρ col w₀) (b : Bool) :
    ‖IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool))‖ =
      √(32 * r) / ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ := by
  have h1 := zpow_sub_zpow_neg_ne_zero hr (hζ.pow (by omega) rfl)
  rw [kirbyValue_kink_typeA_one (hζ.ne_zero (by omega)) h, orderOf_pow_four hr hζ,
    eq_div_iff (norm_ne_zero_iff.2 h1), mul_comm,
    norm_mul_norm_kink hr hζ _ (sub_mul_sum_zpow hr hζ) b]

/-- The absolute value of the surgery formula on the tree of rings. -/
theorem norm_surgeryValue_treeWord (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r)))
    (hq : ζ ^ 2 = Complex.exp (π * Complex.I / r)) (h : IsColourModule (typeA 1) ζ ρ col w₀) :
    ‖IsValue.surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) treeWord‖ =
      65536 * r ^ 3 * |tanSum r| / ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ ^ 7 /
        (√(32 * r) / ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖) ^ treeRank := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hq' : IsPrimitiveRoot (ζ ^ 2) (2 * r) := hζ.pow (by omega) rfl
  have h1 := norm_ne_zero_iff.2 (zpow_sub_zpow_neg_ne_zero hr hq')
  unfold IsValue.surgeryValue
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_kirbyValue_kink hr hζ h,
    norm_kirbyValue_kink hr hζ h, ← pow_add, kirbyValue_treeWord h0 h, orderOf_pow_four hr hζ]
  congr 1
  have h2 := congrArg norm (treeSum_eq hr h0 hq')
  rw [eq_div_iff (pow_ne_zero _ h1), ← norm_pow, mul_comm, ← norm_mul, h2, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast, hq,
    norm_sum_tangent]
  norm_num

/-- The absolute value of the surgery formula on the unknot with the framing `0`. -/
theorem norm_surgeryValue_nil (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r)))
    (h : IsColourModule (typeA 1) ζ ρ col w₀) :
    ‖IsValue.surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([] : List (Fin (1 - 1) × Bool))‖ =
      8 * r / ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ ^ 2 := by
  have hq' : IsPrimitiveRoot (ζ ^ 2) (2 * r) := hζ.pow (by omega) rfl
  have h1 := norm_ne_zero_iff.2 (zpow_sub_zpow_neg_ne_zero hr hq')
  have h2 := congrArg norm (mul_sum_sq hr hq' _ (sub_mul_sum_zpow hr hζ))
  rw [surgeryValue_unknot_typeA_one (hζ.ne_zero (by omega)) h isFramedClosure_nil,
    orderOf_pow_four hr hζ, if_neg (lt_irrefl _), pow_zero, pow_zero, mul_one,
    div_one, eq_div_iff (pow_ne_zero _ h1), ← norm_pow, mul_comm, ← norm_mul]
  simp only [zero_mul, zpow_zero, one_mul]
  rw [h2, norm_neg, norm_mul, Complex.norm_natCast]
  norm_num

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
