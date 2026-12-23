import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# Halves over a group of exponent two

In the integral group ring of a group of exponent two, such as the four-group, the square of `h - 1`
is twice `1 - h`. The product `(s - 1) * (t - 1)` for two elements `s ≠ t` other than `1` is not
divisible by two.

## Main results

* `GroupRing.exists_half`: these facts about a half in the ring of fractions.
-/

namespace GroupRing

/-- In the ring of fractions of the integral group ring of a group of exponent two, a half becomes
integral after multiplication by the square of any `h - 1`, but not after multiplication by the
product of `s - 1` and `t - 1` for two elements `s ≠ t` other than `1`. -/
theorem exists_half {H : Type*} [CommGroup H] (hH : ∀ h : H, h * h = 1) {s t : H} (hs : s ≠ 1)
    (ht : t ≠ 1) (hst : s ≠ t) : ∃ q : FractionRing (MonoidAlgebra ℤ H),
    (∀ h : H, q * algebraMap _ _ ((MonoidAlgebra.of ℤ H h - 1) ^ 2) ∈
      (algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))).range) ∧
    q * algebraMap _ _ ((MonoidAlgebra.of ℤ H s - 1) * (MonoidAlgebra.of ℤ H t - 1)) ∉
      (algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))).range := by
  have h2 : (2 : MonoidAlgebra ℤ H) ∈ nonZeroDivisors (MonoidAlgebra ℤ H) := by
    refine mem_nonZeroDivisors_iff_right.2 fun x hx ↦ MonoidAlgebra.ext (Finsupp.ext fun h ↦ ?_)
    have := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff hx) h
    rw [mul_two, MonoidAlgebra.coeff_add, Finsupp.add_apply] at this
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  let q : FractionRing (MonoidAlgebra ℤ H) := IsLocalization.mk' _ 1 ⟨2, h2⟩
  have hq (x : MonoidAlgebra ℤ H) : q * algebraMap _ _ (2 * x) = algebraMap _ _ x := by
    have := IsLocalization.mk'_spec (FractionRing (MonoidAlgebra ℤ H)) 1
      (⟨2, h2⟩ : nonZeroDivisors (MonoidAlgebra ℤ H))
    rw [map_mul, ← mul_assoc, this, map_one, one_mul]
  refine ⟨q, fun h ↦ ⟨1 - MonoidAlgebra.of ℤ H h, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [← hq]
    have := congrArg (MonoidAlgebra.of ℤ H) (hH h)
    rw [map_mul, map_one] at this
    congr 2
    linear_combination -this
  · have h : 2 * x = (MonoidAlgebra.of ℤ H s - 1) * (MonoidAlgebra.of ℤ H t - 1) := by
      refine IsFractionRing.injective (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H)) ?_
      rw [map_mul _ 2, hx, mul_left_comm, ← map_mul, hq]
    have hst' : s * t ≠ 1 := fun h ↦ hst (mul_right_cancel (h.trans (hH t).symm))
    have := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h) 1
    rw [two_mul, sub_mul, one_mul, mul_sub, mul_one, ← map_mul] at this
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, hs, ht, hst']
      at this
    omega

end GroupRing
