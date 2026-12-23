import Canon.Algebra.Ring.Elementary.Domain
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Quaternion

namespace RingDomainWideningIntegralDomain

open Quaternion

/-- The quaternion unit `i` in `ℍ[ℤ]`. -/
def qi : ℍ[ℤ] := QuaternionAlgebra.mk 0 1 0 0

/-- The quaternion unit `j` in `ℍ[ℤ]`. -/
def qj : ℍ[ℤ] := QuaternionAlgebra.mk 0 0 1 0

/-- In `ℍ[ℤ]` the units `i` and `j` do not commute: the `k`-coefficient of `i * j` is `1`, that
of `j * i` is `-1`. -/
theorem qi_mul_qj_ne : qi * qj ≠ qj * qi := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at hk
  norm_num [qi, qj] at hk

/-- The declaration at the instance: the integer quaternions `ℍ[ℤ]` form a domain (non-trivial,
and a product of non-zero elements is non-zero). -/
theorem isDomain_quaternion_int : IsDomain ℍ[ℤ] :=
  inferInstance

/-- The source's assumption fails at the instance: the multiplication of `ℍ[ℤ]` is not
commutative, since `i * j ≠ j * i`. -/
theorem not_forall_mul_comm_quaternion_int : ¬ ∀ a b : ℍ[ℤ], a * b = b * a :=
  fun h => qi_mul_qj_ne (h qi qj)

/-- The same failure, said of structures: no commutative ring structure on `ℍ[ℤ]` has the ring
of integer quaternions as its underlying ring. -/
theorem not_exists_commRing_quaternion_int :
    ¬ ∃ inst : CommRing ℍ[ℤ], inst.toRing = Quaternion.instRing := by
  rintro ⟨inst, hinst⟩
  have h1 := congrArg (fun S : Ring ℍ[ℤ] => S.toMul.mul qi qj) hinst
  have h2 := congrArg (fun S : Ring ℍ[ℤ] => S.toMul.mul qj qi) hinst
  have h3 : inst.toRing.toMul.mul qi qj = inst.toRing.toMul.mul qj qi :=
    @mul_comm _ inst.toCommMagma qi qj
  exact qi_mul_qj_ne (h1.symm.trans (h3.trans h2))

/-- The instance is no division ring: `2` is not a unit in `ℍ[ℤ]`, since the reduced norm is
multiplicative, so it sends a unit to a unit of `ℤ`, and the reduced norm of `2` is `4`. -/
theorem not_isUnit_two_quaternion_int : ¬ IsUnit (2 : ℍ[ℤ]) := by
  intro h
  have hn := h.map Quaternion.normSq
  have h4 : Quaternion.normSq (2 : ℍ[ℤ]) = 4 := by
    rw [Quaternion.normSq_def']
    show (2 : ℤ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 4
    norm_num
  rw [h4] at hn
  rcases Int.isUnit_iff.mp hn with h | h <;> omega

end RingDomainWideningIntegralDomain
