import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Minus one as a sum of two squares of p-adic integers

For odd `ℓ` minus one is a sum of two squares of `ℓ`-adic integers, so that the quaternions over the
`ℓ`-adic integers are the matrices of size two.
-/

namespace ComplementaryLemmas.PadicSquares

/-- Minus one is a sum of two squares of `ℓ`-adic integers for odd `ℓ`. -/
theorem exists_sq_add_sq (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) :
    ∃ a b : ℤ_[ℓ], a ^ 2 + b ^ 2 = -1 := by
  have hn (x : ℤ_[ℓ]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PadicInt.not_isUnit_iff]
  have key (a b : ℤ_[ℓ]) (ha : PadicInt.toZMod a ≠ 0)
      (h : PadicInt.toZMod a ^ 2 + PadicInt.toZMod b ^ 2 = -1) :
      ∃ z : ℤ_[ℓ], z ^ 2 + b ^ 2 = -1 := by
    let F : Polynomial ℤ_[ℓ] := .X ^ 2 + .C (b ^ 2 + 1)
    have h1 : ‖F.aeval a‖ < 1 := (hn _).2 (by
      simp [F]
      linear_combination h)
    have h3 : ‖F.derivative.aeval a‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h3 => ?_)
      rw [hn] at h3
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
        Polynomial.derivative_X_pow] at h3
      have h4 : (2 : ZMod ℓ) * PadicInt.toZMod a = 0 := by simpa [map_ofNat] using h3
      obtain h5 | h5 := mul_eq_zero.1 h4
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).1
          ((ZMod.natCast_eq_zero_iff 2 ℓ).1 h5))
      · exact ha h5
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := a) (by rwa [h3, one_pow])
    refine ⟨z, ?_⟩
    simp [F] at hz
    linear_combination hz
  obtain ⟨a, b, h⟩ := ZMod.sq_add_sq ℓ (-1)
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ)) a
  obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ)) b
  by_cases ha : PadicInt.toZMod a = 0
  · have hb : PadicInt.toZMod b ≠ 0 := fun hb => by simp [ha, hb] at h
    obtain ⟨z, hz⟩ := key b a hb (by rw [add_comm, h])
    exact ⟨z, a, hz⟩
  · obtain ⟨z, hz⟩ := key a b ha h
    exact ⟨z, b, hz⟩

end ComplementaryLemmas.PadicSquares
