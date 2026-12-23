/-
Exchanges with the vacuum.
-/
import Canon.Lemmas.Anyon.Antiparticle

/-!
# Exchanges with the vacuum

For unitary F-symbols that satisfy the pentagon equation, on fusion rules whose vacuum fuses
with a label `x` to `x` only, the associativity relation of three vacuum lines is trivial. If
moreover the R-symbols satisfy the hexagon equations with them, then the exchange of the vacuum
with itself is trivial, and so is the double
exchange of a label with the vacuum (Kitaev's (210), in the form that does not depend on the
basis vectors of the fusion spaces): the hexagon equations for a label and two vacuum lines
express the exchange of the label with the vacuum, in either order, by the same F-symbols.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ} {one : M}

/-- The associativity relation of three vacuum lines is trivial. -/
theorem associator_vacuum (hP : Pentagon N F) (hU : Unitary N F)
    (h1 : ∀ x s, N one x s → s = x) (h11 : N one one one) :
    F one one one one one one = 1 := by
  have hn := norm_eq_one_of_unitary_of_unique hU h11 h11 h11 h11 fun f' _ h => h1 one f' h
  have h0 : F one one one one one one ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have key := hP one one one one one one one one one h11 h11 h11 h11 h11 h11
  rw [if_pos h11, Finset.sum_eq_single one
    (fun r _ hr => if_neg fun h => hr (h1 one r h.1))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h11, h11, h11⟩] at key
  exact (mul_left_cancel₀ (mul_ne_zero h0 h0) (key.symm.trans (mul_one _).symm))

/-- The exchange of the vacuum with itself is trivial. -/
theorem exchange_vacuum_vacuum (hP : Pentagon N F) (hU : Unitary N F) (hH : Hexagon N F R)
    (h1 : ∀ x s, N one x s → s = x) (h11 : N one one one) : R one one one = 1 := by
  have h0 : R one one one ≠ 0 := (hH.1 one one one h11).2
  have key := hH.2.1 one one one one one one h11 h11 h11 h11
  rw [Finset.sum_eq_single one
    (fun r _ hr => if_neg fun h => hr (h1 one r h.1))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h11, h11⟩,
    associator_vacuum hP hU h1 h11, mul_one, one_mul, mul_one] at key
  exact mul_right_cancel₀ h0 (key.trans (one_mul _).symm)

/-- The double exchange of a label with the vacuum is trivial. -/
theorem exchange_vacuum_mul (hU : Unitary N F) (hH : Hexagon N F R)
    (h1 : ∀ x s, N one x s → s = x) {a : M} (ha : N a one a) (ha' : N one a a) :
    R one a a * R a one a = 1 := by
  have h0 : R a one a ≠ 0 := (hH.1 a one a ha).2
  have h0' : R one a a ≠ 0 := (hH.1 one a a ha').2
  have hn := norm_eq_one_of_unitary_of_unique hU ha' ha ha' ha fun f' h _ => (h1 f' a h).symm
  have hF : F one a one a a a ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hi : (R one a a)⁻¹ ≠ 0 := inv_ne_zero h0'
  have key := hH.2.1 a one one a a a ha ha ha' ha'
  have key' := hH.2.2 a one one a a a ha ha ha' ha'
  rw [Finset.sum_eq_single one
    (fun r _ hr => if_neg fun h => hr (h1 one r h.1))
    (fun h => absurd (Finset.mem_univ _) h)] at key key'
  have h11 : N one one one := by
    by_contra hc
    rw [if_neg fun h => hc h.1] at key
    exact mul_ne_zero (mul_ne_zero h0 hF) h0 key
  rw [if_pos ⟨h11, ha⟩] at key key'
  have e : R a one a * F one a one a a a = (R one a a)⁻¹ * F one a one a a a := by
    have k1 : R a one a * F one a one a a a * R a one a =
        F one one a a one a * F a one one a a one * R a one a := by
      rw [key]
      ring
    have k2 : (R one a a)⁻¹ * F one a one a a a * (R one a a)⁻¹ =
        F one one a a one a * F a one one a a one * (R one a a)⁻¹ := by
      rw [key']
      ring
    rw [mul_right_cancel₀ h0 k1, mul_right_cancel₀ hi k2]
  rw [mul_right_cancel₀ hF e, mul_inv_cancel₀ h0']

end Anyon
