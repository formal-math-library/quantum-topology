import Canon.Algebra.MonoidAlgebra.IntegralGroupRing
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Tests for the integral group ring
-/

namespace IntegralGroupRingSanity

open MonoidAlgebra

variable {π : Type*} [Group π]

/-- The product of two basis elements with integer coefficients: `(m g)(n h) = (m n)(g h)`. -/
theorem single_mul_single_eq (g h : π) (m n : ℤ) :
    (single g m * single h n : IntegralGroupRing π) = single (g * h) (m * n) :=
  single_mul_single g h m n

/-- The unit of `ℤπ` is the basis element of the identity of `π`. -/
theorem one_eq_single : (1 : IntegralGroupRing π) = single 1 1 := one_def

/-- The general product: `(∑ m_i g_i)(∑ n_j h_j) = ∑ (m_i n_j)(g_i h_j)`, for finite families. -/
theorem sum_mul_sum_eq {ι κ : Type*} (s : Finset ι) (t : Finset κ) (g : ι → π) (h : κ → π)
    (m : ι → ℤ) (n : κ → ℤ) :
    ((∑ i ∈ s, single (g i) (m i)) * ∑ j ∈ t, single (h j) (n j) : IntegralGroupRing π) =
      ∑ i ∈ s, ∑ j ∈ t, single (g i * h j) (m i * n j) := by
  simp only [Finset.sum_mul_sum, single_mul_single]

/-- Every element of `ℤπ` is the finite integer combination of the elements of `π` given by its
coefficients. -/
theorem eq_sum_single (x : IntegralGroupRing π) :
    x = ∑ g ∈ x.coeff.support, single g (x.coeff g) := by
  conv_lhs => rw [← sum_coeff_single x]
  rfl

/-- The elements of `π` are linearly independent over `ℤ` in `ℤπ`: an integer combination of
distinct group elements vanishes only if all coefficients do. -/
theorem single_left_injective_coeff (x y : IntegralGroupRing π) (h : x.coeff = y.coeff) : x = y :=
  MonoidAlgebra.ext (by rw [h])

/-- The coefficient of `g` in the basis element of `h` is `1` if `g = h` and `0` otherwise. -/
theorem coeff_of [DecidableEq π] (g h : π) :
    (of ℤ π h : IntegralGroupRing π).coeff g = if h = g then 1 else 0 := by
  rw [of_apply, coeff_single, Finsupp.single_apply]

/-- Distinct elements of `π` give distinct elements of `ℤπ`. -/
theorem of_injective_int : Function.Injective (of ℤ π : π → IntegralGroupRing π) :=
  MonoidAlgebra.of_injective

/-- The map `π → ℤπ` is multiplicative. -/
theorem of_mul (g h : π) : (of ℤ π (g * h) : IntegralGroupRing π) = of ℤ π g * of ℤ π h :=
  map_mul _ g h

/-- The universal property: a homomorphism from `π` to the multiplicative monoid of a ring `A`
extends to exactly one ring homomorphism `ℤπ → A`. -/
theorem existsUnique_ringHom {A : Type*} [Ring A] (f : π →* A) :
    ∃! F : IntegralGroupRing π →+* A, ∀ g, F (of ℤ π g) = f g := by
  refine ⟨(lift ℤ A π f : MonoidAlgebra ℤ π →ₐ[ℤ] A), fun g => by simp [of_apply], ?_⟩
  intro F hF
  have : (F.toIntAlgHom : MonoidAlgebra ℤ π →ₐ[ℤ] A) = lift ℤ A π f := by
    apply (lift ℤ A π).symm.injective
    ext g
    simp only [Equiv.symm_apply_apply]
    exact hF g
  exact RingHom.ext fun x => congrArg (fun G : MonoidAlgebra ℤ π →ₐ[ℤ] A => G x) this

/-- The augmentation `ℤπ → ℤ`, the ring homomorphism with `g ↦ 1`, takes the sum of the
coefficients: here `ε(3 g - 5 h) = -2`. -/
theorem augmentation_value (g h : π) :
    lift ℤ ℤ π (1 : π →* ℤ) (single g 3 - single h 5 : IntegralGroupRing π) = -2 := by
  simp [lift_single]

/-- In the group ring of the group of order two, with generator `t`, the elements `1 + t` and
`1 - t` are nonzero zero divisors: `(1 + t)(1 - t) = 1 - t² = 0`. -/
theorem zero_divisors_cyclic_two :
    ((1 + single (Multiplicative.ofAdd (1 : ZMod 2)) 1) *
      (1 - single (Multiplicative.ofAdd (1 : ZMod 2)) 1) :
        IntegralGroupRing (Multiplicative (ZMod 2))) = 0 ∧
    (1 + single (Multiplicative.ofAdd (1 : ZMod 2)) 1 :
        IntegralGroupRing (Multiplicative (ZMod 2))) ≠ 0 ∧
    (1 - single (Multiplicative.ofAdd (1 : ZMod 2)) 1 :
        IntegralGroupRing (Multiplicative (ZMod 2))) ≠ 0 := by
  have ht : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have htt : (single (Multiplicative.ofAdd (1 : ZMod 2)) 1 *
      single (Multiplicative.ofAdd (1 : ZMod 2)) 1 :
        MonoidAlgebra ℤ (Multiplicative (ZMod 2))) = 1 := by
    rw [single_mul_single, ht, one_mul, one_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, one_mul, mul_sub, mul_one, htt]
    abel
  · intro h
    have := congrArg (fun x : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) => x.coeff 1) h
    simp [one_def, coeff_single, hne] at this
  · intro h
    have := congrArg (fun x : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) => x.coeff 1) h
    simp [one_def, coeff_single, hne] at this

/-- The group ring of the trivial group is `ℤ`: the augmentation is a bijection. -/
theorem trivial_group_bijective :
    Function.Bijective (lift ℤ ℤ (Multiplicative (ZMod 1)) (1 : Multiplicative (ZMod 1) →* ℤ)) := by
  constructor
  · intro x y h
    refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
    obtain rfl : g = 1 := Subsingleton.elim _ _
    have key : ∀ z : MonoidAlgebra ℤ (Multiplicative (ZMod 1)),
        lift ℤ ℤ (Multiplicative (ZMod 1)) 1 z = z.coeff 1 := by
      intro z
      induction z using MonoidAlgebra.induction_on with
      | of g => obtain rfl : g = 1 := Subsingleton.elim _ _; simp [of_apply, coeff_single]
      | add a b ha hb => simp [ha, hb]
      | smul r a ha => rw [map_smul, ha, coeff_smul, Finsupp.smul_apply]
    rw [← key, ← key, h]
  · intro n
    exact ⟨single 1 n, by simp [lift_single]⟩

/-- The group ring of a non-abelian group is not commutative: in `ℤ[S₃]` the two transpositions
`(0 1)` and `(1 2)` do not commute. -/
theorem not_commutative_symmetric_three :
    (single (Equiv.swap (0 : Fin 3) 1) 1 * single (Equiv.swap (1 : Fin 3) 2) 1 :
        IntegralGroupRing (Equiv.Perm (Fin 3))) ≠
      single (Equiv.swap (1 : Fin 3) 2) 1 * single (Equiv.swap (0 : Fin 3) 1) 1 := by
  rw [single_mul_single, single_mul_single]
  intro h
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  have := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) =>
    x.coeff (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) h
  simp [coeff_single, hne.symm] at this

end IntegralGroupRingSanity
