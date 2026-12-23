import Canon.AlgebraicGeometry.Group.TorusFunctionField
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Sums of characters on the torus of a lattice

Facts on the rational functions of the torus `X_Λ` of a free abelian group `Λ` which are sums
of characters: the elements of `ℕ[Λ]`, through the maps `ℕ[Λ] → ℤ[Λ] → ℚ(X_Λ)`.

* `toFunctionField_injective`: a regular function is determined by its rational function.
* `natSum`: the rational function of a sum of characters; it is injective, so that a non-empty
  sum of characters is a non-zero rational function.
* `count`: the number of characters of a sum, counted with multiplicities, the value of the sum
  at the unit point of the torus. It is a homomorphism of semirings and it is zero only on the
  empty sum.
-/

namespace AlgebraicGeometry.torusOfLattice

open AddMonoidAlgebra

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- A free abelian group has unique sums. -/
theorem uniqueSums : UniqueSums Λ :=
  .of_injective_addHom ⟨Module.Free.chooseBasis ℤ Λ |>.repr, map_add _⟩
    (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance

/-- A regular function on the torus is determined by the rational function that it gives. -/
theorem toFunctionField_injective : Function.Injective (toFunctionField Λ) :=
  haveI := isDomain_functions Λ
  letI := instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
  haveI := functionField_isFractionRing_of_affine (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
  IsFractionRing.injective (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
    (Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))).functionField

/-- The rational function of a sum of characters: the composite `ℕ[Λ] → ℤ[Λ] → ℚ(X_Λ)`. An
element of `ℕ[Λ]` is a finite sum of characters `X_v`, with multiplicities. -/
noncomputable def natSum : AddMonoidAlgebra ℕ Λ →+* (torusOfLattice Λ).X.left.functionField :=
  (toFunctionField Λ).comp (mapRingHom Λ (Nat.castRingHom ℤ))

theorem natSum_apply (a : AddMonoidAlgebra ℕ Λ) :
    natSum Λ a = toFunctionField Λ (mapRingHom Λ (Nat.castRingHom ℤ) a) :=
  rfl

/-- The sum with the one term `X_v` is the character `X_v`. -/
theorem natSum_single_one (v : Λ) :
    natSum Λ (single v 1) = toFunctionField Λ (single v 1) := by
  rw [natSum_apply, mapRingHom_single]
  rfl

/-- A sum of characters is determined by its rational function. -/
theorem natSum_injective : Function.Injective (natSum Λ) := by
  refine (toFunctionField_injective Λ).comp fun a b h => ?_
  ext v
  have h1 := congrArg (fun x => x.coeff v) h
  simpa [coeff_mapRingHom] using h1

variable {Λ}

/-- A non-empty sum of characters is a non-zero rational function. -/
theorem natSum_ne_zero {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) : natSum Λ a ≠ 0 := fun h =>
  ha (natSum_injective Λ (h.trans (map_zero _).symm))

omit [Module.Free ℤ Λ] in
/-- If a sum of two sums of characters is empty, the first one is empty. -/
theorem eq_zero_of_add_eq_zero {a b : AddMonoidAlgebra ℕ Λ} (h : a + b = 0) : a = 0 := by
  ext v
  have h1 := congrArg (fun x => x.coeff v) h
  simp only [coeff_add, Finsupp.add_apply, coeff_zero, Finsupp.zero_apply] at h1 ⊢
  omega

/-- The product of two non-empty sums of characters is non-empty. -/
theorem mul_ne_zero_nat {a b : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  haveI := uniqueSums Λ
  mul_ne_zero ha hb

variable (Λ)

/-- The number of characters of a sum, counted with multiplicities: the value of the sum at
the unit point of the torus, where every character takes the value `1`. -/
noncomputable def count : AddMonoidAlgebra ℕ Λ →+* ℕ :=
  (lift ℕ ℕ Λ (1 : Multiplicative Λ →* ℕ) : AddMonoidAlgebra ℕ Λ →+* ℕ)

omit [Module.Free ℤ Λ] in
@[simp]
theorem count_single (v : Λ) (n : ℕ) : count Λ (single v n) = n := by
  simp [count]

variable {Λ}

omit [Module.Free ℤ Λ] in
/-- Only the empty sum has no character. -/
theorem eq_zero_of_count_eq_zero {a : AddMonoidAlgebra ℕ Λ} (h : count Λ a = 0) : a = 0 := by
  have h1 : a.coeff.sum (fun _ n => n) = 0 := by
    have h2 : count Λ a = a.coeff.sum fun v n => n • (1 : Multiplicative Λ →* ℕ) (.ofAdd v) :=
      lift_apply _ _
    rw [h2] at h
    simpa using h
  ext v
  by_contra hv
  have h3 : a.coeff v ≤ a.coeff.sum (fun _ n => n) :=
    Finset.single_le_sum (f := fun w => a.coeff w) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 hv)
  rw [h1] at h3
  exact hv (Nat.le_zero.1 h3)

end AlgebraicGeometry.torusOfLattice
