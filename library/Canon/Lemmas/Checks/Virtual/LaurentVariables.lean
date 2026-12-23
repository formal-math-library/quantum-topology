/-
The two variables of the generalised Alexander polynomial are those of a ring of Laurent
polynomials.
-/
import Canon.Virtual.GeneralizedAlexander
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The variables `s` and `t`

The monomials `sⁱ tʲ` are a basis of the ring of the generalised Alexander polynomial over the
integers, and this ring is that of the Laurent polynomials in `s` over the Laurent polynomials in
`t`.

## Main results

* `Checks.LaurentVariables.exists_basis`: the monomials.
* `Checks.LaurentVariables.existsUnique_ringEquiv`: Laurent polynomials twice.
-/

open LaurentPolynomial Virtual

namespace Checks.LaurentVariables

/-- The monomial `sⁱ tʲ` as an element of the group ring. -/
theorem zpow_mul_zpow (i j : ℤ) :
    ((sUnit ^ i * tUnit ^ j : AlexanderRingˣ) : AlexanderRing) =
      AddMonoidAlgebra.single (i, j) 1 := by
  have h : ∀ (x : ℤ × ℤ) (k : ℤ),
      (AddMonoidAlgebra.of ℤ (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd x) ^ k =
        (AddMonoidAlgebra.of ℤ (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd (k • x)) :=
    fun x k => by rw [ofAdd_zsmul, map_zpow]
  rw [sUnit, tUnit, h, h, ← map_mul, ← ofAdd_add]
  simp [MonoidHom.coe_toHomUnits]

/-- **The monomials `sⁱ tʲ` are a basis** of `ℤ[s, s⁻¹, t, t⁻¹]` over the integers. -/
theorem exists_basis : ∃ b : Module.Basis (ℤ × ℤ) ℤ AlexanderRing,
    ∀ i j, b (i, j) = ((sUnit ^ i * tUnit ^ j : AlexanderRingˣ) : AlexanderRing) :=
  ⟨AddMonoidAlgebra.basis (ℤ × ℤ) ℤ, fun i j => (zpow_mul_zpow i j).symm⟩

/-- A ring homomorphism is determined by the images of `s` and `t`. -/
theorem ringHom_ext {R : Type*} [Ring R] {f g : AlexanderRing →+* R}
    (hs : f sUnit = g sUnit) (ht : f tUnit = g tUnit) : f = g := by
  refine AddMonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun x => ?_)
  have hs' : Units.map f.toMonoidHom sUnit = Units.map g.toMonoidHom sUnit := Units.ext hs
  have ht' : Units.map f.toMonoidHom tUnit = Units.map g.toMonoidHom tUnit := Units.ext ht
  have h := congrArg Units.val (congrArg₂ (· * ·) (congrArg (· ^ x.toAdd.1) hs')
    (congrArg (· ^ x.toAdd.2) ht'))
  simp only [← map_zpow, ← map_mul, Units.coe_map] at h
  rwa [zpow_mul_zpow] at h

/-- **Laurent polynomials in `s` over the Laurent polynomials in `t`.** -/
theorem existsUnique_ringEquiv : ∃! e : AlexanderRing ≃+* ℤ[T;T⁻¹][T;T⁻¹],
    e sUnit = T 1 ∧ e tUnit = C (T 1) := by
  have hs := zpow_mul_zpow 1 0
  have ht := zpow_mul_zpow 0 1
  rw [zpow_one, zpow_zero, mul_one] at hs
  rw [zpow_one, zpow_zero, one_mul] at ht
  have h : AddMonoidAlgebra.curryRingEquiv (sUnit : AlexanderRing) = (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ∧
      AddMonoidAlgebra.curryRingEquiv (tUnit : AlexanderRing) = (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) := by
    rw [hs, ht, AddMonoidAlgebra.curryRingEquiv_single, AddMonoidAlgebra.curryRingEquiv_single]
    exact ⟨rfl, rfl⟩
  refine ⟨AddMonoidAlgebra.curryRingEquiv, h, fun e he => RingEquiv.ext fun x => ?_⟩
  exact RingHom.congr_fun (ringHom_ext (f := (e : AlexanderRing →+* ℤ[T;T⁻¹][T;T⁻¹]))
    (g := (AddMonoidAlgebra.curryRingEquiv : AlexanderRing ≃+* ℤ[T;T⁻¹][T;T⁻¹]))
    (he.1.trans h.1.symm) (he.2.trans h.2.symm)) x

end Checks.LaurentVariables
