/-
Elements of the Lie algebras of the multiplicative and the additive group.
-/
import Canon.AffineGroup.GaugeTransform
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Some Lie algebra valued forms

* `LieForms.scaledForm ξ s`: the form `s ξ` of an element `ξ` of the Lie algebra.
* `LieForms.eulerForm`, `LieForms.additiveForm`: the standard elements of the Lie algebras of
  `𝔾ₘ` and `𝔾ₐ`.
-/

noncomputable section

namespace LieForms

open AffineGroup

open scoped TensorProduct

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The element `s • ξ` of the forms with coefficients in `S`. -/
def scaledForm {S : Type} [CommRing S] [Algebra ℂ S] (ξ : lieForms ℂ H ℂ) (s : S) :
    lieForms ℂ H S :=
  ⟨LinearMap.mulLeft ℂ s ∘ₗ Algebra.linearMap ℂ S ∘ₗ ξ.1, fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      Algebra.linearMap_apply, ξ.2 a b, map_add, map_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring⟩

section Multiplicative

open LaurentPolynomial

/-- The element of `Lie 𝔾ₘ` with value `1` on the coordinate. -/
def eulerForm : lieForms ℂ ℂ[T;T⁻¹] ℂ :=
  ⟨(Finsupp.linearCombination ℂ fun n : ℤ => (n : ℂ)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap, fun a b => by
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, Algebra.algebraMap_self,
        RingHom.id_apply]; ring
    | C_mul_T m c =>
      induction b using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, Algebra.algebraMap_self,
          RingHom.id_apply]; ring
      | C_mul_T n d =>
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.linearCombination_single, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply,
          Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Int.cast_add]
        ring⟩

theorem eulerForm_T : eulerForm.1 (T 1) = 1 := by
  change (Finsupp.linearCombination ℂ fun n : ℤ => (n : ℂ))
    (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)).coeff = 1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  simp

end Multiplicative

section Additive

open Polynomial

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- The element of `Lie 𝔾ₐ` with value `1` on the coordinate: `p ↦ p' (0)`. -/
def additiveForm : lieForms ℂ ℂ[X] ℂ :=
  ⟨(Polynomial.aeval (0 : ℂ)).toLinearMap ∘ₗ Polynomial.derivative, fun a b => by
    have hc : ∀ c : ℂ[X], Coalgebra.counit (R := ℂ) c = Polynomial.aeval (0 : ℂ) c :=
      fun _ => rfl
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Polynomial.derivative_mul, map_add, map_mul, hc, Algebra.algebraMap_self, RingHom.id_apply]
    ring⟩

end Additive

end LieForms

end
