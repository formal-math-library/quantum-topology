/-
Extension of differential operators to localisations.
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Operators

/-!
# Differential operators and localisation

A differential operator on a localisation is determined by its values on the algebra, and in
coordinates every operator on the algebra extends to each localisation.

## Main results

* `DerivedGeometry.IsDifferentialOperatorLE.restrictScalars`: change of the algebra of scalars.
* `DerivedGeometry.IsDifferentialOperatorLE.eq_zero_of_localization`: uniqueness of extensions.
* `DerivedGeometry.CoordinateSystem.operator_localization`: the extension in coordinates.
-/

noncomputable section

open MvPolynomial

namespace DerivedGeometry

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

namespace IsDifferentialOperatorLE

variable {M N : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- An operator for the scalars of an `A`-algebra is one for the scalars of `A`. -/
theorem restrictScalars {B : Type*} [CommRing B] [Algebra k B] [Algebra A B] [Module B M]
    [IsScalarTower k B M] [IsScalarTower A B M] [Module B N] [IsScalarTower k B N]
    [IsScalarTower A B N] {n : ℕ} {P : M →ₗ[k] N} (hP : IsDifferentialOperatorLE B n P) :
    IsDifferentialOperatorLE A n P := by
  induction n generalizing P with
  | zero =>
    intro a m
    rw [← algebraMap_smul B a m, hP, algebraMap_smul]
  | succ n ih =>
    intro a
    have h : scalarCommutator P a = scalarCommutator P (algebraMap A B a) := by
      ext m
      simp
    rw [h]
    exact ih (hP _)

/-- An operator on a localisation that kills the algebra is zero, provided that the inverted
elements act injectively on the target. -/
theorem eq_zero_of_localization (S : Submonoid A) {B : Type*} [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsLocalization S B]
    (hS : ∀ s ∈ S, ∀ m : N, s • m = 0 → m = 0) {n : ℕ} {P : B →ₗ[k] N}
    (hP : IsDifferentialOperatorLE A n P) (h : ∀ a, P (algebraMap A B a) = 0) : P = 0 := by
  induction n generalizing P with
  | zero =>
    ext b
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S b
    refine hS s s.2 _ ?_
    rw [← hP, Algebra.smul_def, mul_comm]
    exact (congrArg P hs).trans (h a)
  | succ n ih =>
    have hlin : ∀ a b, P (a • b) = a • P b := fun a b => by
      have hz := ih (hP a) fun x => by
        rw [scalarCommutator_apply, h, Algebra.smul_def, ← map_mul, h, smul_zero, sub_zero]
      simpa [sub_eq_zero] using LinearMap.congr_fun hz b
    ext b
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S b
    refine hS s s.2 _ ?_
    rw [← hlin, Algebra.smul_def, mul_comm]
    exact (congrArg P hs).trans (h a)

end IsDifferentialOperatorLE

namespace CoordinateSystem

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A ι)
  (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  [IsLocalization S B]

/-- Constant-coefficient operators are compatible with localisation. -/
theorem derivEval_localization (p : MvPolynomial ι k) (a : A) :
    (c.localization S B).derivEval p (algebraMap A B a) = algebraMap A B (c.derivEval p a) := by
  induction p using MvPolynomial.induction_on generalizing a with
  | C r => simp [← MvPolynomial.algebraMap_eq, Algebra.smul_def, IsScalarTower.algebraMap_apply k A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, deriv_localization]

/-- The operator with the localised coefficients extends the operator. -/
theorem operator_localization (p : MvPolynomial ι A) (a : A) :
    (c.localization S B).operator (MvPolynomial.map (algebraMap A B) p) (algebraMap A B a) =
      algebraMap A B (c.operator p a) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    simp [map_monomial, derivMonomial, derivEval_localization, Algebra.smul_def]
  | add p q hp hq => simp [hp, hq]

end CoordinateSystem

end DerivedGeometry
