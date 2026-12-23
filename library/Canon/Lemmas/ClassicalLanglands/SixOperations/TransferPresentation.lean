import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCoordinates
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Presentations of transfer bimodules in coordinates

For a surjection `φ : A → B` the operators from `A` to `B` are those of `A` followed by `φ`, and
the relations are the operators with coefficients in the kernel: the transfer bimodule of a closed
immersion is `D_A ⧸ I D_A`.  For a projection, that is coordinates on `B` of which the first ones
are those of `A`, they are the operators of `B` restricted along `φ`, and the relations are the
operators whose normal forms vanish with the fibre derivations set to zero: the transfer bimodule
is `D_B ⧸ ∑ D_B ∂ⱼ`.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_comp_operator_eq`,
  `DerivedGeometry.CoordinateSystem.comp_operator_eq_zero_iff`: closed immersions.
* `DerivedGeometry.CoordinateSystem.exists_operator_comp_eq`,
  `DerivedGeometry.CoordinateSystem.operator_comp_eq_zero_iff`: projections.
-/

noncomputable section

open MvPolynomial

namespace DerivedGeometry

namespace CoordinateSystem

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : Type*}
  (c : CoordinateSystem k A ι) (B : Type*) [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

/-- An operator of `A` followed by the structure map has the mapped coefficients. -/
theorem comp_operator (p : MvPolynomial ι A) :
    (IsScalarTower.toAlgHom k A B).toLinearMap ∘ₗ c.operator p =
      c.transferOperator B (MvPolynomial.map (algebraMap A B) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    ext x
    simp [transferOperator_monomial, operator_monomial, map_monomial, Algebra.smul_def]
  | add p q hp hq => rw [map_add, map_add, map_add, LinearMap.comp_add, hp, hq]

variable [CharZero k]

/-- Along a surjection every operator from `A` to `B` comes from an operator of `A`. -/
theorem exists_comp_operator_eq [Finite ι] (hφ : Function.Surjective (algebraMap A B)) {n : ℕ}
    {P : A →ₗ[k] B} (hP : IsDifferentialOperatorLE A n P) :
    ∃ p, (IsScalarTower.toAlgHom k A B).toLinearMap ∘ₗ c.operator p = P := by
  obtain ⟨q, rfl⟩ := c.exists_transferOperator_eq B hP
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ hφ q
  exact ⟨p, c.comp_operator B p⟩

/-- The relations: operators with coefficients in the kernel. -/
theorem comp_operator_eq_zero_iff (p : MvPolynomial ι A) :
    (IsScalarTower.toAlgHom k A B).toLinearMap ∘ₗ c.operator p = 0 ↔
      ∀ m, coeff m p ∈ RingHom.ker (algebraMap A B) := by
  rw [comp_operator, map_eq_zero_iff _ (c.transferOperator_injective B), MvPolynomial.ext_iff]
  simp [coeff_map, RingHom.mem_ker]

section Projection

variable {κ : Type*} (d : CoordinateSystem k B (ι ⊕ κ))
  (hd : ∀ i, d.coord (.inl i) = algebraMap A B (c.coord i))

omit [CharZero k]

include hd in
/-- The first coordinate derivations of `B` restrict to those of `A`. -/
theorem deriv_inl_comp_algebraMap (i : ι) :
    (d.deriv (.inl i) : B →ₗ[k] B) ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap =
      (IsScalarTower.toAlgHom k A B).toLinearMap ∘ₗ (c.deriv i : A →ₗ[k] A) := by
  classical
  have h : (d.deriv (.inl i)).compAlgebraMap A = (Algebra.linearMap A B).compDer (c.deriv i) :=
    c.derivation_ext fun j => by
      change d.deriv (.inl i) (algebraMap A B (c.coord j)) = algebraMap A B (c.deriv i (c.coord j))
      rw [← hd, deriv_coord, deriv_coord, apply_ite (algebraMap A B), map_one, map_zero]
      simp
  exact LinearMap.ext fun a => Derivation.congr_fun h a

include hd in
/-- The fibre derivations vanish on `A`. -/
theorem deriv_inr_comp_algebraMap (j : κ) :
    (d.deriv (.inr j) : B →ₗ[k] B) ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap = 0 := by
  classical
  have h : (d.deriv (.inr j)).compAlgebraMap A = 0 :=
    c.derivation_ext fun i => by
      change d.deriv (.inr j) (algebraMap A B (c.coord i)) = 0
      rw [← hd, deriv_coord, if_neg Sum.inr_ne_inl]
  exact LinearMap.ext fun a => Derivation.congr_fun h a

include hd in
/-- **Restricting an operator of `B` along a projection sets the fibre derivations to zero.** -/
theorem operator_comp_algebraMap (q : MvPolynomial (ι ⊕ κ) B) :
    d.operator q ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap =
      c.transferOperator B (aeval (Sum.elim X fun _ => (0 : MvPolynomial ι B)) q) := by
  classical
  set φ := (IsScalarTower.toAlgHom k A B).toLinearMap with hφ
  suffices key : ∀ m : ι ⊕ κ →₀ ℕ, d.derivMonomial m ∘ₗ φ =
      c.transferOperator B (aeval (Sum.elim X fun _ => (0 : MvPolynomial ι B))
        (monomial m (1 : B))) by
    induction q using MvPolynomial.induction_on' with
    | monomial m b =>
      have hb : monomial m b = b • monomial m (1 : B) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [operator_monomial, LinearMap.smul_comp, key, hb, map_smul, map_smul]
    | add p q hp hq => rw [map_add, map_add, map_add, LinearMap.add_comp, hp, hq]
  -- peel the derivations off one at a time, innermost last
  have shift : ∀ (i : ι) (p : MvPolynomial ι B),
      c.transferOperator B p ∘ₗ (c.deriv i : A →ₗ[k] A) = c.transferOperator B (p * X i) := by
    intro i p
    induction p using MvPolynomial.induction_on' with
    | monomial m b =>
      rw [X, monomial_mul, mul_one, transferOperator_monomial, transferOperator_monomial,
        derivMonomial_add, derivMonomial_single, LinearMap.smul_comp]
      rfl
    | add p q hp hq => rw [map_add, LinearMap.add_comp, hp, hq, add_mul, map_add]
  intro m
  obtain ⟨s, hs⟩ : ∃ s, m.degree = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff m).1 hs, derivMonomial_zero,
      show (monomial (0 : ι ⊕ κ →₀ ℕ) (1 : B)) = 1 from rfl, map_one,
      show (1 : MvPolynomial ι B) = monomial 0 1 from rfl, transferOperator_monomial,
      derivMonomial_zero, one_smul]
    rfl
  | succ s ih =>
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 (show m ≠ 0 by rintro rfl; simp at hs)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + Finsupp.single x 1 :=
      ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx))).symm⟩
    have hn : n.degree = s := by simpa [Finsupp.degree_single] using hs
    have hmon : monomial (n + Finsupp.single x 1) (1 : B) = monomial n 1 * X x := by
      rw [X, monomial_mul, mul_one]
    rw [derivMonomial_add, derivMonomial_single, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      hmon, map_mul, aeval_X]
    rcases x with i | j
    · rw [c.deriv_inl_comp_algebraMap B d hd, ← LinearMap.comp_assoc, ih n hn, shift]
      rfl
    · rw [c.deriv_inr_comp_algebraMap B d hd]
      simp

variable [CharZero k]

include hd in
/-- Along a projection every operator from `A` to `B` comes from an operator of `B`. -/
theorem exists_operator_comp_eq [Finite ι] {n : ℕ} {P : A →ₗ[k] B}
    (hP : IsDifferentialOperatorLE A n P) :
    ∃ q, d.operator q ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap = P := by
  obtain ⟨p, rfl⟩ := c.exists_transferOperator_eq B hP
  refine ⟨rename Sum.inl p, ?_⟩
  rw [c.operator_comp_algebraMap B d hd, aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]

include hd in
/-- The relations: normal forms that vanish with the fibre derivations set to zero. -/
theorem operator_comp_eq_zero_iff (q : MvPolynomial (ι ⊕ κ) B) :
    d.operator q ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap = 0 ↔
      aeval (Sum.elim X fun _ => (0 : MvPolynomial ι B)) q = 0 := by
  rw [c.operator_comp_algebraMap B d hd, map_eq_zero_iff _ (c.transferOperator_injective B)]

end Projection

end CoordinateSystem

end DerivedGeometry
