/-
Tests for two-sided integrals.
-/
import Canon.FurtherTheory.TwoSidedIntegral
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.Hopf.NicholsTwo
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.SweedlerIntegral
import Canon.TensorCat.ThreeModular
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Group.End

/-!
# Tests for two-sided integrals

* The defining condition as an identity of linear maps, multiplication by `Λ` on either side
  against the counit.
* In the group algebra of a finite group the two-sided integrals are the multiples of the sum
  of the elements, and one of them has counit `1` when the order is invertible; for an infinite
  group only zero is one; the unit is none.
* In Sweedler's Hopf algebra the left integral `x + g * x` and the right integral `x - g * x`
  are not two-sided, and over a field where `2 ≠ 0` only zero is two-sided. In Nichols'
  eight-dimensional algebra the two-sided integral `x y + c x y` is not zero and has counit `0`.
* In the monoid algebras of the self-maps of `Bool` and of the opposite monoid a constant map is
  an integral on one side alone.
* In a semisimple finite-dimensional Hopf algebra exactly one two-sided integral has counit `1`;
  it is a central idempotent.
* Two-sided integrals are those of the bialgebra as an object of the category of modules.
-/

namespace FurtherTheory

universe u

open Coalgebra Hopf

section Closure

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- Link (the source's tensor identity). An element is a two-sided integral exactly when
multiplication by it on the left and on the right are both the counit followed by it. -/
theorem isTwoSidedIntegral_iff_mulLeft_mulRight (Λ : A) :
    IsTwoSidedIntegral R Λ ↔
      LinearMap.mulLeft R Λ = (counit (R := R) (A := A)).smulRight Λ ∧
        LinearMap.mulRight R Λ = (counit (R := R) (A := A)).smulRight Λ :=
  ⟨fun h => ⟨LinearMap.ext fun x => h.2 x, LinearMap.ext fun x => h.1 x⟩,
    fun h => ⟨fun x => LinearMap.congr_fun h.2 x, fun x => LinearMap.congr_fun h.1 x⟩⟩

/-- Link. In a unimodular bialgebra the two-sided integrals are the left integrals. -/
theorem isTwoSidedIntegral_iff_of_isUnimodular (hA : IsUnimodular R A) (Λ : A) :
    IsTwoSidedIntegral R Λ ↔ IsLeftIntegral R Λ :=
  ⟨fun h => h.1, fun h => ⟨h, (hA Λ).1 h⟩⟩

/-- Link. The two-sided integrals of a bialgebra are those of the category of modules: `Λ` is
one exactly when the morphism from the unit with the value `Λ` is a two-sided integral of `A`. -/
theorem isTwoSidedIntegral_iff_moduleCat {R A : Type u} [CommRing R] [Ring A] [Bialgebra R A]
    (Λ : A) :
    IsTwoSidedIntegral R Λ ↔
      TensorCat.IsTwoSidedIntegral (H := ModuleCat.of R A)
        (ModuleCat.ofHom (LinearMap.mul' R A)) (ModuleCat.ofHom counit)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R A Λ)) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨fun x => ?_, fun x => ?_⟩⟩
  · ext x
    change (1 : R) • Λ * x = counit (R := R) x • Λ
    rw [one_smul, h.2 x]
  · ext x
    change x * (1 : R) • Λ = counit (R := R) x • Λ
    rw [one_smul, h.1 x]
  · have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.2) x
    change x * (1 : R) • Λ = counit (R := R) x • Λ at e
    rwa [one_smul] at e
  · have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.1) x
    change (1 : R) • Λ * x = counit (R := R) x • Λ at e
    rwa [one_smul] at e

/-- Property. Zero is a two-sided integral. -/
theorem isTwoSidedIntegral_zero : IsTwoSidedIntegral R (0 : A) :=
  ⟨isLeftIntegral_zero, isRightIntegral_zero⟩

/-- Property. Multiples of two-sided integrals are two-sided integrals. -/
theorem isTwoSidedIntegral_smul {Λ : A} (h : IsTwoSidedIntegral R Λ) (c : R) :
    IsTwoSidedIntegral R (c • Λ) :=
  ⟨fun x => by rw [mul_smul_comm, h.1 x, smul_comm],
    fun x => by rw [smul_mul_assoc, h.2 x, smul_comm]⟩

/-- Property. Sums of two-sided integrals are two-sided integrals. -/
theorem isTwoSidedIntegral_add {Λ Λ' : A} (h : IsTwoSidedIntegral R Λ)
    (h' : IsTwoSidedIntegral R Λ') : IsTwoSidedIntegral R (Λ + Λ') :=
  ⟨fun x => by rw [mul_add, h.1 x, h'.1 x, smul_add],
    fun x => by rw [add_mul, h.2 x, h'.2 x, smul_add]⟩

/-- Property. A two-sided integral commutes with every element. -/
theorem isTwoSidedIntegral_commute {Λ : A} (h : IsTwoSidedIntegral R Λ) (x : A) :
    Commute Λ x :=
  (h.2 x).trans (h.1 x).symm

/-- Property (uniqueness). Two-sided integrals of counit `1` are equal. -/
theorem isTwoSidedIntegral_eq_of_counit_eq_one {Λ Λ' : A} (h : IsTwoSidedIntegral R Λ)
    (h' : IsTwoSidedIntegral R Λ') (h1 : counit (R := R) Λ = 1)
    (h1' : counit (R := R) Λ' = 1) : Λ = Λ' := by
  have e1 := h.2 Λ'
  have e2 := h'.1 Λ
  rw [h1', one_smul] at e1
  rw [h1, one_smul] at e2
  exact e1.symm.trans e2

end Closure

section GroupAlgebra

variable (R G : Type*) [CommSemiring R] [Group G]

/-- Example. In the group algebra of a finite group the sum of the group elements is a
two-sided integral. -/
theorem isTwoSidedIntegral_groupSum [Fintype G] : IsTwoSidedIntegral R (groupSum R G) :=
  ⟨isLeftIntegral_groupSum, isRightIntegral_groupSum⟩

/-- Value. The two-sided integrals in the group algebra of a finite group are the multiples of
the sum of the group elements. -/
theorem isTwoSidedIntegral_groupAlgebra_iff [Fintype G] (Λ : MonoidAlgebra R G) :
    IsTwoSidedIntegral R Λ ↔ ∃ c : R, Λ = c • groupSum R G :=
  ⟨fun h => (isLeftIntegral_groupAlgebra_iff Λ).1 h.1,
    fun h => ⟨(isLeftIntegral_groupAlgebra_iff Λ).2 h, (isRightIntegral_groupAlgebra_iff Λ).2 h⟩⟩

/-- Value. The group algebra of an infinite group has no two-sided integral but zero. -/
theorem isTwoSidedIntegral_groupAlgebra_iff_zero [Infinite G] (Λ : MonoidAlgebra R G) :
    IsTwoSidedIntegral R Λ ↔ Λ = 0 :=
  ⟨fun h => (isLeftIntegral_groupAlgebra_iff_of_infinite Λ).1 h.1,
    fun h => h ▸ ⟨isLeftIntegral_zero, isRightIntegral_zero⟩⟩

/-- Value (normalisation). When `c` inverts the order of a finite group, `c` times the sum of
its elements is a two-sided integral of counit `1` in the group algebra. -/
theorem normalised_groupSum [Fintype G] {c : R} (hc : c * (Fintype.card G : R) = 1) :
    IsTwoSidedIntegral R (c • groupSum R G) ∧
      counit (R := R) (c • groupSum R G) = 1 :=
  ⟨isTwoSidedIntegral_smul (isTwoSidedIntegral_groupSum R G) c,
    by rw [map_smul, counit_groupSum, smul_eq_mul, hc]⟩

/-- Non-example. The unit of the group algebra of a non-trivial group over a non-trivial ring
is not a two-sided integral. -/
theorem not_isTwoSidedIntegral_one [Nontrivial R] [Nontrivial G] :
    ¬ IsTwoSidedIntegral R (1 : MonoidAlgebra R G) := by
  classical
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 := h.1 (MonoidAlgebra.single g 1)
  rw [mul_one, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul] at h1
  have h2 := congrArg (fun f : MonoidAlgebra R G => f.coeff 1) h1
  simp [MonoidAlgebra.one_def, hg] at h2

end GroupAlgebra

section Models

/-- Non-example. In Sweedler's Hopf algebra over a ring where `2 ≠ 0` neither the left integral
`x + g * x` nor the right integral `x - g * x` is two-sided. -/
theorem sweedler_not_isTwoSidedIntegral (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsTwoSidedIntegral R (Sweedler.x + Sweedler.gx : Sweedler R) ∧
      ¬ IsTwoSidedIntegral R (Sweedler.x - Sweedler.gx : Sweedler R) := by
  constructor <;> intro h
  · have h1 := congrArg Sweedler.coeffX (h.2 Sweedler.g)
    simp at h1
    exact h2 (by linear_combination -h1)
  · have h1 := congrArg Sweedler.coeffX (h.1 Sweedler.g)
    simp at h1
    exact h2 (by linear_combination -h1)

/-- Value. In Sweedler's Hopf algebra over a field where `2 ≠ 0` only zero is a two-sided
integral. -/
theorem sweedler_isTwoSidedIntegral_iff (k : Type*) [Field k] (h2 : (2 : k) ≠ 0)
    (Λ : Sweedler k) : IsTwoSidedIntegral k Λ ↔ Λ = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ isTwoSidedIntegral_zero⟩
  have e1 := congrArg Sweedler.coeffOne (h.1 Sweedler.g)
  have e2 := congrArg Sweedler.coeffX (h.1 Sweedler.g)
  have e3 := congrArg Sweedler.coeffX (h.1 Sweedler.x)
  have e4 := congrArg Sweedler.coeffX (h.2 Sweedler.g)
  simp at e1 e2 e3 e4
  have hx : (2 : k) * Λ.coeffX = 0 := by linear_combination -e4 - e2
  have hx0 : Λ.coeffX = 0 := (mul_eq_zero.1 hx).resolve_left h2
  ext <;> simp_all

/-- Example. In Nichols' Hopf algebra `E(2)` the element `x y + c x y` is a non-zero two-sided
integral on which the counit vanishes. -/
theorem nicholsTwo_isTwoSidedIntegral (R : Type*) [CommRing R] [Nontrivial R] :
    IsTwoSidedIntegral R (NicholsTwo.xy + NicholsTwo.cxy : NicholsTwo R) ∧
      (NicholsTwo.xy + NicholsTwo.cxy : NicholsTwo R) ≠ 0 ∧
      counit (R := R) (NicholsTwo.xy + NicholsTwo.cxy : NicholsTwo R) = 0 := by
  refine ⟨⟨fun a => NicholsTwo.mul_integral a, fun a => NicholsTwo.integral_mul a⟩,
    fun h => ?_, by simp⟩
  simpa using congrArg NicholsTwo.coeffXY h

/-- The constant map with value `b`, in the monoid of self-maps of `Bool` under composition. -/
def constEnd (b : Bool) : Function.End Bool := fun _ => b

/-- Non-example. In the monoid algebras of the self-maps of `Bool` and of the opposite monoid
the constant map `true` is not a two-sided integral, although it is an integral on one side. -/
theorem endBool_not_isTwoSidedIntegral (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsTwoSidedIntegral R
        (MonoidAlgebra.single (constEnd true) (1 : R)) ∧
      ¬ IsTwoSidedIntegral R
        (MonoidAlgebra.single (MulOpposite.op (constEnd true)) (1 : R)) := by
  constructor <;> intro h
  · have h1 := h.1 (MonoidAlgebra.single (constEnd false) 1)
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.counit_single,
      CommSemiring.counit_apply, one_smul] at h1
    exact absurd (congrFun (MonoidAlgebra.single_left_injective one_ne_zero h1) true) (by decide)
  · have h1 := h.2 (MonoidAlgebra.single (MulOpposite.op (constEnd false)) 1)
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.counit_single,
      CommSemiring.counit_apply, one_smul] at h1
    exact absurd (congrFun (congrArg MulOpposite.unop
      (MonoidAlgebra.single_left_injective one_ne_zero h1)) true) (by decide)

end Models

section Field

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- Property (Maschke). In a semisimple Hopf algebra over a field exactly one two-sided integral
has counit `1`, and it is idempotent. -/
theorem existsUnique_isTwoSidedIntegral_counit_eq_one [IsSemisimpleRing H] :
    (∃! Λ : H, IsTwoSidedIntegral k Λ ∧ counit (R := k) Λ = 1) ∧
      ∀ Λ : H, IsTwoSidedIntegral k Λ → counit (R := k) Λ = 1 → IsIdempotentElem Λ := by
  obtain ⟨Λ, hl, h1⟩ := (isSemisimpleRing_iff_exists_integral (k := k)).1 ‹IsSemisimpleRing H›
  have hr : IsRightIntegral k Λ :=
    (left_integral_iff_right_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H) Λ).1 hl
  refine ⟨⟨Λ, ⟨⟨hl, hr⟩, h1⟩, fun M hM => isTwoSidedIntegral_eq_of_counit_eq_one hM.1
    ⟨hl, hr⟩ hM.2 h1⟩, fun M hM hM1 => ?_⟩
  rw [IsIdempotentElem, hM.1 M, hM1, one_smul]

/-- Property (unimodularity). A finite-dimensional Hopf algebra over a field is unimodular
exactly when it has a non-zero two-sided integral. -/
theorem isUnimodular_iff_exists_isTwoSidedIntegral [FiniteDimensional k H] :
    IsUnimodular k H ↔ ∃ Λ : H, Λ ≠ 0 ∧ IsTwoSidedIntegral k Λ :=
  isUnimodular_iff_exists

end Field

end FurtherTheory
