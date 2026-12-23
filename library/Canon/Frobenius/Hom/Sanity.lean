import Canon.Frobenius.Hom
import Canon.Frobenius.Basic
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.IsStructure
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.Algebra.Algebra.Prod

/-!
# Tests for homomorphisms of Frobenius algebras given by linear structure maps

* General properties: the identity of a quadruple of maps is a homomorphism exactly when the
  quadruple is a Frobenius algebra structure; composites and inverses of homomorphisms are
  homomorphisms; a homomorphism preserves the pairing `ε ∘ μ` and the copairing `Δ (η 1)`, and
  it is bijective; a Frobenius algebra structure can be rescaled.
* For the structure maps of an algebra with a coalgebra structure, the identity is a homomorphism
  exactly when the algebra is a Frobenius algebra (`FrobeniusAlgebra`); between Frobenius
  algebras the homomorphisms are those of Mathlib, `A →ₐc[k] B`, and they are bijective.
* The group algebra of a group of order two, with its Hopf algebra coproduct, is an algebra and a
  coalgebra but no Frobenius algebra: its identity is no homomorphism of Frobenius algebras.
* On the Frobenius algebras `ℚ` and `ℚ × ℚ`: the swap of `ℚ × ℚ` is a homomorphism; the
  projection `ℚ × ℚ → ℚ` fails only the counit and the inclusion `ℚ → ℚ × ℚ` only the unit;
  for a rescaled structure on `ℚ`, the diagonal `ℚ → ℚ × ℚ` fails only the coproduct and the
  mean `ℚ × ℚ → ℚ` only the product.  So each of the four conditions is needed.
-/

namespace FrobeniusAlgebra.HomSanity

open scoped TensorProduct
open Coalgebra

section General

variable {k A B C : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B]
  [Module k B] [AddCommMonoid C] [Module k C]
  {μ : A ⊗[k] A →ₗ[k] A} {η : k →ₗ[k] A} {Δ : A →ₗ[k] A ⊗[k] A} {ε : A →ₗ[k] k}
  {μ' : B ⊗[k] B →ₗ[k] B} {η' : k →ₗ[k] B} {Δ' : B →ₗ[k] B ⊗[k] B} {ε' : B →ₗ[k] k}
  {μ'' : C ⊗[k] C →ₗ[k] C} {η'' : k →ₗ[k] C} {Δ'' : C →ₗ[k] C ⊗[k] C} {ε'' : C →ₗ[k] k}

/-- The identity of a Frobenius algebra is a homomorphism. -/
theorem isHom_id (h : IsStructure μ η Δ ε) : IsHom μ η Δ ε μ η Δ ε LinearMap.id :=
  ⟨h, h, by simp, by simp, by simp, by simp⟩

/-- The identity of a module with four linear maps is a homomorphism of Frobenius algebras
exactly when the four maps satisfy the laws of a Frobenius algebra. -/
theorem isHom_id_iff : IsHom μ η Δ ε μ η Δ ε LinearMap.id ↔ IsStructure μ η Δ ε :=
  ⟨fun h => h.isStructure_source, isHom_id⟩

/-- Homomorphisms compose. -/
theorem isHom_comp {ψ : A →ₗ[k] B} {χ : B →ₗ[k] C} (h₁ : IsHom μ η Δ ε μ' η' Δ' ε' ψ)
    (h₂ : IsHom μ' η' Δ' ε' μ'' η'' Δ'' ε'' χ) : IsHom μ η Δ ε μ'' η'' Δ'' ε'' (χ ∘ₗ ψ) where
  isStructure_source := h₁.isStructure_source
  isStructure_target := h₂.isStructure_target
  map_mul := by
    rw [LinearMap.comp_assoc, h₁.map_mul, ← LinearMap.comp_assoc, h₂.map_mul,
      LinearMap.comp_assoc, ← TensorProduct.map_comp]
  map_unit := by rw [LinearMap.comp_assoc, h₁.map_unit, h₂.map_unit]
  map_comul := by
    rw [← LinearMap.comp_assoc, h₂.map_comul, LinearMap.comp_assoc, h₁.map_comul,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
  map_counit := by rw [← LinearMap.comp_assoc, h₂.map_counit, h₁.map_counit]

/-- A homomorphism, read on elements: the two quadruples are Frobenius algebra structures, and
the map preserves products, the unit element, coproducts and the counit. -/
theorem isHom_iff_apply (ψ : A →ₗ[k] B) :
    IsHom μ η Δ ε μ' η' Δ' ε' ψ ↔
      IsStructure μ η Δ ε ∧ IsStructure μ' η' Δ' ε' ∧
        (∀ a b : A, ψ (μ (a ⊗ₜ b)) = μ' (ψ a ⊗ₜ ψ b)) ∧ ψ (η 1) = η' 1 ∧
        (∀ a : A, Δ' (ψ a) = TensorProduct.map ψ ψ (Δ a)) ∧ ∀ a : A, ε' (ψ a) = ε a := by
  constructor
  · intro h
    exact ⟨h.isStructure_source, h.isStructure_target,
      fun a b => LinearMap.congr_fun h.map_mul (a ⊗ₜ b), LinearMap.congr_fun h.map_unit 1,
      fun a => LinearMap.congr_fun h.map_comul a, fun a => LinearMap.congr_fun h.map_counit a⟩
  · rintro ⟨hs, ht, h₁, h₂, h₃, h₄⟩
    exact ⟨hs, ht, TensorProduct.ext' fun a b => by simpa using h₁ a b,
      LinearMap.ext_ring (by simpa using h₂), LinearMap.ext h₃, LinearMap.ext h₄⟩

/-- The inverse of a bijective homomorphism is a homomorphism. -/
theorem isHom_symm (e : A ≃ₗ[k] B) (h : IsHom μ η Δ ε μ' η' Δ' ε' e.toLinearMap) :
    IsHom μ' η' Δ' ε' μ η Δ ε e.symm.toLinearMap := by
  obtain ⟨hs, ht, h₁, h₂, h₃, h₄⟩ := (isHom_iff_apply _).1 h
  simp only [LinearEquiv.coe_coe] at h₁ h₂ h₃ h₄
  refine (isHom_iff_apply _).2 ⟨ht, hs, fun b₁ b₂ => ?_, ?_, fun b => ?_, fun b => ?_⟩
  · simp only [LinearEquiv.coe_coe]
    apply e.injective
    rw [h₁, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  · simp only [LinearEquiv.coe_coe]
    rw [← h₂, e.symm_apply_apply]
  · simp only [LinearEquiv.coe_coe]
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [h₃, e.symm_apply_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp
  · simp only [LinearEquiv.coe_coe]
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [h₄, e.symm_apply_apply]

/-- A homomorphism preserves the pairing `ε ∘ μ`. -/
theorem isHom_pairing {ψ : A →ₗ[k] B} (h : IsHom μ η Δ ε μ' η' Δ' ε' ψ) (a b : A) :
    ε' (μ' (ψ a ⊗ₜ ψ b)) = ε (μ (a ⊗ₜ b)) := by
  rw [← (isHom_iff_apply ψ |>.1 h).2.2.1, (isHom_iff_apply ψ |>.1 h).2.2.2.2.2]

/-- A homomorphism preserves the copairing `Δ (η 1)`. -/
theorem isHom_copairing {ψ : A →ₗ[k] B} (h : IsHom μ η Δ ε μ' η' Δ' ε' ψ) :
    TensorProduct.map ψ ψ (Δ (η 1)) = Δ' (η' 1) := by
  rw [← (isHom_iff_apply ψ |>.1 h).2.2.2.2.1, (isHom_iff_apply ψ |>.1 h).2.2.2.1]

/-- Moving a factor `x` into a linear form on `A ⊗ A`:
`(f ⊗ 1) (x ⊗ (a ⊗ b)) = f (x ⊗ a) ⊗ b`. -/
theorem rTensor_assoc_symm_tmul (f : A ⊗[k] A →ₗ[k] k) (x : A) (t : A ⊗[k] A) :
    f.rTensor A ((TensorProduct.assoc k A A A).symm (x ⊗ₜ[k] t)) =
      (f ∘ₗ TensorProduct.mk k A A x).rTensor A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add t s ht hs => simp [TensorProduct.tmul_add, ht, hs]

/-- In a Frobenius algebra, pairing an element `x` with the first leg of the copairing
`Δ (η 1)` gives `x` back: if `Δ (η 1) = ∑ aᵢ ⊗ bᵢ`, then `∑ ε (x aᵢ) bᵢ = x`. -/
theorem lid_pairing_copairing (h : IsStructure μ η Δ ε) (x : A) :
    TensorProduct.lid k A (((ε ∘ₗ μ) ∘ₗ TensorProduct.mk k A A x).rTensor A (Δ (η 1))) = x := by
  have h1 := LinearMap.congr_fun h.comul_comp_mul_eq_rTensor (x ⊗ₜ[k] η 1)
  have h2 := LinearMap.congr_fun h.mul_one (x ⊗ₜ[k] (1 : k))
  have h3 := LinearMap.congr_fun h.counit_comul x
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul, TensorProduct.mk_apply] at h1 h2 h3
  rw [h2] at h1
  rw [← rTensor_assoc_symm_tmul, LinearMap.rTensor_comp, LinearMap.comp_apply, ← h1, h3,
    TensorProduct.lid_tmul, one_smul]

/-- A homomorphism of Frobenius algebras is bijective, for any two Frobenius algebras given by
linear structure maps.  It is injective because it preserves the pairing, and surjective
because it preserves the copairing. -/
theorem bijective_of_isHom {ψ : A →ₗ[k] B} (h : IsHom μ η Δ ε μ' η' Δ' ε' ψ) :
    Function.Bijective ψ := by
  constructor
  · intro x y hxy
    have hp : (ε ∘ₗ μ) ∘ₗ TensorProduct.mk k A A x = (ε ∘ₗ μ) ∘ₗ TensorProduct.mk k A A y :=
      LinearMap.ext fun a => by
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
        rw [← isHom_pairing h x a, ← isHom_pairing h y a, hxy]
    rw [← lid_pairing_copairing h.isStructure_source x, hp,
      lid_pairing_copairing h.isStructure_source y]
  · intro b
    refine ⟨TensorProduct.lid k A
      ((((ε' ∘ₗ μ') ∘ₗ TensorProduct.mk k B B b) ∘ₗ ψ).rTensor A (Δ (η 1))), ?_⟩
    conv_rhs => rw [← lid_pairing_copairing h.isStructure_target b, ← isHom_copairing h]
    generalize Δ (η 1) = c
    generalize (ε' ∘ₗ μ') ∘ₗ TensorProduct.mk k B B b = g
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp
    | add t s ht hs => simp [ht, hs]

/-- The zero map is no homomorphism to a structure with a nonzero unit. -/
theorem not_isHom_zero (h : η' ≠ 0) : ¬ IsHom μ η Δ ε μ' η' Δ' ε' (0 : A →ₗ[k] B) := fun H =>
  h (by rw [← H.map_unit, LinearMap.zero_comp])

/-- A Frobenius algebra structure can be rescaled: if `u * v = 1`, the coproduct may be
multiplied by `u` and the counit by `v`. -/
theorem isStructure_smul (h : IsStructure μ η Δ ε) {u v : k} (huv : u * v = 1) :
    IsStructure μ η (u • Δ) (v • ε) := by
  refine IsStructure.intro h.mul_assoc h.one_mul h.mul_one ?_ ?_ ?_ ?_ ?_
  · rw [LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      h.comul_coassoc]
  · rw [LinearMap.rTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, huv, one_smul,
      h.counit_comul]
  · rw [LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, huv, one_smul,
      h.comul_counit]
  · rw [LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul,
      h.comul_comp_mul_eq_rTensor]
  · rw [LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul,
      h.comul_comp_mul_eq_lTensor]

end General

section Bialg

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Coalgebra k A]
  [Semiring B] [Algebra k B] [Coalgebra k B]

/-- For an algebra with a coalgebra structure, the identity is a homomorphism of Frobenius
algebras for the structure maps (multiplication, `r ↦ r • 1`, comultiplication, counit) exactly
when the algebra is a Frobenius algebra in the sense of the class `FrobeniusAlgebra`. -/
theorem isHom_id_iff_frobeniusAlgebra :
    IsHom (LinearMap.mul' k A) (Algebra.linearMap k A) comul counit
      (LinearMap.mul' k A) (Algebra.linearMap k A) comul counit LinearMap.id ↔
      FrobeniusAlgebra k A :=
  isHom_id_iff.trans (isStructure_iff k A)

/-- Between Frobenius algebras, every homomorphism `A →ₐc[k] B` of Mathlib is a homomorphism
for the structure maps: multiplication, `r ↦ r • 1`, comultiplication, counit. -/
theorem isHom_bialgHom [FrobeniusAlgebra k A] [FrobeniusAlgebra k B] (f : A →ₐc[k] B) :
    IsHom (LinearMap.mul' k A) (Algebra.linearMap k A) comul counit
      (LinearMap.mul' k B) (Algebra.linearMap k B) comul counit (f : A →ₗ[k] B) :=
  (isHom_iff_apply _).2 ⟨isStructure k A, isStructure k B, fun a b => by simp, by simp,
    fun a => (CoalgHomClass.map_comp_comul_apply f a).symm,
    fun a => CoalgHomClass.counit_comp_apply f a⟩

/-- Between Frobenius algebras, the homomorphisms for the structure maps are exactly the linear
maps underlying the homomorphisms `A →ₐc[k] B` of Mathlib. -/
theorem isHom_iff_exists_bialgHom [FrobeniusAlgebra k A] [FrobeniusAlgebra k B]
    (ψ : A →ₗ[k] B) :
    IsHom (LinearMap.mul' k A) (Algebra.linearMap k A) comul counit
      (LinearMap.mul' k B) (Algebra.linearMap k B) comul counit ψ ↔
      ∃ f : A →ₐc[k] B, (f : A →ₗ[k] B) = ψ := by
  constructor
  · intro h
    obtain ⟨-, -, h₁, h₂, h₃, h₄⟩ := (isHom_iff_apply _).1 h
    refine ⟨{ ψ with
      counit_comp := LinearMap.ext h₄
      map_comp_comul := LinearMap.ext fun a => (h₃ a).symm
      map_one' := by simpa using h₂
      map_mul' := fun a b => by simpa using h₁ a b }, rfl⟩
  · rintro ⟨f, rfl⟩
    exact isHom_bialgHom f

/-- A homomorphism of Frobenius algebras is bijective. -/
theorem isHom_bijective {ψ : A →ₗ[k] B}
    (h : IsHom (LinearMap.mul' k A) (Algebra.linearMap k A) comul counit
      (LinearMap.mul' k B) (Algebra.linearMap k B) comul counit ψ) : Function.Bijective ψ := by
  have _ : FrobeniusAlgebra k A := (isStructure_iff k A).1 h.isStructure_source
  have _ : FrobeniusAlgebra k B := (isStructure_iff k B).1 h.isStructure_target
  obtain ⟨f, rfl⟩ := (isHom_iff_exists_bialgHom ψ).1 h
  exact bialgHom_bijective f

/-- The identity of a bialgebra with an element that is no scalar multiple of `1` is no
homomorphism of Frobenius algebras: the multiplication, the unit map, the comultiplication and
the counit of such a bialgebra satisfy the laws of an algebra and of a coalgebra, but not the
Frobenius law. -/
theorem not_isHom_id_of_bialgebra {H : Type*} [Semiring H] [Bialgebra k H] (a : H)
    (ha : ∀ r : k, a ≠ r • (1 : H)) :
    ¬ IsHom (LinearMap.mul' k H) (Algebra.linearMap k H) comul counit
      (LinearMap.mul' k H) (Algebra.linearMap k H) comul counit LinearMap.id := fun h => by
  have _ : FrobeniusAlgebra k H := isHom_id_iff_frobeniusAlgebra.1 h
  exact ha _ (eq_counit_smul_one_of_bialgebra a)

/-- The counit of a bialgebra is a map of algebras and of coalgebras to the ground ring: it
preserves the product, the unit, the coproduct and the counit. -/
theorem counit_preserves {H : Type*} [Semiring H] [Bialgebra k H] :
    (counit : H →ₗ[k] k) ∘ₗ LinearMap.mul' k H =
        LinearMap.mul' k k ∘ₗ TensorProduct.map (counit : H →ₗ[k] k) (counit : H →ₗ[k] k) ∧
      (counit : H →ₗ[k] k) ∘ₗ Algebra.linearMap k H = Algebra.linearMap k k ∧
      (comul : k →ₗ[k] k ⊗[k] k) ∘ₗ (counit : H →ₗ[k] k) =
        TensorProduct.map (counit : H →ₗ[k] k) (counit : H →ₗ[k] k) ∘ₗ comul ∧
      (counit : k →ₗ[k] k) ∘ₗ (counit : H →ₗ[k] k) = counit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply TensorProduct.ext'
    intro a b
    simp
  · apply LinearMap.ext_ring
    simp
  · rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_assoc,
      Coalgebra.rTensor_counit_comp_comul]
    apply LinearMap.ext
    intro a
    simp [CommSemiring.comul_apply]
  · apply LinearMap.ext
    intro a
    simp [CommSemiring.counit_apply]

/-- The unit map of a bialgebra is a map of algebras and of coalgebras from the ground ring: it
preserves the product, the unit, the coproduct and the counit. -/
theorem linearMap_preserves {H : Type*} [Semiring H] [Bialgebra k H] :
    Algebra.linearMap k H ∘ₗ LinearMap.mul' k k =
        LinearMap.mul' k H ∘ₗ TensorProduct.map (Algebra.linearMap k H) (Algebra.linearMap k H) ∧
      Algebra.linearMap k H ∘ₗ Algebra.linearMap k k = Algebra.linearMap k H ∧
      (comul : H →ₗ[k] H ⊗[k] H) ∘ₗ Algebra.linearMap k H =
        TensorProduct.map (Algebra.linearMap k H) (Algebra.linearMap k H) ∘ₗ comul ∧
      (counit : H →ₗ[k] k) ∘ₗ Algebra.linearMap k H = counit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply TensorProduct.ext'
    intro a b
    simp
  · apply LinearMap.ext_ring
    simp
  · apply LinearMap.ext_ring
    simp [CommSemiring.comul_apply, Algebra.TensorProduct.one_def]
  · apply LinearMap.ext
    intro r
    simp [CommSemiring.counit_apply]

/-- The element `g` of the group algebra `ℚ[C₂]` of the group of order two generated by `g` is
no scalar multiple of `1`. -/
theorem single_ne_smul_one (r : ℚ) :
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) ≠
      r • (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := fun h => by
  have h' := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) =>
    x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) h
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at h'

/-- The group algebra `ℚ[C₂]` of a group of order two, with the coproduct `g ↦ g ⊗ g` and the
counit `g ↦ 1` of its Hopf algebra structure, is no Frobenius algebra: its identity is no
homomorphism of Frobenius algebras. -/
theorem not_isHom_id_groupAlgebra :
    ¬ IsHom (LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
      (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) comul counit
      (LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
      (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) comul counit
      LinearMap.id :=
  not_isHom_id_of_bialgebra _ single_ne_smul_one

/-- A map of algebras and of coalgebras into a Frobenius algebra need not be a homomorphism of
Frobenius algebras: the source must be a Frobenius algebra.  The augmentation `ℚ[C₂] → ℚ`,
`g ↦ 1`, of the group algebra of a group of order two preserves the product, the unit, the
coproduct and the counit, and `ℚ` is a Frobenius algebra, but the group algebra with its Hopf
algebra coproduct is none. -/
theorem counit_not_isHom :
    IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit ∧
      (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) ∘ₗ
          LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
        LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
          (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ)
          (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) ∧
      (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) ∘ₗ
          Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
        Algebra.linearMap ℚ ℚ ∧
      (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ) ∘ₗ
          (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) =
        TensorProduct.map (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ)
          (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) ∘ₗ comul ∧
      (counit : ℚ →ₗ[ℚ] ℚ) ∘ₗ (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) =
        counit ∧
      ¬ IsHom (LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
        (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) comul counit
        (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit
        (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) :=
  ⟨(isStructure_iff ℚ ℚ).2 (FrobeniusAlgebra.self ℚ), counit_preserves.1, counit_preserves.2.1,
    counit_preserves.2.2.1, counit_preserves.2.2.2,
    fun h => not_isHom_id_groupAlgebra (isHom_id h.isStructure_source)⟩

/-- A map of algebras and of coalgebras out of a Frobenius algebra need not be a homomorphism of
Frobenius algebras: the target must be a Frobenius algebra.  The unit map `ℚ → ℚ[C₂]`,
`r ↦ r • 1`, of the group algebra of a group of order two preserves the product, the unit, the
coproduct and the counit, and `ℚ` is a Frobenius algebra, but the group algebra with its Hopf
algebra coproduct is none. -/
theorem linearMap_not_isHom :
    IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit ∧
      Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∘ₗ LinearMap.mul' ℚ ℚ =
        LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∘ₗ TensorProduct.map
          (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
          (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) ∧
      Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∘ₗ Algebra.linearMap ℚ ℚ =
        Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      (comul : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] _) ∘ₗ
          Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
        TensorProduct.map (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
          (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) ∘ₗ comul ∧
      (counit : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) ∘ₗ
          Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = counit ∧
      ¬ IsHom (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit
        (LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
        (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) comul counit
        (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
  ⟨(isStructure_iff ℚ ℚ).2 (FrobeniusAlgebra.self ℚ), linearMap_preserves.1,
    linearMap_preserves.2.1, linearMap_preserves.2.2.1, linearMap_preserves.2.2.2,
    fun h => not_isHom_id_groupAlgebra (isHom_id h.isStructure_target)⟩

end Bialg

section Examples

/-- The coproduct of `ℚ × ℚ`: `(a, b) ↦ e₁ ⊗ a e₁ + e₂ ⊗ b e₂` for the idempotents
`e₁ = (1, 0)`, `e₂ = (0, 1)`. -/
theorem comul_prod (a b : ℚ) :
    (comul (a, b) : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = (1, 0) ⊗ₜ[ℚ] (a, 0) + (0, 1) ⊗ₜ[ℚ] (0, b) := by
  simp [Prod.comul_apply, CommSemiring.comul_apply]

/-- In `(ℚ × ℚ) ⊗ (ℚ × ℚ)`: `a e₁ ⊗ c e₁ = e₁ ⊗ a c e₁`. -/
theorem inl_tmul_inl (a c : ℚ) :
    ((a, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((c, 0) : ℚ × ℚ) = (1, 0) ⊗ₜ[ℚ] (a * c, 0) := by
  have h1 : ((a, 0) : ℚ × ℚ) = a • ((1, 0) : ℚ × ℚ) := by simp
  have h2 : ((a * c, 0) : ℚ × ℚ) = a • ((c, 0) : ℚ × ℚ) := by simp
  rw [h1, h2, TensorProduct.smul_tmul]

/-- In `(ℚ × ℚ) ⊗ (ℚ × ℚ)`: `b e₂ ⊗ d e₂ = e₂ ⊗ b d e₂`. -/
theorem inr_tmul_inr (b d : ℚ) :
    ((0, b) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, d) : ℚ × ℚ) = (0, 1) ⊗ₜ[ℚ] (0, b * d) := by
  have h1 : ((0, b) : ℚ × ℚ) = b • ((0, 1) : ℚ × ℚ) := by simp
  have h2 : ((0, b * d) : ℚ × ℚ) = b • ((0, d) : ℚ × ℚ) := by simp
  rw [h1, h2, TensorProduct.smul_tmul]

/-- `ℚ × ℚ`, with the componentwise product, the coproduct `eᵢ ↦ eᵢ ⊗ eᵢ` and the counit
`(a, b) ↦ a + b`, is a Frobenius algebra. -/
theorem frobeniusAlgebra_prod : FrobeniusAlgebra ℚ (ℚ × ℚ) where
  comul_comp_mul_eq_rTensor := by
    apply TensorProduct.ext'
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [TensorProduct.tmul_add, inl_tmul_inl, inr_tmul_inr]
  comul_comp_mul_eq_lTensor := by
    apply TensorProduct.ext'
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [TensorProduct.add_tmul, inl_tmul_inl, inr_tmul_inr]

/-- The structure maps of `ℚ × ℚ` form a Frobenius algebra structure. -/
theorem isStructure_prod :
    IsStructure (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit :=
  (isStructure_iff ℚ (ℚ × ℚ)).2 frobeniusAlgebra_prod

/-- The structure maps of `ℚ` form a Frobenius algebra structure. -/
theorem isStructure_rat :
    IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit :=
  (isStructure_iff ℚ ℚ).2 (FrobeniusAlgebra.self ℚ)

/-- The multiplication and the unit map of `ℚ`, with the coproduct `r ↦ (r / 2) • (1 ⊗ 1)` and
the counit `r ↦ 2 r`, form a Frobenius algebra structure. -/
theorem isStructure_rat_smul :
    IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ)
      ((2⁻¹ : ℚ) • (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)) ((2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ)) :=
  isStructure_smul isStructure_rat (by norm_num)

/-- The swap of the two factors of the Frobenius algebra `ℚ × ℚ` is a homomorphism. -/
theorem isHom_prodComm :
    IsHom (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit
      (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit
      (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap := by
  refine (isHom_iff_apply _).2 ⟨isStructure_prod, isStructure_prod, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    simp
  · simp
  · rintro ⟨a, b⟩
    simp [add_comm]
  · rintro ⟨a, b⟩
    simp [add_comm]

/-- The first projection `ℚ × ℚ → ℚ` is a map between Frobenius algebras that preserves the
product, the unit and the coproduct, but it is no homomorphism of Frobenius algebras: it does
not preserve the counit. -/
theorem fst_not_isHom :
    IsStructure (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit ∧
      IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit ∧
      LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.mul' ℚ (ℚ × ℚ) =
        LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) ∧
      LinearMap.fst ℚ ℚ ℚ ∘ₗ Algebra.linearMap ℚ (ℚ × ℚ) = Algebra.linearMap ℚ ℚ ∧
      comul ∘ₗ LinearMap.fst ℚ ℚ ℚ =
        TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) ∘ₗ comul ∧
      ¬ IsHom (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit
        (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit (LinearMap.fst ℚ ℚ ℚ) := by
  refine ⟨isStructure_prod, isStructure_rat, ?_, ?_, ?_, fun h => ?_⟩
  · apply TensorProduct.ext'
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp
  · apply LinearMap.ext_ring
    simp
  · apply LinearMap.ext
    rintro ⟨a, b⟩
    simp [CommSemiring.comul_apply]
  · have := LinearMap.congr_fun h.map_counit (0, 1)
    simp at this

/-- The inclusion `ℚ → ℚ × ℚ`, `r ↦ (r, 0)`, is a map between Frobenius algebras that preserves
the product, the coproduct and the counit, but it is no homomorphism of Frobenius algebras: it
does not preserve the unit. -/
theorem inl_not_isHom :
    IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit ∧
      IsStructure (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit ∧
      LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.mul' ℚ ℚ =
        LinearMap.mul' ℚ (ℚ × ℚ) ∘ₗ
          TensorProduct.map (LinearMap.inl ℚ ℚ ℚ) (LinearMap.inl ℚ ℚ ℚ) ∧
      comul ∘ₗ LinearMap.inl ℚ ℚ ℚ =
        TensorProduct.map (LinearMap.inl ℚ ℚ ℚ) (LinearMap.inl ℚ ℚ ℚ) ∘ₗ comul ∧
      counit ∘ₗ LinearMap.inl ℚ ℚ ℚ = counit ∧
      ¬ IsHom (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit
        (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit
        (LinearMap.inl ℚ ℚ ℚ) := by
  refine ⟨isStructure_rat, isStructure_prod, ?_, ?_, ?_, fun h => ?_⟩
  · apply TensorProduct.ext'
    intro a c
    simp
  · apply LinearMap.ext
    intro a
    simp [CommSemiring.comul_apply]
  · apply LinearMap.ext
    intro a
    simp
  · have := LinearMap.congr_fun h.map_unit 1
    simp at this

/-- Twice the identity of the Frobenius algebra `ℚ` is no homomorphism. -/
theorem not_isHom_two_smul :
    ¬ IsHom (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit
      (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ) comul counit
      ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) := fun h => by
  have := LinearMap.congr_fun h.map_unit 1
  simp at this

/-- An algebra map that preserves the pairing `ε ∘ μ` need not be a homomorphism of Frobenius
algebras.  Give `ℚ` the counit `r ↦ 2 r` and the coproduct `r ↦ (r / 2) • (1 ⊗ 1)`; this is
again a Frobenius algebra.  The diagonal map `ℚ → ℚ × ℚ` preserves the product, the unit and
the counit, and it is injective, but it does not preserve the coproduct. -/
theorem diagonal_not_isHom :
    IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ)
        ((2⁻¹ : ℚ) • (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)) ((2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ)) ∧
      IsStructure (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit ∧
      (LinearMap.id.prod LinearMap.id : ℚ →ₗ[ℚ] ℚ × ℚ) ∘ₗ LinearMap.mul' ℚ ℚ =
        LinearMap.mul' ℚ (ℚ × ℚ) ∘ₗ
          TensorProduct.map (LinearMap.id.prod LinearMap.id) (LinearMap.id.prod LinearMap.id) ∧
      (LinearMap.id.prod LinearMap.id : ℚ →ₗ[ℚ] ℚ × ℚ) ∘ₗ Algebra.linearMap ℚ ℚ =
        Algebra.linearMap ℚ (ℚ × ℚ) ∧
      counit ∘ₗ (LinearMap.id.prod LinearMap.id : ℚ →ₗ[ℚ] ℚ × ℚ) =
        (2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ) ∧
      Function.Injective (LinearMap.id.prod LinearMap.id : ℚ →ₗ[ℚ] ℚ × ℚ) ∧
      ¬ IsHom (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ)
        ((2⁻¹ : ℚ) • (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)) ((2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ))
        (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit
        (LinearMap.id.prod LinearMap.id) := by
  refine ⟨isStructure_rat_smul, isStructure_prod, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · apply TensorProduct.ext'
    intro a c
    simp
  · apply LinearMap.ext_ring
    simp
  · apply LinearMap.ext
    intro a
    simp [two_mul]
  · intro a b hab
    simpa using congrArg Prod.fst hab
  · have h1 := LinearMap.congr_fun h.map_comul 1
    have h2 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ
      TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) h1
    simp [CommSemiring.comul_apply] at h2

/-- A map of counital coalgebras that preserves the unit need not be a homomorphism of
Frobenius algebras.  Give `ℚ` the counit `r ↦ 2 r` and the coproduct `r ↦ (r / 2) • (1 ⊗ 1)`;
this is again a Frobenius algebra.  The mean `ℚ × ℚ → ℚ`, `(a, b) ↦ (a + b) / 2`, preserves the
unit, the coproduct and the counit, but not the product. -/
theorem mean_not_isHom :
    IsStructure (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit ∧
      IsStructure (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ)
        ((2⁻¹ : ℚ) • (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)) ((2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ)) ∧
      ((2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) ∘ₗ Algebra.linearMap ℚ (ℚ × ℚ) =
        Algebra.linearMap ℚ ℚ ∧
      ((2⁻¹ : ℚ) • (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)) ∘ₗ
          ((2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) =
        TensorProduct.map ((2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ))
          ((2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) ∘ₗ comul ∧
      ((2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ)) ∘ₗ
          ((2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) = counit ∧
      ¬ IsHom (LinearMap.mul' ℚ (ℚ × ℚ)) (Algebra.linearMap ℚ (ℚ × ℚ)) comul counit
        (LinearMap.mul' ℚ ℚ) (Algebra.linearMap ℚ ℚ)
        ((2⁻¹ : ℚ) • (comul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)) ((2 : ℚ) • (counit : ℚ →ₗ[ℚ] ℚ))
        ((2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) := by
  refine ⟨isStructure_prod, isStructure_rat_smul, ?_, ?_, ?_, fun h => ?_⟩
  · apply LinearMap.ext_ring
    simp
    norm_num
  · apply LinearMap.ext
    rintro ⟨a, b⟩
    apply (TensorProduct.lid ℚ ℚ).injective
    simp [CommSemiring.comul_apply]
    ring
  · apply LinearMap.ext
    rintro ⟨a, b⟩
    simp
    ring
  · have := LinearMap.congr_fun h.map_mul (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)))
    simp at this

end Examples

end FrobeniusAlgebra.HomSanity
