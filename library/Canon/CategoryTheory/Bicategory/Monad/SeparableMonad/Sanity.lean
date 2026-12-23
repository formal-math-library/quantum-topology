import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.TensorCat.SeparableAlgebra.Sanity
import Mathlib.Algebra.Algebra.Prod
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Prod

namespace CategoryTheory.SeparableMonadSanity

universe w v u

section General

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a : B} (p : a ⟶ a) [MonObj p]

/-- Link with the library's bundled sections: a monad is separable iff it has a
`SeparabilitySection`. -/
theorem isSeparableMonad_iff_nonempty_separabilitySection :
    IsSeparableMonad p ↔ Nonempty (SeparabilitySection p) :=
  ⟨fun ⟨c, h1, h2, h3⟩ => ⟨⟨c, h3, h1, h2⟩⟩,
    fun ⟨s⟩ => ⟨s.sec, s.mul_sec_dom, s.mul_sec_cod, s.sec_mul⟩⟩

/-- The multiplication of a separable monad is a split epimorphism. -/
theorem isSplitEpi_mul_of_isSeparableMonad (h : IsSeparableMonad p) :
    IsSplitEpi (MonObj.mul : p ≫ p ⟶ p) := by
  obtain ⟨c, -, -, h3⟩ := h
  exact ⟨⟨⟨c, h3⟩⟩⟩

/-- An idempotent monad (one whose multiplication is invertible) is separable, with section the
inverse of the multiplication. -/
theorem isSeparableMonad_of_isIso_mul [IsIso (MonObj.mul : p ≫ p ⟶ p)] : IsSeparableMonad p := by
  have hassoc : (MonObj.mul : p ≫ p ⟶ p) ▷ p ≫ (MonObj.mul : p ≫ p ⟶ p) =
      (α_ p p p).hom ≫ p ◁ (MonObj.mul : p ≫ p ⟶ p) ≫ (MonObj.mul : p ≫ p ⟶ p) :=
    MonObj.mul_assoc p
  have h1 : (MonObj.mul : p ≫ p ⟶ p) ▷ p = (α_ p p p).hom ≫ p ◁ (MonObj.mul : p ≫ p ⟶ p) := by
    rw [← cancel_mono (MonObj.mul : p ≫ p ⟶ p), hassoc, Category.assoc]
  refine ⟨inv (MonObj.mul : p ≫ p ⟶ p), ?_, ?_, IsIso.inv_hom_id _⟩
  · rw [IsIso.hom_inv_id, h1, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp,
      IsIso.inv_hom_id, Bicategory.whiskerLeft_id]
    rfl
  · rw [IsIso.hom_inv_id, ← h1, ← Bicategory.comp_whiskerRight, IsIso.inv_hom_id,
      Bicategory.id_whiskerRight]
    rfl

/-- The identity monad on an object is separable. -/
theorem isSeparableMonad_id (a : B) :
    IsSeparableMonad (MonoidalCategoryStruct.tensorUnit (a ⟶ a)) :=
  haveI : IsIso (MonObj.mul : MonoidalCategoryStruct.tensorUnit (a ⟶ a) ≫
      MonoidalCategoryStruct.tensorUnit (a ⟶ a) ⟶ MonoidalCategoryStruct.tensorUnit (a ⟶ a)) :=
    inferInstanceAs (IsIso (λ_ (𝟙 a)).hom)
  isSeparableMonad_of_isIso_mul _

end General

section Delooping

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoid object `X` of a monoidal category `C`, as a monad on the object of the one-object
bicategory of `C`. -/
abbrev deloop (X : C) : MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C := X

/-- The monad structure on `deloop X` of a monoid object `X`. -/
abbrev deloopMonObj (X : C) [MonObj X] :
    @MonObj _ _ (instMonoidalCategoryHom (MonoidalSingleObj.star C)) (deloop X) :=
  @MonObj.mk _ _ (instMonoidalCategoryHom (MonoidalSingleObj.star C)) (deloop X)
    (MonObj.one (X := X)) (MonObj.mul (X := X)) (MonObj.one_mul X) (MonObj.mul_one X)
    (MonObj.mul_assoc X)

/-- In the one-object bicategory of a monoidal category, a monoid object is a separable monad iff
it is a separable algebra object: its multiplication has a section that is a map of bimodules. -/
theorem isSeparableMonad_deloop_iff (X : C) [MonObj X] :
    @Bicategory.IsSeparableMonad _ _ _ (deloop X) (deloopMonObj X) ↔ ∃ c : X ⟶ X ⊗ X,
      (MonObj.mul : X ⊗ X ⟶ X) ≫ c = X ◁ c ≫ (α_ X X X).inv ≫ (MonObj.mul : X ⊗ X ⟶ X) ▷ X ∧
      (MonObj.mul : X ⊗ X ⟶ X) ≫ c = c ▷ X ≫ (α_ X X X).hom ≫ X ◁ (MonObj.mul : X ⊗ X ⟶ X) ∧
      c ≫ (MonObj.mul : X ⊗ X ⟶ X) = 𝟙 X :=
  Iff.rfl

/-- In the one-object bicategory of a monoidal category, the separable monads are the separable
algebra objects `TensorCat.IsSeparableAlgebra` of the monoidal category. -/
theorem isSeparableMonad_deloop_iff_isSeparableAlgebra (X : C) [MonObj X] :
    @Bicategory.IsSeparableMonad _ _ _ (deloop X) (deloopMonObj X) ↔
      TensorCat.IsSeparableAlgebra X :=
  (isSeparableMonad_deloop_iff X).trans <| exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1.symm, h2.symm⟩, fun ⟨h3, h1, h2⟩ => ⟨h1.symm, h2.symm, h3⟩⟩

end Delooping

section Types

open MonoidalCategory

/-- A monoid `M`, as a monoid object of the cartesian monoidal category of types. -/
abbrev typeMonObj (M : Type) [Monoid M] : MonObj (M : Type) where
  one := TypeCat.ofHom fun _ => (1 : M)
  mul := TypeCat.ofHom fun x => x.1 * x.2
  one_mul := by ext ⟨u, x⟩; exact one_mul x
  mul_one := by ext ⟨x, u⟩; exact mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z

/-- A monoid `M`, as a monad on the object of the one-object bicategory of the cartesian monoidal
category of types. -/
abbrev monoidMonad (M : Type) [Monoid M] :
    @MonObj _ _ (instMonoidalCategoryHom (MonoidalSingleObj.star Type)) (deloop (M : Type)) :=
  @deloopMonObj _ _ _ M (typeMonObj M)

/-- Among monoids in sets, only the trivial one is a separable monad: a bimodule section
`c` of the multiplication has `c x = (x a, b) = (a, b x)` with `a b = 1`, which forces `x = 1`. -/
theorem isSeparableMonad_monoid_iff (M : Type) [Monoid M] :
    @Bicategory.IsSeparableMonad _ _ _ (deloop (M : Type)) (monoidMonad M) ↔ ∀ x : M, x = 1 := by
  rw [@isSeparableMonad_deloop_iff _ _ _ M (typeMonObj M)]
  constructor
  · rintro ⟨c, hl, hr, hs⟩ x
    have h1 : (c (1 : M)).1 * (c (1 : M)).2 = 1 := congrArg (fun f : M ⟶ M => f 1) hs
    have h2 : c (x * 1) = (x * (c 1).1, (c 1).2) :=
      congrArg (fun f : (M : Type) ⊗ M ⟶ (M : Type) ⊗ M => f (x, 1)) hl
    have h3 : c (1 * x) = ((c 1).1, (c 1).2 * x) :=
      congrArg (fun f : (M : Type) ⊗ M ⟶ (M : Type) ⊗ M => f (1, x)) hr
    rw [mul_one] at h2
    rw [one_mul] at h3
    have h4 : x * (c 1).1 = (c 1).1 := (Prod.ext_iff.1 (h2.symm.trans h3)).1
    calc x = x * ((c 1).1 * (c 1).2) := by rw [h1, mul_one]
      _ = 1 := by rw [← mul_assoc, h4, h1]
  · intro h
    have hM : Subsingleton M := ⟨fun x y => (h x).trans (h y).symm⟩
    refine ⟨TypeCat.ofHom fun x => (x, x), ?_, ?_, ?_⟩
    · ext x <;> exact Subsingleton.elim _ _
    · ext x <;> exact Subsingleton.elim _ _
    · ext x
      exact Subsingleton.elim _ _

/-- The trivial monoid is a separable monad. -/
theorem isSeparableMonad_punit :
    @Bicategory.IsSeparableMonad _ _ _ (deloop (PUnit : Type)) (monoidMonad PUnit) :=
  (isSeparableMonad_monoid_iff PUnit).2 fun _ => rfl

/-- The multiplicative monoid of natural numbers is a monad that is not separable. -/
theorem not_isSeparableMonad_nat :
    ¬ @Bicategory.IsSeparableMonad _ _ _ (deloop (ℕ : Type)) (monoidMonad ℕ) := fun h =>
  absurd ((isSeparableMonad_monoid_iff ℕ).1 h 0) (by decide)

end Types

section Vect

open MonoidalCategory TensorProduct

/-- The algebra `ℚ × ℚ`, as a monoid object of the monoidal category of `ℚ`-vector spaces. -/
noncomputable abbrev prodAlgMonObj : MonObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × ℚ))

/-- The algebra `ℚ × ℚ`, as a monad on the object of the one-object bicategory of `ℚ`-vector
spaces. -/
noncomputable abbrev prodAlgMonad : @MonObj _ _ (instMonoidalCategoryHom (MonoidalSingleObj.star (ModuleCat.{0} ℚ)))
    (deloop (ModuleCat.of ℚ (ℚ × ℚ))) :=
  @deloopMonObj _ _ _ (ModuleCat.of ℚ (ℚ × ℚ)) prodAlgMonObj

/-- The map `a ↦ a e₁ ⊗ e₁ + a e₂ ⊗ e₂` of `ℚ × ℚ`, for the idempotents `e₁ = (1, 0)` and
`e₂ = (0, 1)`. -/
noncomputable abbrev prodAlgSection : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  (TensorProduct.mk ℚ (ℚ × ℚ) (ℚ × ℚ)).flip (1, 0) ∘ₗ (LinearMap.mul ℚ (ℚ × ℚ)).flip (1, 0) +
    (TensorProduct.mk ℚ (ℚ × ℚ) (ℚ × ℚ)).flip (0, 1) ∘ₗ (LinearMap.mul ℚ (ℚ × ℚ)).flip (0, 1)

theorem prodAlgSection_apply (a : ℚ × ℚ) :
    prodAlgSection a = (a * (1, 0)) ⊗ₜ[ℚ] (1, 0) + (a * (0, 1)) ⊗ₜ[ℚ] (0, 1) := rfl

/-- A classical separable algebra: `ℚ × ℚ` is a separable monad, with section
`a ↦ a e₁ ⊗ e₁ + a e₂ ⊗ e₂`. -/
theorem isSeparableMonad_prodAlg :
    @Bicategory.IsSeparableMonad _ _ _ (deloop (ModuleCat.of ℚ (ℚ × ℚ))) prodAlgMonad := by
  rw [@isSeparableMonad_deloop_iff _ _ _ (ModuleCat.of ℚ (ℚ × ℚ)) prodAlgMonObj]
  let _ : MonObj (ModuleCat.of ℚ (ℚ × ℚ)) := prodAlgMonObj
  refine ⟨ModuleCat.ofHom prodAlgSection, ?_, ?_, ?_⟩
  · apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    have hR : ∀ x y z : ℚ × ℚ, (MonObj.mul ▷ ModuleCat.of ℚ (ℚ × ℚ)).hom
        ((α_ (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ))).inv.hom
          (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z))) = (x * y) ⊗ₜ[ℚ] z := fun x y z => rfl
    change prodAlgSection (a * b) = (MonObj.mul ▷ ModuleCat.of ℚ (ℚ × ℚ)).hom
      ((α_ (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ))).inv.hom
        (a ⊗ₜ[ℚ] prodAlgSection b))
    rw [prodAlgSection_apply, prodAlgSection_apply, TensorProduct.tmul_add, map_add, map_add,
      hR, hR, mul_assoc, mul_assoc]
  · apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    have hL : ∀ x y z : ℚ × ℚ, (ModuleCat.of ℚ (ℚ × ℚ) ◁ MonObj.mul).hom
        ((α_ (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ))).hom.hom
          ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z)) = x ⊗ₜ[ℚ] (y * z) := fun x y z => rfl
    change prodAlgSection (a * b) = (ModuleCat.of ℚ (ℚ × ℚ) ◁ MonObj.mul).hom
      ((α_ (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ))).hom.hom
        (prodAlgSection a ⊗ₜ[ℚ] b))
    rw [prodAlgSection_apply, prodAlgSection_apply, TensorProduct.add_tmul, map_add, map_add,
      hL, hL]
    have h1 : a * b * (1, 0) = b.1 • (a * (1, 0)) := by ext <;> simp [mul_comm]
    have h2 : a * b * (0, 1) = b.2 • (a * (0, 1)) := by ext <;> simp [mul_comm]
    have h3 : ((1, 0) : ℚ × ℚ) * b = b.1 • (1, 0) := by ext <;> simp
    have h4 : ((0, 1) : ℚ × ℚ) * b = b.2 • (0, 1) := by ext <;> simp
    rw [h1, h2, h3, h4, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change (LinearMap.mul' ℚ (ℚ × ℚ)) (prodAlgSection a) = a
    rw [prodAlgSection_apply, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply]
    ext <;> simp

/-- In `(ℚ × ℚ) ⊗ (ℚ × ℚ)` the tensor `e₁ ⊗ e₂` is not zero. -/
theorem prodAlg_tmul_ne_zero : ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ)
    (LinearMap.snd ℚ ℚ ℚ))) h
  simp at this

/-- The multiplication of `ℚ × ℚ` is not invertible (`e₁ ⊗ e₂ ↦ 0`): this separable monad is not
an idempotent monad. -/
theorem not_isIso_mul_prodAlg :
    ¬ IsIso (@MonObj.mul _ _ _ (ModuleCat.of ℚ (ℚ × ℚ)) prodAlgMonObj) := by
  intro h
  have hinj := ((ConcreteCategory.isIso_iff_bijective _).1 h).1
  have h0 : (@MonObj.mul _ _ _ (ModuleCat.of ℚ (ℚ × ℚ)) prodAlgMonObj).hom
      (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) = 0 := by
    change (LinearMap.mul' ℚ (ℚ × ℚ)) _ = 0
    rw [LinearMap.mul'_apply]
    ext <;> simp
  exact prodAlg_tmul_ne_zero (hinj (h0.trans (map_zero _).symm))

end Vect

section Algebra

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

/-- A `k`-algebra `A`, as a monad on the object of the one-object bicategory of `k`-modules. -/
noncomputable abbrev algebraMonad :
    @MonObj _ _ (instMonoidalCategoryHom (MonoidalSingleObj.star (ModuleCat.{u} k)))
      (deloop (ModuleCat.of k A)) :=
  @deloopMonObj _ _ _ (ModuleCat.of k A)
    (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A))

/-- A `k`-algebra is a separable monad exactly when it is separable in the classical sense: it has
a separability idempotent. -/
theorem isSeparableMonad_algebra_iff :
    @Bicategory.IsSeparableMonad _ _ _ (deloop (ModuleCat.of k A)) (algebraMonad k A) ↔
      Frobenius.IsSeparableAlgebra k A :=
  (@isSeparableMonad_deloop_iff_isSeparableAlgebra _ _ _ (ModuleCat.of k A)
    (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A))).trans
    TensorCat.isSeparableAlgebra_moduleCat_iff

/-- The algebra of `n × n` matrices, the endomorphisms of `kⁿ`, is a separable monad: for `n ≠ 0`
the section of the multiplication comes from the separability idempotent `∑ᵢ Eᵢₐ ⊗ Eₐᵢ`, for any
fixed index `a`. -/
theorem isSeparableMonad_matrix (n : ℕ) :
    @Bicategory.IsSeparableMonad _ _ _ (deloop (ModuleCat.of k (Matrix (Fin n) (Fin n) k)))
      (algebraMonad k (Matrix (Fin n) (Fin n) k)) :=
  (isSeparableMonad_algebra_iff k _).2 Frobenius.MatrixWitness.isSeparableAlgebra_matrix

/-- The algebra of dual numbers `k[ε]`, `ε² = 0`, is a monad that is not separable. -/
theorem not_isSeparableMonad_dualNumber [Nontrivial k] :
    ¬ @Bicategory.IsSeparableMonad _ _ _ (deloop (ModuleCat.of k (DualNumber k)))
      (algebraMonad k (DualNumber k)) := fun h =>
  Frobenius.DualNumberWitness.not_isSeparableAlgebra_dualNumber
    ((isSeparableMonad_algebra_iff k _).1 h)

end Algebra

end CategoryTheory.SeparableMonadSanity
