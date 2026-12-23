/-
The monoidal category of finite-dimensional comodules over a bialgebra.
-/
import Canon.Comodule.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensor products of comodules over a bialgebra

For a bialgebra `A` over a field `k`, the tensor product of two right comodules `M`, `N` is
the vector space `M ⊗ N` with the coaction that coacts on both factors and multiplies the
two resulting elements of `A`. With the ground field as unit, and the associativity and
unit isomorphisms of vector spaces, the finite-dimensional comodules form a monoidal
category whose tensor product is bilinear on morphisms.

## Main definitions

* `FDComod.mulTensor`: the linear map `(M ⊗ B) ⊗ (N ⊗ B) → (M ⊗ N) ⊗ B` multiplying the
  two `B`-factors.
* `FDComod.tensorObj`, `FDComod.unitObj`: tensor product and unit comodule.
* `FDComod.monoidalCategory`: the monoidal structure on `FDComod k A`.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

section MulTensor

variable (k : Type u) [CommSemiring k] (M N B : Type*) [AddCommMonoid M] [Module k M]
  [AddCommMonoid N] [Module k N] [Semiring B] [Algebra k B]

/-- The linear map `(M ⊗ B) ⊗ (N ⊗ B) → (M ⊗ N) ⊗ B` that brings the two module factors
together and multiplies the two factors from the algebra `B`:
`(m ⊗ a) ⊗ (n ⊗ b) ↦ (m ⊗ n) ⊗ (a * b)`. -/
def mulTensor : (M ⊗[k] B) ⊗[k] (N ⊗[k] B) →ₗ[k] (M ⊗[k] N) ⊗[k] B :=
  (LinearMap.mul' k B).lTensor (M ⊗[k] N) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k M B N B).toLinearMap

@[simp]
theorem mulTensor_tmul (m : M) (a : B) (n : N) (b : B) :
    mulTensor k M N B ((m ⊗ₜ[k] a) ⊗ₜ[k] (n ⊗ₜ[k] b)) = (m ⊗ₜ[k] n) ⊗ₜ[k] (a * b) := by
  simp [mulTensor]

end MulTensor

section MulTensorLemmas

variable {k : Type u} [CommSemiring k] {M N M' N' B B' : Type*} [AddCommMonoid M] [Module k M]
  [AddCommMonoid N] [Module k N] [AddCommMonoid M'] [Module k M'] [AddCommMonoid N']
  [Module k N'] [Semiring B] [Algebra k B] [Semiring B'] [Algebra k B']

/-- `mulTensor` is natural in the two module arguments. -/
theorem mulTensor_comp_map (f : M →ₗ[k] M') (g : N →ₗ[k] N') :
    mulTensor k M' N' B ∘ₗ TensorProduct.map (f.rTensor B) (g.rTensor B) =
      (TensorProduct.map f g).rTensor B ∘ₗ mulTensor k M N B := by
  apply TensorProduct.ext_fourfold'
  intro m a n b
  simp

/-- `mulTensor` is compatible with a homomorphism of algebras in the last argument. -/
theorem lTensor_comp_mulTensor (φ : B →ₐ[k] B') :
    φ.toLinearMap.lTensor (M ⊗[k] N) ∘ₗ mulTensor k M N B =
      mulTensor k M N B' ∘ₗ
        TensorProduct.map (φ.toLinearMap.lTensor M) (φ.toLinearMap.lTensor N) := by
  apply TensorProduct.ext_fourfold'
  intro m a n b
  simp

/-- Multiplying the algebra factors of four-fold tensors in two steps agrees with
multiplying in the algebra `B ⊗ B`. -/
theorem assoc_comp_mulTensor_mulTensor :
    (TensorProduct.assoc k (M ⊗[k] N) B B).toLinearMap ∘ₗ
        (mulTensor k M N B).rTensor B ∘ₗ mulTensor k (M ⊗[k] B) (N ⊗[k] B) B =
      mulTensor k M N (B ⊗[k] B) ∘ₗ
        TensorProduct.map (TensorProduct.assoc k M B B).toLinearMap
          (TensorProduct.assoc k N B B).toLinearMap := by
  apply TensorProduct.ext_fourfold'
  intro x a y b
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m a' =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul n b' => simp
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

/-- `mulTensor` is associative: multiplying three algebra factors in either order of
bracketing agrees, through the associativity isomorphisms of tensor products. -/
theorem mulTensor_assoc {P : Type*} [AddCommMonoid P] [Module k P] :
    (TensorProduct.assoc k M N P).toLinearMap.rTensor B ∘ₗ mulTensor k (M ⊗[k] N) P B ∘ₗ
        (mulTensor k M N B).rTensor (P ⊗[k] B) =
      mulTensor k M (N ⊗[k] P) B ∘ₗ (mulTensor k N P B).lTensor (M ⊗[k] B) ∘ₗ
        (TensorProduct.assoc k (M ⊗[k] B) (N ⊗[k] B) (P ⊗[k] B)).toLinearMap := by
  ext m a n b p c
  simp [mul_assoc]

/-- Multiplying by the unit of the algebra on the left: `mulTensor` on `(c ⊗ 1) ⊗ x`. -/
theorem mulTensor_one_left (c : k) (x : N ⊗[k] B) :
    (TensorProduct.lid k N).toLinearMap.rTensor B
        (mulTensor k k N B ((c ⊗ₜ[k] (1 : B)) ⊗ₜ[k] x)) = c • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul n b => simp [TensorProduct.smul_tmul']
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]

/-- Multiplying by the unit of the algebra on the right: `mulTensor` on `x ⊗ (c ⊗ 1)`. -/
theorem mulTensor_one_right (c : k) (x : M ⊗[k] B) :
    (TensorProduct.rid k M).toLinearMap.rTensor B
        (mulTensor k M k B (x ⊗ₜ[k] (c ⊗ₜ[k] (1 : B)))) = c • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m b => simp [TensorProduct.smul_tmul']
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂, smul_add]

end MulTensorLemmas

section Tensor

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The coaction on a tensor product of two comodules: coact on both factors, then
multiply the two elements of `A`. -/
def tensorCoact (M N : FDComod k A) : M ⊗[k] N →ₗ[k] (M ⊗[k] N) ⊗[k] A :=
  mulTensor k M N A ∘ₗ TensorProduct.map M.coact N.coact

theorem tensorCoact_tmul (M N : FDComod k A) (m : M) (n : N) :
    tensorCoact M N (m ⊗ₜ[k] n) = mulTensor k M N A (M.coact m ⊗ₜ[k] N.coact n) := rfl

theorem tensorCoact_coassoc (M N : FDComod k A) :
    (TensorProduct.assoc k (M ⊗[k] N) A A).toLinearMap ∘ₗ
        (tensorCoact M N).rTensor A ∘ₗ tensorCoact M N =
      (Coalgebra.comul (R := k) (A := A)).lTensor (M ⊗[k] N) ∘ₗ tensorCoact M N := by
  have h1 : ∀ z : (M ⊗[k] A) ⊗[k] (N ⊗[k] A),
      (tensorCoact M N).rTensor A (mulTensor k M N A z) =
        (mulTensor k M N A).rTensor A (mulTensor k (M ⊗[k] A) (N ⊗[k] A) A
          (TensorProduct.map (M.coact.rTensor A) (N.coact.rTensor A) z)) := by
    intro z
    have h := LinearMap.congr_fun (mulTensor_comp_map (B := A) M.coact N.coact) z
    simp only [LinearMap.comp_apply] at h
    rw [h, ← LinearMap.comp_apply (LinearMap.rTensor A (mulTensor k M N A)),
      ← LinearMap.rTensor_comp]
    rfl
  have h2 : ∀ z : (M ⊗[k] A) ⊗[k] (N ⊗[k] A),
      (Coalgebra.comul (R := k) (A := A)).lTensor (M ⊗[k] N) (mulTensor k M N A z) =
        mulTensor k M N (A ⊗[k] A) (TensorProduct.map
          ((Coalgebra.comul (R := k) (A := A)).lTensor M)
          ((Coalgebra.comul (R := k) (A := A)).lTensor N) z) :=
    fun z => LinearMap.congr_fun
      (lTensor_comp_mulTensor (k := k) (M := M) (N := N) (Bialgebra.comulAlgHom k A)) z
  have h3 : ∀ w : ((M ⊗[k] A) ⊗[k] A) ⊗[k] ((N ⊗[k] A) ⊗[k] A),
      TensorProduct.assoc k (M ⊗[k] N) A A ((mulTensor k M N A).rTensor A
          (mulTensor k (M ⊗[k] A) (N ⊗[k] A) A w)) =
        mulTensor k M N (A ⊗[k] A) (TensorProduct.map
          (TensorProduct.assoc k M A A).toLinearMap (TensorProduct.assoc k N A A).toLinearMap w) :=
    fun w => LinearMap.congr_fun
      (assoc_comp_mulTensor_mulTensor (k := k) (M := M) (N := N) (B := A)) w
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorCoact_tmul, h1, h2, h3,
    TensorProduct.map_tmul, coassoc_apply]

theorem tensorCoact_counit (M N : FDComod k A) :
    (Coalgebra.counit (R := k) (A := A)).lTensor (M ⊗[k] N) ∘ₗ tensorCoact M N =
      (TensorProduct.mk k (M ⊗[k] N) k).flip 1 := by
  have h2 := lTensor_comp_mulTensor (k := k) (M := M) (N := N) (Bialgebra.counitAlgHom k A)
  have h3 : (Bialgebra.counitAlgHom k A).toLinearMap = Coalgebra.counit := rfl
  rw [h3] at h2
  rw [tensorCoact, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, ← TensorProduct.map_comp,
    M.counit, N.counit]
  apply TensorProduct.ext'
  intro m n
  simp

/-- The tensor product of two comodules over a bialgebra: the tensor product of the
underlying vector spaces, with coaction `m ⊗ n ↦ ∑ (mᵢ ⊗ nⱼ) ⊗ (aᵢ * bⱼ)` when
`m ↦ ∑ mᵢ ⊗ aᵢ` and `n ↦ ∑ nⱼ ⊗ bⱼ`. -/
abbrev tensorObj (M N : FDComod k A) : FDComod k A where
  carrier := M ⊗[k] N
  coact := tensorCoact M N
  coassoc := tensorCoact_coassoc M N
  counit := tensorCoact_counit M N

/-- The unit comodule: the ground field, with coaction `c ↦ c ⊗ 1`. -/
abbrev unitObj (k : Type u) (A : Type v) [Field k] [Semiring A] [Bialgebra k A] : FDComod k A where
  carrier := k
  coact := (TensorProduct.mk k k A).flip 1
  coassoc := by
    ext
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  counit := by
    ext
    simp

end Tensor

section Monoidal

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

@[simp]
theorem tensorObj_coact (M N : FDComod k A) : (tensorObj M N).coact = tensorCoact M N := rfl

@[simp]
theorem unitObj_coact_apply (c : k) : (unitObj k A).coact c = c ⊗ₜ[k] (1 : A) := rfl

/-- A linear isomorphism between comodules that commutes with the coactions is an
isomorphism of comodules: its inverse commutes with the coactions as well. -/
def isoOfLinearEquiv {M N : FDComod k A} (e : M ≃ₗ[k] N)
    (h : N.coact ∘ₗ e.toLinearMap = e.toLinearMap.rTensor A ∘ₗ M.coact) : M ≅ N where
  hom := ofHom e.toLinearMap h
  inv := ofHom e.symm.toLinearMap (by
    have h1 : ∀ v, N.coact (e v) = e.toLinearMap.rTensor A (M.coact v) :=
      fun v => LinearMap.congr_fun h v
    ext w
    have h2 := h1 (e.symm w)
    rw [LinearEquiv.apply_symm_apply] at h2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    simp)
  hom_inv_id := hom_ext (by ext v; simp)
  inv_hom_id := hom_ext (by ext v; simp)

theorem tensorCoact_map {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N') :
    tensorCoact M' N' ∘ₗ TensorProduct.map (Hom.toLinearMap f) (Hom.toLinearMap g) =
      (TensorProduct.map (Hom.toLinearMap f) (Hom.toLinearMap g)).rTensor A ∘ₗ
        tensorCoact M N := by
  have h := fun z => LinearMap.congr_fun
    (mulTensor_comp_map (B := A) (Hom.toLinearMap f) (Hom.toLinearMap g)) z
  simp only [LinearMap.comp_apply] at h
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, tensorCoact_tmul, Hom.comm_apply,
    ← h]

/-- The tensor product of two morphisms of comodules is the tensor product of the
underlying linear maps. -/
def tensorHom {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj M N ⟶ tensorObj M' N' :=
  ofHom (TensorProduct.map (Hom.toLinearMap f) (Hom.toLinearMap g)) (tensorCoact_map f g)

theorem assoc_comm (M N P : FDComod k A) :
    (tensorObj M (tensorObj N P)).coact ∘ₗ (TensorProduct.assoc k M N P).toLinearMap =
      (TensorProduct.assoc k M N P).toLinearMap.rTensor A ∘ₗ
        (tensorObj (tensorObj M N) P).coact := by
  have h := fun z => LinearMap.congr_fun
    (mulTensor_assoc (k := k) (M := M) (N := N) (B := A) (P := P)) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  apply TensorProduct.ext_threefold
  intro m n p
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  have h' := h ((M.coact m ⊗ₜ[k] N.coact n) ⊗ₜ[k] P.coact p)
  simp only [LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] at h'
  exact h'.symm

/-- The associativity isomorphism of comodules, given by that of vector spaces. -/
def associator (M N P : FDComod k A) :
    tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  isoOfLinearEquiv (TensorProduct.assoc k M N P) (assoc_comm M N P)

theorem lid_comm (M : FDComod k A) :
    M.coact ∘ₗ (TensorProduct.lid k M).toLinearMap =
      (TensorProduct.lid k M).toLinearMap.rTensor A ∘ₗ (tensorObj (unitObj k A) M).coact := by
  apply TensorProduct.ext'
  intro c m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul]
  exact (mulTensor_one_left c (M.coact m)).symm

theorem rid_comm (M : FDComod k A) :
    M.coact ∘ₗ (TensorProduct.rid k M).toLinearMap =
      (TensorProduct.rid k M).toLinearMap.rTensor A ∘ₗ (tensorObj M (unitObj k A)).coact := by
  apply TensorProduct.ext'
  intro m c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul]
  exact (mulTensor_one_right c (M.coact m)).symm

/-- The left unit isomorphism `k ⊗ M ≅ M` of comodules, given by scalar multiplication. -/
def leftUnitor (M : FDComod k A) : tensorObj (unitObj k A) M ≅ M :=
  isoOfLinearEquiv (TensorProduct.lid k M) (lid_comm M)

/-- The right unit isomorphism `M ⊗ k ≅ M` of comodules, given by scalar multiplication. -/
def rightUnitor (M : FDComod k A) : tensorObj M (unitObj k A) ≅ M :=
  isoOfLinearEquiv (TensorProduct.rid k M) (rid_comm M)

@[simp]
theorem toLinearMap_tensorHom {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N') :
    Hom.toLinearMap (tensorHom f g) =
      TensorProduct.map (Hom.toLinearMap f) (Hom.toLinearMap g) := rfl

@[simp]
theorem toLinearMap_associator_hom (M N P : FDComod k A) :
    Hom.toLinearMap (associator M N P).hom = (TensorProduct.assoc k M N P).toLinearMap := rfl

@[simp]
theorem toLinearMap_associator_inv (M N P : FDComod k A) :
    Hom.toLinearMap (associator M N P).inv =
      (TensorProduct.assoc k M N P).symm.toLinearMap := rfl

@[simp]
theorem toLinearMap_leftUnitor_hom (M : FDComod k A) :
    Hom.toLinearMap (leftUnitor M).hom = (TensorProduct.lid k M).toLinearMap := rfl

@[simp]
theorem toLinearMap_rightUnitor_hom (M : FDComod k A) :
    Hom.toLinearMap (rightUnitor M).hom = (TensorProduct.rid k M).toLinearMap := rfl

theorem tensorHom_id_id (M N : FDComod k A) :
    tensorHom (𝟙 M) (𝟙 N) = 𝟙 (tensorObj M N) :=
  hom_ext (TensorProduct.map_id)

theorem tensorHom_comp {M₁ M₂ M₃ N₁ N₂ N₃ : FDComod k A} (f₁ : M₁ ⟶ M₂) (f₂ : N₁ ⟶ N₂)
    (g₁ : M₂ ⟶ M₃) (g₂ : N₂ ⟶ N₃) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  hom_ext (TensorProduct.map_comp _ _ _ _).symm

theorem associator_naturality {M₁ M₂ M₃ N₁ N₂ N₃ : FDComod k A} (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂)
    (f₃ : M₃ ⟶ N₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator N₁ N₂ N₃).hom =
      (associator M₁ M₂ M₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro x y z
  rfl

theorem leftUnitor_naturality {M N : FDComod k A} (f : M ⟶ N) :
    tensorHom (𝟙 (unitObj k A)) f ≫ (leftUnitor N).hom = (leftUnitor M).hom ≫ f := by
  apply hom_ext
  apply TensorProduct.ext'
  intro c m
  change c • Hom.toLinearMap f m = Hom.toLinearMap f (c • m)
  rw [map_smul]

theorem rightUnitor_naturality {M N : FDComod k A} (f : M ⟶ N) :
    tensorHom f (𝟙 (unitObj k A)) ≫ (rightUnitor N).hom = (rightUnitor M).hom ≫ f := by
  apply hom_ext
  apply TensorProduct.ext'
  intro m c
  change c • Hom.toLinearMap f m = Hom.toLinearMap f (c • m)
  rw [map_smul]

theorem pentagon (W X Y Z : FDComod k A) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫ (associator W (tensorObj X Y) Z).hom ≫
        tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  apply hom_ext
  apply TensorProduct.ext_fourfold
  intro w x y z
  rfl

theorem triangle (M N : FDComod k A) :
    (associator M (unitObj k A) N).hom ≫ tensorHom (𝟙 M) (leftUnitor N).hom =
      tensorHom (rightUnitor M).hom (𝟙 N) := by
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro m c n
  change m ⊗ₜ[k] (c • n) = (c • m) ⊗ₜ[k] n
  rw [TensorProduct.smul_tmul]

/-- The monoidal category of finite-dimensional right comodules over a bialgebra `A`.
The tensor product of `M` and `N` is the tensor product of vector spaces with the coaction
that coacts on each factor and multiplies the resulting elements of `A`; morphisms are
tensored as linear maps; the unit is the ground field with coaction `c ↦ c ⊗ 1`; the
associativity and unit isomorphisms are those of vector spaces.

See more: egno-tensor-categories p.110 -/
instance monoidalCategory : MonoidalCategory (FDComod k A) where
  tensorObj := tensorObj
  whiskerLeft M _ _ g := tensorHom (𝟙 M) g
  whiskerRight f N := tensorHom f (𝟙 N)
  tensorHom := tensorHom
  tensorUnit := unitObj k A
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def f g := by rw [tensorHom_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id := tensorHom_id_id
  tensorHom_comp_tensorHom := tensorHom_comp
  whiskerLeft_id := tensorHom_id_id
  id_whiskerRight := tensorHom_id_id
  associator_naturality := associator_naturality
  leftUnitor_naturality := leftUnitor_naturality
  rightUnitor_naturality := rightUnitor_naturality
  pentagon := pentagon
  triangle := triangle

/-- The tensor product of comodule maps is additive in each variable. -/
instance instMonoidalPreadditive : MonoidalPreadditive (FDComod k A) where
  whiskerLeft_zero := hom_ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := hom_ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.map_add_left _ _ _)

/-- The tensor product of comodule maps is linear in each variable. -/
instance instMonoidalLinear : MonoidalLinear k (FDComod k A) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (TensorProduct.map_smul_right _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (TensorProduct.map_smul_left _ _ _)

end Monoidal

end FDComod
