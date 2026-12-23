/-
Modules over a commutative algebra as bimodules.
-/
import Canon.Subfactor.BimodCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Modules over a commutative algebra as bimodules

Over a commutative algebra `A` a module is a bimodule on which the left and the right action
agree.  This makes the category of `A`-modules, with its usual tensor product, a full monoidal
subcategory of the tensor category of `A`-`A`-bimodules.

## Main results

* `Checks.SymmetricBimodules.ofModule k A`: the functor from modules to bimodules.
* `Checks.SymmetricBimodules.fullyFaithful`, `Checks.SymmetricBimodules.coreMonoidal`: it is fully
  faithful and monoidal.
* `Checks.SymmetricBimodules.essImage_iff`: its image consists of the bimodules on which the two
  actions agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory MulOpposite ModuleCat.Algebra Subfactor
open scoped TensorProduct

universe w u

namespace Checks.SymmetricBimodules

variable (k : Type w) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The multiplication of a commutative algebra, as a map from its enveloping algebra. -/
def mulHom : A ⊗[k] Aᵐᵒᵖ →ₐ[k] A :=
  Algebra.TensorProduct.lift (AlgHom.id k A) (AlgEquiv.toOpposite k A).symm.toAlgHom
    fun _ _ => Commute.all _ _

/-- The multiplication map on a pure tensor. -/
theorem mulHom_tmul (a : A) (b : Aᵐᵒᵖ) : mulHom k A (a ⊗ₜ[k] b) = a * unop b := by
  simp [mulHom]

/-- A module over a commutative algebra as a bimodule with equal actions. -/
def ofModule : ModuleCat.{u} A ⥤ BimodCatB k A :=
  ModuleCat.restrictScalars (mulHom k A).toRingHom

variable {k A}

/-- The identification of a module with the underlying group of its bimodule. -/
def equiv (M : ModuleCat.{u} A) : M ≃+ ((ofModule k A).obj M).toModuleCat :=
  AddEquiv.refl M

/-- Both actions on the bimodule of a module are the action on the module. -/
theorem tmul_smul_equiv (M : ModuleCat.{u} A) (a : A) (b : Aᵐᵒᵖ) (x : M) :
    (a ⊗ₜ[k] b) • equiv (k := k) M x = equiv M ((a * unop b) • x) := by
  rw [← mulHom_tmul k A a b]
  rfl

/-- The scalars of the ground ring act through the algebra. -/
theorem smul_equiv (M : ModuleCat.{u} A) (c : k) (x : M) :
    c • equiv (k := k) M x = equiv M (algebraMap k A c • x) := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, tmul_smul_equiv,
    unop_one, mul_one]

/-- A morphism between the bimodules of two modules is a morphism of modules. -/
def fullyFaithful : (ofModule k A).FullyFaithful where
  preimage {M N} f :=
    let g : ((ofModule k A).obj M).toModuleCat ⟶ ((ofModule k A).obj N).toModuleCat := f
    ModuleCat.ofHom
      { toFun := fun x => (equiv N).symm (g.hom (equiv M x))
        map_add' := fun x y => by rw [map_add, map_add, map_add]
        map_smul' := fun a x => by
          have h := g.hom.map_smul (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) (equiv M x)
          obtain ⟨y, hy⟩ := (equiv N).surjective (g.hom (equiv M x))
          rw [tmul_smul_equiv, unop_one, mul_one, ← hy, tmul_smul_equiv, unop_one, mul_one] at h
          rw [h, ← hy, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, RingHom.id_apply] }

/-- The bilinear map `(x, y) ↦ x ⊗ y` into the bimodule of a tensor product of modules. -/
def mk (M N : ModuleCat.{u} A) : ((ofModule k A).obj M).toModuleCat →ₗ[k]
    ((ofModule k A).obj N).toModuleCat →ₗ[k] ((ofModule k A).obj (M ⊗ N)).toModuleCat :=
  LinearMap.mk₂ k (fun x y => equiv (M ⊗ N) ((equiv M).symm x ⊗ₜ[A] (equiv N).symm y))
    (fun x x' y => by rw [map_add, TensorProduct.add_tmul, map_add])
    (fun c x y => by
      obtain ⟨x, rfl⟩ := (equiv M).surjective x
      rw [smul_equiv, smul_equiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      rfl)
    (fun x y y' => by rw [map_add, TensorProduct.tmul_add, map_add])
    (fun c x y => by
      obtain ⟨y, rfl⟩ := (equiv N).surjective y
      rw [smul_equiv, smul_equiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
        TensorProduct.tmul_smul])

/-- The value of the bilinear map. -/
theorem mk_equiv (M N : ModuleCat.{u} A) (x : M) (y : N) :
    mk (k := k) M N (equiv M x) (equiv N y) = equiv (M ⊗ N) (x ⊗ₜ[A] y) := rfl

/-- The tensor product over `A` of two bimodules with equal actions is the tensor product of the
modules: `[x ⊗ y] ↦ x ⊗ y`. -/
def tensorHom (M N : ModuleCat.{u} A) :
    (ofModule k A).obj M ⊗ (ofModule k A).obj N ⟶ (ofModule k A).obj (M ⊗ N) :=
  bimodTensor.homMk (X := ((ofModule k A).obj M).toModuleCat)
    (Y := ((ofModule k A).obj N).toModuleCat) (Z := ((ofModule k A).obj (M ⊗ N)).toModuleCat)
    (bimodTensor.liftK (mk M N) fun x a y => by
      obtain ⟨x, rfl⟩ := (equiv M).surjective x
      obtain ⟨y, rfl⟩ := (equiv N).surjective y
      rw [tmul_smul_equiv, tmul_smul_equiv, mk_equiv, mk_equiv, one_mul, unop_op, unop_one,
        mul_one, TensorProduct.smul_tmul])
    fun a c x y => by
      obtain ⟨x, rfl⟩ := (equiv M).surjective x
      obtain ⟨y, rfl⟩ := (equiv N).surjective y
      rw [tmul_smul_equiv, tmul_smul_equiv, bimodTensor.liftK_tmul, bimodTensor.liftK_tmul,
        mk_equiv, mk_equiv, tmul_smul_equiv, unop_one, mul_one, one_mul,
        TensorProduct.smul_tmul_smul]

/-- The value of the isomorphism of tensor products on a pure tensor. -/
theorem tensorHom_tmul (M N : ModuleCat.{u} A) (x : M) (y : N) :
    (tensorHom (k := k) M N).hom (bimodTensor.tmul (equiv M x) (equiv N y)) =
      equiv (M ⊗ N) (x ⊗ₜ[A] y) := rfl

/-- The biadditive map `(x, y) ↦ [x ⊗ y]` on two modules. -/
def tensorInvAux (M N : ModuleCat.{u} A) :
    M →+ N →+ bimodTensor ((ofModule k A).obj M).toModuleCat ((ofModule k A).obj N).toModuleCat :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => bimodTensor.tmul (equiv M x) (equiv N y))
      fun y y' => by rw [map_add, bimodTensor.tmul_add])
    fun x x' => by
      ext y
      change bimodTensor.tmul (equiv M (x + x')) (equiv N y) = _
      rw [map_add, bimodTensor.add_tmul]
      rfl

/-- The two classes `[a x ⊗ y]` and `[x ⊗ a y]` agree. -/
theorem tmul_smul_eq (M N : ModuleCat.{u} A) (a : A) (x : M) (y : N) :
    bimodTensor.tmul (equiv (k := k) M (a • x)) (equiv N y) =
      bimodTensor.tmul (equiv M x) (equiv N (a • y)) := by
  have h := bimodTensor.tmul_balanced (equiv (k := k) M x) a (equiv N y)
  rwa [tmul_smul_equiv, tmul_smul_equiv, one_mul, unop_op, unop_one, mul_one] at h

/-- The additive map `x ⊗ y ↦ [x ⊗ y]`. -/
def tensorInvAdd (M N : ModuleCat.{u} A) : M ⊗[A] N →+
    bimodTensor ((ofModule k A).obj M).toModuleCat ((ofModule k A).obj N).toModuleCat :=
  TensorProduct.liftAddHom (tensorInvAux M N) fun a x y => tmul_smul_eq M N a x y

/-- The additive map on a pure tensor. -/
theorem tensorInvAdd_tmul (M N : ModuleCat.{u} A) (x : M) (y : N) :
    tensorInvAdd (k := k) M N (x ⊗ₜ[A] y) = bimodTensor.tmul (equiv M x) (equiv N y) := rfl

/-- The additive map respects the two actions. -/
theorem tensorInvAdd_smul (M N : ModuleCat.{u} A) (a : A) (b : Aᵐᵒᵖ) (t : M ⊗[A] N) :
    tensorInvAdd (k := k) M N ((a * unop b) • t) = (a ⊗ₜ[k] b) • tensorInvAdd M N t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul x y =>
    rw [TensorProduct.smul_tmul', tensorInvAdd_tmul, tensorInvAdd_tmul, bimodTensor.smul_tmul,
      tmul_smul_equiv, tmul_smul_equiv, unop_one, mul_one, one_mul, ← tmul_smul_eq, smul_smul,
      mul_comm]
  | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The inverse map `x ⊗ y ↦ [x ⊗ y]`. -/
def tensorInv (M N : ModuleCat.{u} A) :
    (ofModule k A).obj (M ⊗ N) ⟶ (ofModule k A).obj M ⊗ (ofModule k A).obj N :=
  bimodTensor.homOfPure (X := ((ofModule k A).obj (M ⊗ N)).toModuleCat)
    (Z := bimodTensor ((ofModule k A).obj M).toModuleCat ((ofModule k A).obj N).toModuleCat)
    ((tensorInvAdd M N).comp (equiv (M ⊗ N)).symm.toAddMonoidHom) fun a b t => by
      obtain ⟨t, rfl⟩ := (equiv (M ⊗ N)).surjective t
      rw [tmul_smul_equiv]
      exact tensorInvAdd_smul M N a b t

/-- Two morphisms on the bimodule of a tensor product of modules are equal when they agree on pure
tensors. -/
theorem hom_ext {M N : ModuleCat.{u} A} {Z : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    {f g : ((ofModule k A).obj (M ⊗ N)).toModuleCat ⟶ Z}
    (h : ∀ (x : M) (y : N), f.hom (equiv (M ⊗ N) (x ⊗ₜ[A] y)) =
      g.hom (equiv (M ⊗ N) (x ⊗ₜ[A] y))) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  obtain ⟨t, rfl⟩ := (equiv (M ⊗ N)).surjective t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => exact h x y
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The tensor product over `A` of two bimodules with equal actions is the tensor product of the
modules: `[x ⊗ y] ↦ x ⊗ y`. -/
def tensorIso (M N : ModuleCat.{u} A) :
    (ofModule k A).obj M ⊗ (ofModule k A).obj N ≅ (ofModule k A).obj (M ⊗ N) where
  hom := tensorHom M N
  inv := tensorInv M N
  hom_inv_id := bimodTensor.hom_ext fun x y => by
    obtain ⟨x, rfl⟩ := (equiv M).surjective x
    obtain ⟨y, rfl⟩ := (equiv N).surjective y
    rfl
  inv_hom_id := hom_ext fun x y => rfl

/-- The unit object is the algebra, as a module over itself. -/
def unitIso : 𝟙_ (BimodCatB k A) ≅ (ofModule k A).obj (𝟙_ (ModuleCat.{u} A)) where
  hom := bimodTensor.homOfPure (X := regularBimod k A)
    (Z := ((ofModule k A).obj (𝟙_ (ModuleCat.{u} A))).toModuleCat)
    ((equiv (𝟙_ (ModuleCat.{u} A))).toAddMonoidHom.comp
      (regularBimod.equiv k A).symm.toAddMonoidHom) fun a b x => by
      obtain ⟨x, rfl⟩ := (regularBimod.equiv k A).surjective x
      rw [regularBimod.smul_equiv]
      refine Eq.trans ?_ (tmul_smul_equiv (𝟙_ (ModuleCat.{u} A)) a b x).symm
      exact congrArg (equiv (𝟙_ (ModuleCat.{u} A))) (mul_right_comm a x (unop b))
  inv := bimodTensor.homOfPure (Z := regularBimod k A)
    (X := ((ofModule k A).obj (𝟙_ (ModuleCat.{u} A))).toModuleCat)
    ((regularBimod.equiv k A).toAddMonoidHom.comp
      (equiv (𝟙_ (ModuleCat.{u} A))).symm.toAddMonoidHom) fun a b x => by
      obtain ⟨x, rfl⟩ := (equiv (𝟙_ (ModuleCat.{u} A))).surjective x
      rw [tmul_smul_equiv]
      refine Eq.trans ?_ (regularBimod.smul_equiv a b x).symm
      exact congrArg (regularBimod.equiv k A) (mul_right_comm a (unop b) x)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The functor from modules to bimodules is monoidal. -/
def coreMonoidal : (ofModule k A).CoreMonoidal where
  εIso := unitIso
  μIso := tensorIso
  μIso_hom_natural_left f N := bimodTensor.hom_ext fun x y => rfl
  μIso_hom_natural_right N f := bimodTensor.hom_ext fun x y => rfl
  associativity L M N := bimodTensor.hom_ext₃ _ _ _ fun x y z => rfl
  left_unitality M := bimodTensor.hom_ext fun a x => by
    obtain ⟨x, rfl⟩ := (equiv M).surjective x
    obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective a
    refine (bimodTensor.leftUnitorHom_tmul _ _ _).trans ?_
    rw [AddEquiv.symm_apply_apply, tmul_smul_equiv, unop_one, mul_one]
    rfl
  right_unitality M := bimodTensor.hom_ext fun x a => by
    obtain ⟨x, rfl⟩ := (equiv M).surjective x
    obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective a
    refine (bimodTensor.rightUnitorHom_tmul _ _ _).trans ?_
    rw [AddEquiv.symm_apply_apply, tmul_smul_equiv, one_mul, unop_op]
    rfl

/-- The bimodules that come from a module are those on which the left and the right action
agree. -/
theorem essImage_iff (X : BimodCatB k A) :
    (ofModule k A).essImage X ↔
      ∀ (a : A) (x : X), (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = ((1 : A) ⊗ₜ[k] op a) • x := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩ a x
    let f : ((ofModule k A).obj M).toModuleCat ≅ X.toModuleCat := e
    obtain ⟨x, rfl⟩ := f.toLinearEquiv.surjective x
    obtain ⟨x, rfl⟩ := (equiv M).surjective x
    rw [← map_smul f.toLinearEquiv, ← map_smul f.toLinearEquiv, tmul_smul_equiv, tmul_smul_equiv,
      unop_one, mul_one, one_mul, unop_op]
  · intro h
    let _ : Module A X := Module.compHom X
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] Aᵐᵒᵖ).toRingHom
    have hsmul : ∀ (a : A) (x : X), a • x = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x := fun _ _ => rfl
    have hact : ∀ (a : A) (b : Aᵐᵒᵖ) (x : X), (a * unop b) • x = (a ⊗ₜ[k] b) • x := by
      intro a b x
      rw [mul_smul, hsmul (unop b), h, op_unop, hsmul, smul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    refine ⟨ModuleCat.of A X, ⟨?_⟩⟩
    exact {
      hom := bimodTensor.homOfPure (X := ((ofModule k A).obj (ModuleCat.of A X)).toModuleCat)
        (Z := X.toModuleCat) (equiv (ModuleCat.of A X)).symm.toAddMonoidHom fun a b x => by
          obtain ⟨x, rfl⟩ := (equiv (ModuleCat.of A X)).surjective x
          rw [tmul_smul_equiv]
          exact hact a b x
      inv := bimodTensor.homOfPure (X := X.toModuleCat)
        (Z := ((ofModule k A).obj (ModuleCat.of A X)).toModuleCat)
        (equiv (ModuleCat.of A X)).toAddMonoidHom fun a b x =>
          (congrArg (equiv (ModuleCat.of A X)) (hact a b x)).symm.trans
            (tmul_smul_equiv (ModuleCat.of A X) a b x).symm
      hom_inv_id := rfl
      inv_hom_id := rfl }

end Checks.SymmetricBimodules

end
