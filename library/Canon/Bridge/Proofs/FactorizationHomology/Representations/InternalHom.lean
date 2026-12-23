/-
The internal Hom between the two factors of a product of group functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Factors
import Mathlib.LinearAlgebra.Contraction

/-!
# The right adjoint of tensoring with a representation of the second factor

For a representation `X` of a product of two group functors and a finite-dimensional
representation `b` of the second factor, the maps `b ⟶ X` of representations of the second factor
form a representation of the first, and maps `a ⊗ b ⟶ X` are maps from `a` into it.
-/

universe u

open CategoryTheory TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {α : G ⟶ G₁} {β : G ⟶ G₂} (h : IsPointsProduct α β)
  {U₁ : CommAlgCat.{u} k} (w₁ : G₁.obj U₁) (X : AlgebraicRep G)

section Slices

/-- A slice of the coaction of the first factor, as a linear map. -/
def sliceMap (φ : Module.Dual k U₁) : X.module →ₗ[k] X.module :=
  AlgebraicRep.slice φ ∘ₗ AlgebraicRep.coaction (h.left.app U₁ w₁) X

/-- A slice of the coaction of the first factor commutes with the second factor on vectors. -/
theorem sliceMap_action_one_tmul (φ : Module.Dual k U₁) (R : CommAlgCat.{u} k) (g : G₂.obj R)
    (x : X.module) :
    (sliceMap h w₁ X φ).lTensor R (X.action R (h.right.app R g) (1 ⊗ₜ x)) =
      X.action R (h.right.app R g) (1 ⊗ₜ sliceMap h w₁ X φ x) := by
  let S : CommAlgCat.{u} k := CommAlgCat.of k (R ⊗[k] U₁)
  let l : R ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let r : U₁ ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let lT := l.hom.toLinearMap.rTensor X.module
  let rT := r.hom.toLinearMap.rTensor X.module
  let ct : S ⊗[k] X.module →ₗ[k] R ⊗[k] X.module :=
    ((TensorProduct.rid k R).toLinearMap ∘ₗ φ.lTensor R).rTensor X.module
  let gl := G.map l (h.right.app R g)
  let gr := G.map r (h.left.app U₁ w₁)
  have hcomm : gr * gl = gl * gr := by
    have hl : gl = h.right.app S (G₂.map l g) :=
      (ConcreteCategory.congr_hom (h.right.naturality l) g).symm
    have hr : gr = h.left.app S (G₁.map r w₁) :=
      (ConcreteCategory.congr_hom (h.left.naturality r) w₁).symm
    rw [hl, hr]
    exact h.left_right_comm S _ _
  have hact : ∀ z, X.action S gr (X.action S gl z) = X.action S gl (X.action S gr z) := fun z ↦ by
    rw [← LinearEquiv.mul_apply, ← map_mul, hcomm, map_mul, LinearEquiv.mul_apply]
  have hl : ∀ y : R ⊗[k] X.module, X.action S gl (lT y) = lT (X.action R (h.right.app R g) y) :=
    fun y ↦ (X.natural l (h.right.app R g) y).symm
  have hr : ∀ y : U₁ ⊗[k] X.module,
      X.action S gr (rT y) = rT (X.action U₁ (h.left.app U₁ w₁) y) :=
    fun y ↦ (X.natural r (h.left.app U₁ w₁) y).symm
  have hl1 : ∀ v : X.module, lT ((1 : R) ⊗ₜ v) = (1 : S) ⊗ₜ v := fun v ↦ by
    show l.hom (1 : R) ⊗ₜ[k] v = _
    rw [map_one]
  have hr1 : ∀ v : X.module, rT ((1 : U₁) ⊗ₜ v) = (1 : S) ⊗ₜ v := fun v ↦ by
    show r.hom (1 : U₁) ⊗ₜ[k] v = _
    rw [map_one]
  have ctl : ∀ (u : U₁) (y : R ⊗[k] X.module), ct (r.hom u • lT y) = φ u • y := by
    intro u y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
    | tmul a v =>
      show ct ((((1 : R) ⊗ₜ[k] u) * (a ⊗ₜ[k] (1 : U₁))) ⊗ₜ[k] v) = _
      simp [ct, smul_tmul']
  have ctr : ∀ (a : R) (z : U₁ ⊗[k] X.module),
      ct (l.hom a • rT z) = a ⊗ₜ AlgebraicRep.slice φ z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, smul_add, tmul_add, hz, hz']
    | tmul u v =>
      show ct (((a ⊗ₜ[k] (1 : U₁)) * ((1 : R) ⊗ₜ[k] u)) ⊗ₜ[k] v) = _
      simp [ct, smul_tmul']
  have e := congrArg ct (hact ((1 : S) ⊗ₜ[k] x))
  have eA : ∀ z : U₁ ⊗[k] X.module, ct (X.action S gl (rT z)) =
      X.action R (h.right.app R g) (1 ⊗ₜ AlgebraicRep.slice φ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, tmul_add, hz, hz']
    | tmul u v =>
      have : rT (u ⊗ₜ v) = r.hom u • ((1 : S) ⊗ₜ[k] v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [this, map_smul, ← hl1, hl, ctl, AlgebraicRep.slice_tmul, tmul_smul]
      exact ((X.action R (h.right.app R g)).toLinearMap.map_smul_of_tower (φ u) _).symm
  have eB : ∀ y : R ⊗[k] X.module, ct (X.action S gr (lT y)) =
      (sliceMap h w₁ X φ).lTensor R y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a v =>
      have : lT (a ⊗ₜ v) = l.hom a • ((1 : S) ⊗ₜ[k] v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [this, map_smul, ← hr1, hr, ctr]
      rfl
  refine ((eB _).symm.trans ?_).trans (eA (AlgebraicRep.coaction (h.left.app U₁ w₁) X x))
  rw [← hl, hl1]
  refine e.trans ?_
  rw [← hr1, hr]
  rfl

/-- A slice of the coaction of the first factor is a map of representations of the second. -/
def sliceHom (φ : Module.Dual k U₁) :
    (AlgebraicRep.restrict h.right).obj X ⟶ (AlgebraicRep.restrict h.right).obj X :=
  ⟨sliceMap h w₁ X φ, fun R g y ↦ by
    show (sliceMap h w₁ X φ).lTensor R (X.action R (h.right.app R g) y) =
      X.action R (h.right.app R g) ((sliceMap h w₁ X φ).lTensor R y)
    change R ⊗[k] X.module at y
    have hs : ∀ (r : R) (z : R ⊗[k] X.module),
        (sliceMap h w₁ X φ).lTensor R (r • z) = r • (sliceMap h w₁ X φ).lTensor R z :=
      fun r z ↦ ((sliceMap h w₁ X φ).baseChange R).map_smul r z
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul r x =>
      rw [show r ⊗ₜ[k] x = r • ((1 : R) ⊗ₜ[k] x) by rw [smul_tmul', smul_eq_mul, mul_one],
        map_smul, hs, hs, map_smul, LinearMap.lTensor_tmul]
      exact congrArg (r • ·) (sliceMap_action_one_tmul h w₁ X φ R g x)⟩

end Slices

variable (b : AlgebraicRep G₂)

/-- The functionals on `b` tensored with `X`, as a representation of the first factor. -/
abbrev linearHomRep : AlgebraicRep G₁ :=
  AlgebraicRep.tensor (AlgebraicRep.trivial G₁ (ModuleCat.of k (Module.Dual k b.module)))
    ((AlgebraicRep.restrict h.left).obj X)

/-- The linear map underlying a map of representations, as a linear map. -/
def homLinearMap {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V W : AlgebraicRep H) :
    (V ⟶ W) →ₗ[k] V.module →ₗ[k] W.module where
  toFun f := f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem homLinearMap_injective {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V W : AlgebraicRep H) :
    Function.Injective (homLinearMap V W) :=
  fun _ _ e ↦ AlgebraicRep.hom_ext e

/-- A tensor of a functional and a vector as a linear map. -/
def linearHomMap : (linearHomRep h X b).module →ₗ[k] b.module →ₗ[k] X.module :=
  dualTensorHom k b.module X.module

theorem linearHomMap_tmul (f : Module.Dual k b.module) (x : X.module) (y : b.module) :
    linearHomMap h X b (f ⊗ₜ[k] x) y = f y • x :=
  rfl

/-- The tensors which are maps of representations of the second factor. -/
def homSubmodule : Submodule k (linearHomRep h X b).module :=
  (LinearMap.range (homLinearMap b ((AlgebraicRep.restrict h.right).obj X))).comap
    (linearHomMap h X b)

/-- A map `b ⟶ X` of vector spaces at a vector, as a map of representations of the first
factor. -/
def linearHomEval (y : b.module) : linearHomRep h X b ⟶ (AlgebraicRep.restrict h.left).obj X :=
  AlgebraicRep.tensorMap
      (⟨Module.Dual.eval k b.module y, fun _ _ _ ↦ rfl⟩ :
        AlgebraicRep.trivial G₁ (ModuleCat.of k (Module.Dual k b.module)) ⟶
          AlgebraicRep.trivial G₁ (ModuleCat.of k k))
      (𝟙 _) ≫ (AlgebraicRep.tensorLeftUnit _).hom

theorem linearHomEval_hom (y : b.module) (z : (linearHomRep h X b).module) :
    (linearHomEval h X b y).hom z = linearHomMap h X b z y := by
  refine LinearMap.congr_fun (f := (linearHomEval h X b y).hom)
    (g := (linearHomMap h X b).flip y) (TensorProduct.ext' ?_) z
  intro (f : Module.Dual k b.module) (x : X.module)
  exact (TensorProduct.lid_tmul x (f y)).trans (linearHomMap_tmul h X b f x y).symm

section Stable

variable {w₁} (hw₁ : AlgebraicRep.IsUniversalPoint U₁ w₁)

theorem linearHomMap_slice_coaction (φ : Module.Dual k U₁) (z : (linearHomRep h X b).module) :
    linearHomMap h X b (AlgebraicRep.slice φ (AlgebraicRep.coaction w₁ (linearHomRep h X b) z)) =
      sliceMap h w₁ X φ ∘ₗ linearHomMap h X b z := by
  refine LinearMap.congr_fun
    (f := linearHomMap h X b ∘ₗ (AlgebraicRep.slice φ :
        U₁ ⊗[k] (linearHomRep h X b).module →ₗ[k] (linearHomRep h X b).module) ∘ₗ
      AlgebraicRep.coaction w₁ (linearHomRep h X b))
    (g := LinearMap.llcomp k b.module X.module X.module (sliceMap h w₁ X φ) ∘ₗ linearHomMap h X b)
    (TensorProduct.ext' ?_) z
  intro (f : Module.Dual k b.module) (x : X.module)
  have hc : AlgebraicRep.coaction w₁ (linearHomRep h X b) (f ⊗ₜ[k] x) =
      (distribBaseChange k U₁ (Module.Dual k b.module) X.module).symm
        (((1 : U₁) ⊗ₜ[k] f) ⊗ₜ AlgebraicRep.coaction (h.left.app U₁ w₁) X x) := by
    have h1 : (1 : U₁) ⊗ₜ[k] (f ⊗ₜ[k] x) =
        (distribBaseChange k U₁ (Module.Dual k b.module) X.module).symm
          (((1 : U₁) ⊗ₜ[k] f) ⊗ₜ ((1 : U₁) ⊗ₜ[k] x)) := by simp
    refine (congrArg (fun t ↦ AlgebraicRep.tensorAction
      (AlgebraicRep.trivial G₁ (ModuleCat.of k (Module.Dual k b.module)))
      ((AlgebraicRep.restrict h.left).obj X) U₁ w₁ t) h1).trans ?_
    exact AlgebraicRep.tensorAction_symm_tmul
      (AlgebraicRep.trivial G₁ (ModuleCat.of k (Module.Dual k b.module)))
      ((AlgebraicRep.restrict h.left).obj X) U₁ w₁ _ _
  refine LinearMap.ext fun y ↦ ?_
  have key : ∀ t : U₁ ⊗[k] X.module,
      dualTensorHom k b.module X.module (AlgebraicRep.slice φ
        ((distribBaseChange k U₁ (Module.Dual k b.module) X.module).symm
          (((1 : U₁) ⊗ₜ[k] f) ⊗ₜ t))) y = f y • AlgebraicRep.slice φ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, tmul_add, LinearMap.add_apply, smul_add, hp, hq]
    | tmul a v => simp [smul_smul, mul_comm]
  show linearHomMap h X b (AlgebraicRep.slice φ
    (AlgebraicRep.coaction w₁ (linearHomRep h X b) (f ⊗ₜ[k] x))) y =
      sliceMap h w₁ X φ (f y • x)
  refine ((congrArg (fun t ↦ linearHomMap h X b (AlgebraicRep.slice φ t) y) hc).trans
    (key _)).trans ?_
  exact ((sliceMap h w₁ X φ).map_smul (f y) x).symm

include hw₁ in
theorem isStable_homSubmodule :
    AlgebraicRep.IsStable (linearHomRep h X b) (homSubmodule h X b) :=
  AlgebraicRep.isStable_of_slice hw₁ _ fun z ⟨χ, hχ⟩ φ ↦
    ⟨χ ≫ sliceHom h w₁ X φ, (congrArg (sliceMap h w₁ X φ ∘ₗ ·) hχ).trans
      (linearHomMap_slice_coaction h X b φ z).symm⟩

/-- The maps `b ⟶ X` of representations of the second factor, as a representation of the
first. -/
def internalHom : AlgebraicRep G₁ :=
  AlgebraicRep.subRep (isStable_homSubmodule h X b hw₁)

variable [Module.Finite k b.module]

/-- The vectors of the internal Hom are the maps of representations of the second factor. -/
def internalHomEquiv :
    (internalHom h X b hw₁).module ≃ₗ[k] (b ⟶ (AlgebraicRep.restrict h.right).obj X) :=
  let e := LinearEquiv.ofInjective _
    (homLinearMap_injective b ((AlgebraicRep.restrict h.right).obj X))
  let d : (linearHomRep h X b).module ≃ₗ[k]
      b.module →ₗ[k] ((AlgebraicRep.restrict h.right).obj X).module :=
    dualTensorHomEquiv k b.module X.module
  (d.ofSubmodules (homSubmodule h X b)
    (LinearMap.range (homLinearMap b ((AlgebraicRep.restrict h.right).obj X)))
    (Submodule.map_comap_eq_of_surjective (f := d.toLinearMap) d.surjective _)).trans e.symm

theorem internalHomEquiv_hom (z : (internalHom h X b hw₁).module) :
    (internalHomEquiv h X b hw₁ z).hom =
      linearHomMap h X b (z : homSubmodule h X b).val :=
  (congrArg Subtype.val ((LinearEquiv.ofInjective _
    (homLinearMap_injective b ((AlgebraicRep.restrict h.right).obj X))).apply_symm_apply
      ⟨linearHomMap h X b (z : homSubmodule h X b).val, (z : homSubmodule h X b).2⟩) :)

/-- Evaluation at a vector, a map of representations of the first factor. -/
def internalEval (y : b.module) :
    internalHom h X b hw₁ ⟶ (AlgebraicRep.restrict h.left).obj X :=
  AlgebraicRep.subRepι (isStable_homSubmodule h X b hw₁) ≫ linearHomEval h X b y

theorem internalEval_hom (y : b.module) (z : (internalHom h X b hw₁).module) :
    (internalEval h X b hw₁ y).hom z = (internalHomEquiv h X b hw₁ z).hom y :=
  (linearHomEval_hom h X b y _).trans
    (LinearMap.congr_fun (internalHomEquiv_hom h X b hw₁ z) y).symm

/-- An element of the extension of the tensors is zero if all its evaluations are. -/
theorem eq_zero_of_linearHomEval {R : CommAlgCat.{u} k}
    {z : R ⊗[k] (linearHomRep h X b).module}
    (hz : ∀ y, (linearHomEval h X b y).hom.lTensor R z = 0) : z = 0 := by
  classical
  let c := Module.Free.chooseBasis k b.module
  let ins (i : Module.Free.ChooseBasisIndex k b.module) :
      X.module →ₗ[k] Module.Dual k b.module ⊗[k] X.module :=
    TensorProduct.mk k (Module.Dual k b.module) X.module (c.coord i)
  let ev (i : Module.Free.ChooseBasisIndex k b.module) :
      Module.Dual k b.module ⊗[k] X.module →ₗ[k] X.module :=
    (linearHomEval h X b (c i)).hom
  have hid : (∑ i, ins i ∘ₗ ev i) = LinearMap.id := by
    refine TensorProduct.ext' fun f x ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    conv_rhs => rw [← c.sum_dual_apply_smul_coord f, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : ev i (f ⊗ₜ[k] x) = f (c i) • x :=
      (linearHomEval_hom h X b (c i) _).trans (linearHomMap_tmul h X b f x (c i))
    rw [LinearMap.comp_apply, hev, TensorProduct.smul_tmul]
    rfl
  change R ⊗[k] (Module.Dual k b.module ⊗[k] X.module) at z
  have := LinearMap.congr_fun (congrArg (LinearMap.lTensorHom (R := k) R) hid) z
  rw [map_sum, LinearMap.sum_apply] at this
  refine (Eq.trans ?_ ((this.trans
    (LinearMap.congr_fun (LinearMap.lTensor_id R _) z)))).symm
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
  refine (LinearMap.lTensor_comp_apply R (ins i) (ev i) z).trans ?_
  exact (congrArg ((ins i).lTensor R) (hz (c i))).trans (map_zero _)

variable {X b}

/-- A linear map into the internal Hom is one of representations if its evaluations are. -/
def homToInternal {a : AlgebraicRep G₁}
    (φ : a.module →ₗ[k] (b ⟶ (AlgebraicRep.restrict h.right).obj X))
    (p : b.module → (a ⟶ (AlgebraicRep.restrict h.left).obj X))
    (hp : ∀ y v, (p y).hom v = (φ v).hom y) : a ⟶ internalHom h X b hw₁ :=
  ⟨(internalHomEquiv h X b hw₁).symm.toLinearMap ∘ₗ φ, fun R g x ↦ by
    let f : a.module →ₗ[k] (homSubmodule h X b) :=
      (internalHomEquiv h X b hw₁).symm.toLinearMap ∘ₗ φ
    have hf : ∀ y, (linearHomEval h X b y).hom ∘ₗ (homSubmodule h X b).subtype ∘ₗ f =
        (p y).hom := fun y ↦ LinearMap.ext fun v ↦ by
      refine (internalEval_hom h X b hw₁ y ((internalHomEquiv h X b hw₁).symm (φ v))).trans ?_
      rw [LinearEquiv.apply_symm_apply, hp]
    refine AlgebraicRep.subtype_baseChange_injective (W := homSubmodule h X b) R ?_
    refine Eq.trans ?_ (AlgebraicRep.baseChange_subAct (isStable_homSubmodule h X b hw₁) R g _).symm
    show (homSubmodule h X b).subtype.lTensor R (f.lTensor R (a.action R g x)) =
      (linearHomRep h X b).action R g ((homSubmodule h X b).subtype.lTensor R (f.lTensor R x))
    rw [← sub_eq_zero]
    refine eq_zero_of_linearHomEval h X b fun y ↦ ?_
    rw [map_sub, sub_eq_zero, (linearHomEval h X b y).comm, ← LinearMap.comp_apply
      (f := (linearHomEval h X b y).hom.lTensor R), ← LinearMap.lTensor_comp,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_assoc, hf]
    refine ((p y).comm R g x).trans ?_
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, hf]⟩

theorem homToInternal_apply {a : AlgebraicRep G₁}
    (φ : a.module →ₗ[k] (b ⟶ (AlgebraicRep.restrict h.right).obj X)) (p) (hp) (v : a.module) :
    internalHomEquiv h X b hw₁ ((homToInternal h hw₁ φ p hp).hom v) = φ v :=
  (internalHomEquiv h X b hw₁).apply_symm_apply (φ v)

/-- The maps of partial evaluation of a map out of an external product. -/
def partialLeft {a : AlgebraicRep G₁} (ψ : ((externalProduct α β).obj a).obj b ⟶ X) :
    a.module →ₗ[k] (b ⟶ (AlgebraicRep.restrict h.right).obj X) where
  toFun v := insertLeft h v ≫ (AlgebraicRep.restrict h.right).map ψ
  map_add' v v' := AlgebraicRep.hom_ext
    ((congrArg (ψ.hom ∘ₗ ·) (map_add (TensorProduct.mk k a.module b.module) v v')).trans
      (LinearMap.comp_add _ _ ψ.hom))
  map_smul' c v := by
    refine AlgebraicRep.hom_ext (LinearMap.ext fun y ↦ ?_)
    show ψ.hom (TensorProduct.mk k a.module b.module (c • v) y) =
      c • ψ.hom (TensorProduct.mk k a.module b.module v y)
    rw [map_smul]
    exact ψ.hom.map_smul c (v ⊗ₜ[k] y)

/-- Maps out of an external product are maps into the internal Hom. -/
def internalHomAdjEquiv (a : AlgebraicRep G₁) :
    (((externalProduct α β).obj a).obj b ⟶ X) ≃ₗ[k] (a ⟶ internalHom h X b hw₁) where
  toFun ψ := homToInternal h hw₁ (partialLeft h ψ)
    (fun y ↦ insertRight h y ≫ (AlgebraicRep.restrict h.left).map ψ) fun _ _ ↦ rfl
  map_add' ψ ψ' := AlgebraicRep.hom_ext (LinearMap.ext fun v ↦
    (internalHomEquiv h X b hw₁).injective <|
      (homToInternal_apply h hw₁ (partialLeft h (ψ + ψ')) _ (fun _ _ ↦ rfl) v).trans <|
        Eq.trans (AlgebraicRep.hom_ext (LinearMap.ext fun _ ↦ rfl)) <|
          ((congrArg₂ (· + ·) (homToInternal_apply h hw₁ (partialLeft h ψ) _ (fun _ _ ↦ rfl) v)
            (homToInternal_apply h hw₁ (partialLeft h ψ') _ (fun _ _ ↦ rfl) v)).symm.trans
              (map_add (internalHomEquiv h X b hw₁) _ _).symm))
  map_smul' c ψ := AlgebraicRep.hom_ext (LinearMap.ext fun v ↦
    (internalHomEquiv h X b hw₁).injective <|
      (homToInternal_apply h hw₁ (partialLeft h (c • ψ)) _ (fun _ _ ↦ rfl) v).trans <|
        Eq.trans (AlgebraicRep.hom_ext (LinearMap.ext fun _ ↦ rfl)) <|
          ((congrArg (c • ·)
            (homToInternal_apply h hw₁ (partialLeft h ψ) _ (fun _ _ ↦ rfl) v)).symm.trans
              (map_smul (internalHomEquiv h X b hw₁) c _).symm))
  invFun g := homOfPartials h
    (TensorProduct.lift (homLinearMap b ((AlgebraicRep.restrict h.right).obj X) ∘ₗ
      (internalHomEquiv h X b hw₁).toLinearMap ∘ₗ g.hom))
    (fun y ↦ g ≫ internalEval h X b hw₁ y)
    (fun y ↦ LinearMap.ext fun v ↦ internalEval_hom h X b hw₁ y (g.hom v))
    (fun v ↦ internalHomEquiv h X b hw₁ (g.hom v))
    fun _ ↦ rfl
  left_inv ψ := AlgebraicRep.hom_ext (TensorProduct.ext' fun v y ↦ LinearMap.congr_fun
    (congrArg AlgebraicRep.Hom.hom (homToInternal_apply h hw₁ (partialLeft h ψ) _
      (fun _ _ ↦ rfl) v)) y)
  right_inv _ := AlgebraicRep.hom_ext (LinearMap.ext fun v ↦
    (internalHomEquiv h X b hw₁).injective ((homToInternal_apply h hw₁ _ _ (fun _ _ ↦ rfl) v).trans
      (AlgebraicRep.hom_ext (LinearMap.ext fun _ ↦ rfl))))

theorem internalHomEquiv_adjEquiv {a : AlgebraicRep G₁}
    (ψ : ((externalProduct α β).obj a).obj b ⟶ X) (v : a.module) :
    internalHomEquiv h X b hw₁ ((internalHomAdjEquiv h hw₁ a ψ).hom v) = partialLeft h ψ v :=
  homToInternal_apply h hw₁ (partialLeft h ψ)
    (fun y ↦ insertRight h y ≫ (AlgebraicRep.restrict h.left).map ψ) (fun _ _ ↦ rfl) v

theorem internalHomAdjEquiv_natural {a a' : AlgebraicRep G₁} (f : a ⟶ a')
    (ψ : ((externalProduct α β).obj a').obj b ⟶ X) :
    internalHomAdjEquiv h hw₁ a (((externalProduct α β).map f).app b ≫ ψ) =
      f ≫ internalHomAdjEquiv h hw₁ a' ψ :=
  AlgebraicRep.hom_ext (LinearMap.ext fun v ↦ (internalHomEquiv h X b hw₁).injective (by
    refine (internalHomEquiv_adjEquiv h hw₁ _ v).trans ?_
    refine Eq.trans ?_ (internalHomEquiv_adjEquiv h hw₁ ψ (f.hom v)).symm
    exact AlgebraicRep.hom_ext (LinearMap.ext fun y ↦ rfl)))

end Stable

end FactorizationHomology.Bridge

end
