/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.BiOperators
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Induction from `D_X` to `D_X ⊗_k D_X`

Restriction along the first factor has the left adjoint that sends a module `M` to the sheaf of
`U ↦ M(U) ⊗_k D_X(U)`.  Over a field this is exact.

## Main results

* `ClassicalLanglands.biInductionAdjunction`: the adjunction.
* `ClassicalLanglands.preservesFiniteLimits_biInduction`: over a field induction is exact.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct Limits

namespace ClassicalLanglands

section Tensor

variable {k A A' B B' M M' N : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring A']
  [Algebra k A'] [Semiring B] [Algebra k B] [Semiring B'] [Algebra k B'] [AddCommMonoid M]
  [Module k M] [Module A M] [IsScalarTower k A M] [AddCommMonoid M'] [Module k M'] [Module A' M']
  [IsScalarTower k A' M'] [AddCommMonoid N] [Module k N] [Module (A ⊗[k] B) N]

/-- A tensor product of semilinear maps is semilinear for the action factor by factor. -/
private theorem map_tensorAction {f : M →ₗ[k] M'} {ρ : A →ₐ[k] A'} {σ : B →ₐ[k] B'}
    (hf : ∀ a m, f (a • m) = ρ a • f m) (a : A ⊗[k] B) (x : M ⊗[k] B) :
    TensorProduct.map f σ.toLinearMap
        ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M) (N := B)).comp
          (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lmul k B)) a x) =
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M') (N := B')).comp
        (Algebra.TensorProduct.map (Algebra.lsmul k k M') (Algebra.lmul k B'))
          (Algebra.TensorProduct.map ρ σ a) (TensorProduct.map f σ.toLinearMap x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m c => exact congrArg₂ (· ⊗ₜ[k] ·) (hf a m) (map_mul σ b c)

/-- A map out of `M ⊗ B` given by a map of `A`-modules out of `M` is one of modules over
`A ⊗ B`. -/
private theorem desc_tensorAction {f : M → N} {d : M ⊗[k] B →ₗ[k] N}
    (hd : ∀ m b, d (m ⊗ₜ b) = (1 ⊗ₜ b : A ⊗[k] B) • f m)
    (hf : ∀ (a : A) m, f (a • m) = (a ⊗ₜ 1 : A ⊗[k] B) • f m) (a : A ⊗[k] B) (x : M ⊗[k] B) :
    d ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M) (N := B)).comp
        (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lmul k B)) a x) = a • d x := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul m c =>
      refine (hd (a • m) (b * c)).trans ?_
      rw [hf, hd, smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one]

end Tensor

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The sections of a presheaf of `D_X`-modules over an open. -/
abbrev operatorSections (M : PresheafOfModules.{u} (differentialOperatorSheaf X).obj)
    (U : X.left.Opens) : Type u :=
  M.obj (op U)

/-- The action of the operators on an open on the sections. -/
instance operatorSectionsModule (M : PresheafOfModules.{u} (differentialOperatorSheaf X).obj)
    (U : X.left.Opens) : Module (differentialOperatorsOn X U) (operatorSections M U) :=
  inferInstanceAs (Module ((differentialOperatorSheaf X).obj.obj (op U)) (M.obj (op U)))

/-- The sections form a `k`-module through the constants. -/
@[implicit_reducible]
def operatorSectionsScalar (M : PresheafOfModules.{u} (differentialOperatorSheaf X).obj)
    (U : X.left.Opens) : Module k (operatorSections M U) :=
  Module.compHom _ (algebraMap k (differentialOperatorsOn X U))

attribute [local instance] operatorSectionsScalar

instance operatorSectionsTower (M : PresheafOfModules.{u} (differentialOperatorSheaf X).obj)
    (U : X.left.Opens) : IsScalarTower k (differentialOperatorsOn X U) (operatorSections M U) :=
  ⟨fun c P m => (congrArg (· • m) (Algebra.smul_def c P)).trans (mul_smul _ _ _)⟩

variable (M N : PresheafOfModules.{u} (differentialOperatorSheaf X).obj)

/-- Restriction of sections, linear over `k`. -/
def operatorSectionsMap {U U' : X.left.Opens} (i : U' ⟶ U) :
    operatorSections M U →ₗ[k] operatorSections M U' where
  toFun m := M.map i.op m
  map_add' := map_add _
  map_smul' c m := (M.map_smul i.op _ m).trans
    (congrArg (· • (show operatorSections M U' from M.map i.op m))
      ((restrictOperators X i.le).commutes c))

/-- `M(U) ⊗_k D_X(U)`. -/
abbrev BiInducedSections (U : X.left.Opens) : Type u :=
  operatorSections M U ⊗[k] differentialOperatorsOn X U

/-- The action of `D_X(U) ⊗_k D_X(U)` on `M(U) ⊗_k D_X(U)`, factor by factor. -/
def biInducedAction (U : X.left.Opens) :
    BiOperators X U →ₐ[k] Module.End k (BiInducedSections M U) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := operatorSections M U)
      (N := differentialOperatorsOn X U)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k (operatorSections M U))
      (Algebra.lmul k (differentialOperatorsOn X U)))

theorem biInducedAction_tmul (U : X.left.Opens) (P Q : differentialOperatorsOn X U)
    (m : operatorSections M U) (R : differentialOperatorsOn X U) :
    biInducedAction M U (P ⊗ₜ[k] Q) (m ⊗ₜ[k] R) = (P • m) ⊗ₜ[k] (Q * R) :=
  rfl

/-- Restriction on `M(U) ⊗_k D_X(U)`. -/
def biInducedRestrict {U U' : X.left.Opens} (i : U' ⟶ U) :
    BiInducedSections M U →ₗ[k] BiInducedSections M U' :=
  TensorProduct.map (operatorSectionsMap M i) (restrictOperators X i.le).toLinearMap

theorem biInducedRestrict_action {U U' : X.left.Opens} (i : U' ⟶ U) (a : BiOperators X U)
    (x : BiInducedSections M U) :
    biInducedRestrict M i (biInducedAction M U a x) =
      biInducedAction M U' (restrictBiOperators X i.le a) (biInducedRestrict M i x) :=
  map_tensorAction (f := operatorSectionsMap M i) (ρ := restrictOperators X i.le)
    (σ := restrictOperators X i.le) (fun P m => M.map_smul i.op P m) a x

/-- The abelian presheaf `U ↦ M(U) ⊗_k D_X(U)`. -/
def biInducedPresheaf : (Opens X.left)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (BiInducedSections M U.unop)
  map i := AddCommGrpCat.ofHom (biInducedRestrict M i.unop).toAddMonoidHom
  map_id U := by
    have h : biInducedRestrict M (𝟙 U.unop) = LinearMap.id :=
      TensorProduct.ext' fun m R =>
        congrArg₂ (· ⊗ₜ[k] ·) (ConcreteCategory.congr_hom (M.presheaf.map_id U) m) rfl
    exact AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom h)
  map_comp {U V W} i j := by
    have h : biInducedRestrict M (i ≫ j).unop =
        (biInducedRestrict M j.unop).comp (biInducedRestrict M i.unop) :=
      TensorProduct.ext' fun m R => congrArg₂ (· ⊗ₜ[k] ·) (M.map_comp_apply i j m) rfl
    exact AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom h)

instance (U : (Opens X.left)ᵒᵖ) :
    Module ((biOperatorPresheaf X).obj U) ((biInducedPresheaf M).obj U) :=
  Module.compHom (BiInducedSections M U.unop) (biInducedAction M U.unop).toRingHom

/-- The presheaf of modules `U ↦ M(U) ⊗_k D_X(U)`. -/
def biInducedObj : PresheafOfModules.{u} (biOperatorPresheaf X) :=
  PresheafOfModules.ofPresheaf (biInducedPresheaf M) fun _ _ i a x =>
    biInducedRestrict_action M i.unop a x

variable {M N}

/-- A map of presheaves of modules on the sections over an open, linear over the constants. -/
def operatorSectionsHom (f : M ⟶ N) (U : X.left.Opens) :
    operatorSections M U →ₗ[k] operatorSections N U where
  toFun m := f.app (op U) m
  map_add' := map_add _
  map_smul' c m := (f.app (op U)).hom.map_smul (algebraMap k (differentialOperatorsOn X U) c) m

/-- The map on `M(U) ⊗_k D_X(U)` induced by a map of modules. -/
def biInducedMapApp (f : M ⟶ N) (U : X.left.Opens) :
    BiInducedSections M U →ₗ[k] BiInducedSections N U :=
  TensorProduct.map (operatorSectionsHom f U) LinearMap.id

theorem biInducedMapApp_action (f : M ⟶ N) (U : X.left.Opens) (a : BiOperators X U)
    (x : BiInducedSections M U) :
    biInducedMapApp f U (biInducedAction M U a x) =
      biInducedAction N U a (biInducedMapApp f U x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul P Q =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m R => exact congrArg (· ⊗ₜ[k] (Q * R)) ((f.app (op U)).hom.map_smul P m)

variable (X) in
/-- `M ↦ M ⊗_k D_X` on presheaves of modules. -/
def biInducedFunctor : PresheafOfModules.{u} (differentialOperatorSheaf X).obj ⥤
    PresheafOfModules.{u} (biOperatorPresheaf X) where
  obj M := biInducedObj M
  map {M N} f := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (biInducedMapApp f U.unop).toAddMonoidHom
      naturality := fun U V i => by
        have h : (biInducedMapApp f V.unop).comp (biInducedRestrict M i.unop) =
            (biInducedRestrict N i.unop).comp (biInducedMapApp f U.unop) :=
          TensorProduct.ext' fun m R => congrArg (· ⊗ₜ[k] restrictOperators X i.unop.le R)
            (PresheafOfModules.naturality_apply f i m)
        exact AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom h) }
    fun U a x => biInducedMapApp_action f U.unop a x
  map_id M := by
    ext U : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun
      (show biInducedMapApp (𝟙 M) U.unop = LinearMap.id from
        TensorProduct.ext' fun _ _ => rfl) x)
  map_comp f g := by
    ext U : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun
      (show biInducedMapApp (f ≫ g) U.unop =
          (biInducedMapApp g U.unop).comp (biInducedMapApp f U.unop) from
        TensorProduct.ext' fun _ _ => rfl) x)

section Adjunction

variable {P : PresheafOfModules.{u} (biOperatorPresheaf X)}

/-- The sections of a presheaf of modules over `U ↦ D_X(U) ⊗_k D_X(U)`. -/
abbrev biSections (P : PresheafOfModules.{u} (biOperatorPresheaf X)) (U : X.left.Opens) : Type u :=
  P.obj (op U)

instance biSectionsModule (U : X.left.Opens) : Module (BiOperators X U) (biSections P U) :=
  inferInstanceAs (Module ((biOperatorPresheaf X).obj (op U)) (P.obj (op U)))

/-- The sections form a `k`-module through the constants. -/
@[implicit_reducible]
def biSectionsScalar (U : X.left.Opens) : Module k (biSections P U) :=
  Module.compHom _ (algebraMap k (BiOperators X U))

attribute [local instance] biSectionsScalar

instance biSectionsTower (U : X.left.Opens) : IsScalarTower k (BiOperators X U) (biSections P U) :=
  ⟨fun c a m => (congrArg (· • m) (Algebra.smul_def c a)).trans (mul_smul _ _ _)⟩

/-- Restriction of scalars along the first factor, on presheaves. -/
abbrev firstRestrictPresheaf : PresheafOfModules.{u} (biOperatorPresheaf X) ⥤
    PresheafOfModules.{u} (differentialOperatorSheaf X).obj :=
  PresheafOfModules.restrictScalars (firstFactorPresheaf X)

/-- A map into the first restriction, on sections and linear over the constants. -/
def firstRestrictHomApp (φ : M ⟶ firstRestrictPresheaf.obj P) (U : X.left.Opens) :
    operatorSections M U →ₗ[k] biSections P U where
  toFun m := φ.app (op U) m
  map_add' := map_add _
  map_smul' c m := by
    refine ((φ.app (op U)).hom.map_smul (algebraMap k (differentialOperatorsOn X U) c) m).trans ?_
    exact congrArg (fun a : BiOperators X U => a • (show biSections P U from φ.app (op U) m))
      ((Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := differentialOperatorsOn X U)
        (B := differentialOperatorsOn X U)).commutes c)

/-- The bilinear map `(m, Q) ↦ (1 ⊗ Q) φ(m)`. -/
def biInducedDescBilin (φ : M ⟶ firstRestrictPresheaf.obj P) (U : X.left.Opens) :
    operatorSections M U →ₗ[k] differentialOperatorsOn X U →ₗ[k] biSections P U :=
  LinearMap.flip
    ((LinearMap.lcomp k (biSections P U) (firstRestrictHomApp φ U)).comp
      ((Algebra.lsmul k k (biSections P U)).toLinearMap.comp
        (Algebra.TensorProduct.includeRight (R := k) (A := differentialOperatorsOn X U)
          (B := differentialOperatorsOn X U)).toLinearMap))

/-- `m ⊗ Q ↦ (1 ⊗ Q) φ(m)`. -/
def biInducedDesc (φ : M ⟶ firstRestrictPresheaf.obj P) (U : X.left.Opens) :
    BiInducedSections M U →ₗ[k] biSections P U :=
  TensorProduct.lift (biInducedDescBilin φ U)

theorem biInducedDesc_tmul (φ : M ⟶ firstRestrictPresheaf.obj P) (U : X.left.Opens)
    (m : operatorSections M U) (Q : differentialOperatorsOn X U) :
    biInducedDesc φ U (m ⊗ₜ[k] Q) =
      ((1 : differentialOperatorsOn X U) ⊗ₜ[k] Q : BiOperators X U) • firstRestrictHomApp φ U m :=
  rfl

theorem firstRestrictHomApp_smul (φ : M ⟶ firstRestrictPresheaf.obj P) (U : X.left.Opens)
    (D : differentialOperatorsOn X U) (m : operatorSections M U) :
    firstRestrictHomApp φ U (D • m) =
      (D ⊗ₜ[k] (1 : differentialOperatorsOn X U) : BiOperators X U) • firstRestrictHomApp φ U m :=
  (φ.app (op U)).hom.map_smul D m

theorem biInducedDesc_action (φ : M ⟶ firstRestrictPresheaf.obj P) (U : X.left.Opens)
    (a : BiOperators X U) (x : BiInducedSections M U) :
    biInducedDesc φ U (biInducedAction M U a x) = a • biInducedDesc φ U x :=
  desc_tensorAction (biInducedDesc_tmul φ U) (firstRestrictHomApp_smul φ U) a x

theorem biInducedDesc_restrict (φ : M ⟶ firstRestrictPresheaf.obj P) {U U' : X.left.Opens}
    (i : U' ⟶ U) (x : BiInducedSections M U) :
    biInducedDesc φ U' (biInducedRestrict M i x) = P.map i.op (biInducedDesc φ U x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; exact (map_add _ _ _).symm
  | tmul m R =>
    rw [biInducedDesc_tmul]
    refine Eq.trans ?_ (P.map_smul i.op _ _).symm
    refine (biInducedDesc_tmul φ U' (operatorSectionsMap M i m) (restrictOperators X i.le R)).trans ?_
    have h : ((1 : differentialOperatorsOn X U') ⊗ₜ[k] restrictOperators X i.le R :
        BiOperators X U') = restrictBiOperators X i.le (1 ⊗ₜ[k] R) := by
      rw [restrictBiOperators_tmul, map_one]
    rw [h]
    exact congrArg (fun y : biSections P U' => restrictBiOperators X i.le (1 ⊗ₜ[k] R) • y)
      (PresheafOfModules.naturality_apply φ i.op m)

/-- The map out of the induced presheaf given by a map into the first restriction. -/
def biInducedUncurry (φ : M ⟶ firstRestrictPresheaf.obj P) : biInducedObj M ⟶ P :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (biInducedDesc φ U.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
        biInducedDesc_restrict φ i.unop x) }
    fun U a x => biInducedDesc_action φ U.unop a x

/-- The map into the first restriction given by a map out of the induced presheaf: `m ↦ ψ(m ⊗ 1)`.
-/
def biInducedCurry (ψ : biInducedObj M ⟶ P) : M ⟶ firstRestrictPresheaf.obj P :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun m : operatorSections M U.unop =>
          (ψ.app U (m ⊗ₜ[k] (1 : differentialOperatorsOn X U.unop) : BiInducedSections M U.unop) :
            P.obj U))
        fun (m m' : operatorSections M U.unop) => (congrArg (ψ.app U) (TensorProduct.add_tmul m m' 1)).trans (map_add _ _ _))
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun (m : operatorSections M U.unop) => by
        refine Eq.trans ?_ (PresheafOfModules.naturality_apply ψ i
          ((show operatorSections M U.unop from m) ⊗ₜ[k] (1 : differentialOperatorsOn X U.unop) :
            BiInducedSections M U.unop))
        exact congrArg (ψ.app V) (congrArg (operatorSectionsMap M i.unop m ⊗ₜ[k] ·)
          (map_one (restrictOperators X i.unop.le)).symm)) }
    fun U D (m : operatorSections M U.unop) => by
      refine Eq.trans ?_ ((ψ.app U).hom.map_smul ((show differentialOperatorsOn X U.unop from D)
        ⊗ₜ[k] (1 : differentialOperatorsOn X U.unop))
        (m ⊗ₜ[k] (1 : differentialOperatorsOn X U.unop) : BiInducedSections M U.unop))
      exact congrArg (ψ.app U)
        (congrArg ((show differentialOperatorsOn X U.unop from D) • (show operatorSections M U.unop
          from m) ⊗ₜ[k] ·) (one_mul 1).symm)

/-- Maps out of the induced presheaf are maps into the first restriction. -/
def biInducedHomEquiv (M : PresheafOfModules.{u} (differentialOperatorSheaf X).obj)
    (P : PresheafOfModules.{u} (biOperatorPresheaf X)) :
    (biInducedObj M ⟶ P) ≃ (M ⟶ firstRestrictPresheaf.obj P) where
  toFun := biInducedCurry
  invFun := biInducedUncurry
  left_inv ψ := by
    ext U : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change biInducedDesc (biInducedCurry ψ) U.unop x = ψ.app U x
    induction x using TensorProduct.induction_on with
    | zero => exact ((biInducedDesc _ _).map_zero).trans (map_zero _).symm
    | add x y hx hy =>
      exact ((biInducedDesc _ _).map_add x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add (ψ.app U).hom x y).symm)
    | tmul m R =>
      refine ((ψ.app U).hom.map_smul ((1 : differentialOperatorsOn X U.unop) ⊗ₜ[k] R)
        (m ⊗ₜ[k] (1 : differentialOperatorsOn X U.unop) : BiInducedSections M U.unop)).symm.trans ?_
      exact congrArg (ψ.app U) (congrArg₂ (· ⊗ₜ[k] ·) (one_smul _ m) (mul_one R))
  right_inv φ := by
    ext U : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    exact one_smul (BiOperators X U.unop) (firstRestrictHomApp φ U.unop m)

variable (X) in
/-- Induction is left adjoint to restriction along the first factor, on presheaves. -/
def biInducedAdjunction : biInducedFunctor X ⊣ firstRestrictPresheaf :=
  Adjunction.mkOfHomEquiv
    { homEquiv := biInducedHomEquiv
      homEquiv_naturality_left_symm := fun {M' M P} g φ => by
        ext U : 1
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        change biInducedDesc (g ≫ φ) U.unop x =
          biInducedDesc φ U.unop (biInducedMapApp g U.unop x)
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul m R => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

variable (X) in
/-- The functor `M ↦ M ⊗_k D_X` on sheaves of modules. -/
def biInduction : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (biOperatorSheaf X) :=
  SheafOfModules.forget _ ⋙ biInducedFunctor X ⋙ biModuleSheafify X

variable (X) in
/-- Induction is left adjoint to restriction along the first factor. -/
def biInductionAdjunction : biInduction X ⊣ SheafOfModules.restrictScalars (firstFactor X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).homEquiv _ N).trans
          (((biInducedAdjunction X).homEquiv M.val _).trans
            { toFun := fun f => ⟨f⟩
              invFun := fun f => f.val
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl })
      homEquiv_naturality_left_symm := fun {M' M N} g f => by
        exact (congrArg
          ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).homEquiv _ N).symm
          ((biInducedAdjunction X).homEquiv_naturality_left_symm g.val
            (show M.val ⟶ firstRestrictPresheaf.obj ((SheafOfModules.forget _ ⋙
              PresheafOfModules.restrictScalars (toBiOperatorSheaf X)).obj N) from f.val))).trans
          ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf
            X)).homEquiv_naturality_left_symm _ _)
      homEquiv_naturality_right := fun {M N N'} f g => by
        exact SheafOfModules.hom_ext ((congrArg ((biInducedAdjunction X).homEquiv M.val _)
          ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf
            X)).homEquiv_naturality_right f g)).trans
          ((biInducedAdjunction X).homEquiv_naturality_right _ _)) }

end Adjunction

section Exact

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Over a field the induced presheaf of an injective map is injective. -/
theorem injective_biInducedMapApp {M N : PresheafOfModules.{u} (differentialOperatorSheaf X).obj}
    (f : M ⟶ N) [Mono f] (U : X.left.Opens) : Function.Injective (biInducedMapApp f U) :=
  have : @Module.Free k (differentialOperatorsOn X U) _ _ _ :=
    Module.Free.of_divisionRing (K := k) (V := differentialOperatorsOn X U)
  have : Module.Flat k (differentialOperatorsOn X U) := Module.Flat.of_free
  Module.Flat.rTensor_preserves_injective_linearMap (operatorSectionsHom f U)
    (PresheafOfModules.injective_of_mono f (op U))

instance : (biInduction X).IsLeftAdjoint := (biInductionAdjunction X).isLeftAdjoint

instance : (biInduction X).Additive := (biInductionAdjunction X).left_adjoint_additive

instance : PreservesFiniteLimits (biModuleSheafify X) :=
  inferInstanceAs (PreservesFiniteLimits
    (PresheafOfModules.sheafification.{u} (toBiOperatorSheaf X)))

instance : (biInduction X).PreservesMonomorphisms where
  preserves {M N} f _ := by
    have : Mono ((biInducedFunctor X).map ((SheafOfModules.forget _).map f)) :=
      PresheafOfModules.mono_of_injective fun U x y h =>
        injective_biInducedMapApp X ((SheafOfModules.forget _).map f) U.unop h
    exact inferInstanceAs (Mono ((biModuleSheafify X).map _))

instance : PreservesFiniteColimits (biInduction X) := inferInstance

/-- Over a field induction is exact. -/
instance preservesFiniteLimits_biInduction : PreservesFiniteLimits (biInduction X) :=
  have : (biInduction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  Functor.preservesFiniteLimits_of_preservesHomology _

end Exact

end ClassicalLanglands

end
