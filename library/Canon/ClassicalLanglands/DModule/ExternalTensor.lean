import Canon.ClassicalLanglands.DModule.BiOperators
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The tensor product over the base of two complexes of D-modules

For complexes `K`, `L` of left `D_X`-modules the tensor products over `k` of their complexes of
sections form, after sheafification, a complex of modules over `D_X ⊗_k D_X`.  The tensor product
over the functions and the external product of D-modules are made from it.

## Main definitions

* `ClassicalLanglands.externalTensor`: the functor `(K, L) ↦ K ⊗_k L`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct
  HomologicalComplex

namespace ClassicalLanglands

/-- A bilinear family of endomorphisms multiplicative on pairs is multiplicative. -/
theorem lift_mul {k A A' M : Type*} [CommRing k] [NonUnitalNonAssocSemiring A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] [NonUnitalNonAssocSemiring A'] [Module k A']
    [SMulCommClass k A' A'] [IsScalarTower k A' A'] [AddCommMonoid M] [Module k M]
    (β : A →ₗ[k] A' →ₗ[k] Module.End k M)
    (h : ∀ P Q P' Q', β (P * P') (Q * Q') = β P Q * β P' Q') (E E' : A ⊗[k] A') :
    TensorProduct.lift β (E * E') = TensorProduct.lift β E * TensorProduct.lift β E' := by
  induction E using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add E₁ E₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  | tmul P Q =>
    induction E' using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add E₁ E₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
    | tmul P' Q' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, h]

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

instance : (biModuleSheafify X).Additive :=
  (PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).left_adjoint_additive

/-- The sections of a sheaf of left `D_X`-modules on an open as a `k`-module. -/
@[implicit_reducible]
def sectionsScalars (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : Opens X.left) :
    Module k (M.val.obj (op U)) :=
  Module.compHom (M.val.obj (op U)) (constantOperator X (op U))

/-- The `k`-module of sections on an open, as a functor. -/
def linearSections (U : Opens X.left) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} k where
  obj M :=
    letI := sectionsScalars X M U
    ModuleCat.of k (M.val.obj (op U))
  map {M N} φ :=
    letI := sectionsScalars X M U
    letI := sectionsScalars X N U
    ModuleCat.ofHom
      { toFun := fun s : M.val.obj (op U) => φ.val.app (op U) s
        map_add' := map_add (φ.val.app (op U)).hom
        map_smul' := fun c s => map_smul (φ.val.app (op U)).hom (constantOperator X (op U) c) s }

instance (U : Opens X.left) : (linearSections X U).Additive where
  map_add {M N φ ψ} := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable {X}

theorem linearSections_smul {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : Opens X.left} (c : k) (s : M.val.obj (op U)) :
    (c • (show (linearSections X U).obj M from s) : (linearSections X U).obj M) =
      constantOperator X (op U) c • s :=
  rfl

/-- Restriction of sections, naturally. -/
def linearRestrict {U U' : Opens X.left} (h : U' ≤ U) :
    linearSections X U ⟶ linearSections X U' where
  app M := ModuleCat.ofHom (X := (linearSections X U).obj M) (Y := (linearSections X U').obj M)
    { toFun := fun s : M.val.obj (op U) => (M.val.map (homOfLE h).op s : M.val.obj (op U'))
      map_add' := map_add (M.val.map (homOfLE h).op).hom
      map_smul' := fun c (s : M.val.obj (op U)) =>
        (M.val.map_smul (homOfLE h).op (constantOperator X (op U) c) s).trans
        (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U') =>
          r • (M.val.map (homOfLE h).op s : M.val.obj (op U')))
            (map_constantOperator (homOfLE h).op c)) }
  naturality M N φ := ModuleCat.hom_ext (LinearMap.ext fun s : M.val.obj (op U) =>
    (PresheafOfModules.naturality_apply φ.val (homOfLE h).op s).symm)

/-- The action of an operator on sections, naturally. -/
def linearOperator {U : Opens X.left} (P : (differentialOperatorSheaf X).obj.obj (op U)) :
    linearSections X U ⟶ linearSections X U where
  app M := ModuleCat.ofHom (X := (linearSections X U).obj M) (Y := (linearSections X U).obj M)
    { toFun := fun s : M.val.obj (op U) => P • s
      map_add' := fun (s t : M.val.obj (op U)) => smul_add P s t
      map_smul' := fun c (s : M.val.obj (op U)) => (mul_smul _ _ s).symm.trans
        ((congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) => r • s)
          (constantOperator_comm (op U) c P).symm).trans (mul_smul _ _ s)) }
  naturality M N φ := ModuleCat.hom_ext (LinearMap.ext fun s : M.val.obj (op U) =>
    (map_smul (φ.val.app (op U)).hom P s).symm)

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

/-- The complex of sections on an open. -/
abbrev linearComplex (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (U : Opens X.left) : CochainComplex (ModuleCat.{u} k) ℤ :=
  ((linearSections X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The tensor product over `k` of the complexes of sections on an open. -/
abbrev externalSections (U : Opens X.left) : CochainComplex (ModuleCat.{u} k) ℤ :=
  tensorObj (linearComplex K U) (linearComplex L U)

/-- The map of tensor products given by natural maps of sections. -/
abbrev externalHom {U U' : Opens X.left} (σ τ : linearSections X U ⟶ linearSections X U') :
    externalSections K L U ⟶ externalSections K L U' :=
  tensorHom ((NatTrans.mapHomologicalComplex σ _).app K)
    ((NatTrans.mapHomologicalComplex τ _).app L)

/-- The class of `a ⊗ b`. -/
def externalTmul {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (externalSections K L U).X n :=
  ιTensorObj (linearComplex K U) (linearComplex L U) p q n h
    ((show (linearComplex K U).X p from a) ⊗ₜ[k] (show (linearComplex L U).X q from b))

variable {K L}

/-- Maps out of the tensor product agree if they agree on elementary tensors. -/
theorem externalSections_ext {U : Opens X.left} {n : ℤ} {N : ModuleCat.{u} k}
    {f g : (externalSections K L U).X n ⟶ N}
    (h : ∀ p q (hpq : p + q = n) a b,
      f (externalTmul K L hpq a b) = g (externalTmul K L hpq a b)) : f = g :=
  mapBifunctor.hom_ext fun p q hpq => ModuleCat.hom_ext
    (TensorProduct.ext' fun a b => h p q hpq a b)

theorem externalHom_tmul {U U' : Opens X.left} (σ τ : linearSections X U ⟶ linearSections X U')
    {p q n : ℤ} (h : p + q = n) (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (externalHom K L σ τ).f n (externalTmul K L h a b) =
      externalTmul K L h (σ.app (K.X p) a) (τ.app (L.X q) b) := by
  have e := ι_mapBifunctorMap ((NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app L)
    (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ) p q n h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e)
    ((show (linearComplex K U).X p from a) ⊗ₜ[k] (show (linearComplex L U).X q from b))

/-- The action of a pair of operators on the tensor product. -/
abbrev externalPair {U : Opens X.left} (P Q : (differentialOperatorSheaf X).obj.obj (op U)) :
    externalSections K L U ⟶ externalSections K L U :=
  externalHom K L (linearOperator P) (linearOperator Q)

theorem externalPair_tmul {U : Opens X.left} (P Q : (differentialOperatorSheaf X).obj.obj (op U))
    {p q n : ℤ} (h : p + q = n) (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (externalPair (K := K) (L := L) P Q).f n (externalTmul K L h a b) =
      externalTmul K L h (P • a) (Q • b) :=
  externalHom_tmul _ _ h a b

theorem externalTmul_add {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a a' : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    externalTmul K L h (a + a') b = externalTmul K L h a b + externalTmul K L h a' b :=
  (congrArg _ (TensorProduct.add_tmul (show (linearComplex K U).X p from a)
    (show (linearComplex K U).X p from a') (show (linearComplex L U).X q from b))).trans
      (map_add _ _ _)

theorem externalTmul_add' {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b b' : (L.X q).val.obj (op U)) :
    externalTmul K L h a (b + b') = externalTmul K L h a b + externalTmul K L h a b' :=
  (congrArg _ (TensorProduct.tmul_add (show (linearComplex K U).X p from a)
    (show (linearComplex L U).X q from b) (show (linearComplex L U).X q from b'))).trans
      (map_add _ _ _)

theorem externalTmul_smul {U : Opens X.left} {p q n : ℤ} (h : p + q = n) (c : k)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    externalTmul K L h (constantOperator X (op U) c • a) b = c • externalTmul K L h a b :=
  (congrArg _ (TensorProduct.smul_tmul' c (show (linearComplex K U).X p from a)
    (show (linearComplex L U).X q from b)).symm).trans (map_smul _ c _)

theorem externalTmul_smul' {U : Opens X.left} {p q n : ℤ} (h : p + q = n) (c : k)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    externalTmul K L h a (constantOperator X (op U) c • b) = c • externalTmul K L h a b :=
  (congrArg _ (TensorProduct.tmul_smul c (show (linearComplex K U).X p from a)
    (show (linearComplex L U).X q from b))).trans (map_smul _ c _)

/-- The actions of pairs of operators in one degree, bilinearly. -/
def externalPairBilinear (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (U : Opens X.left) (n : ℤ) :
    differentialOperatorsOn X U →ₗ[k] differentialOperatorsOn X U →ₗ[k]
      Module.End k ((externalSections K L U).X n) where
  toFun (P : (differentialOperatorSheaf X).obj.obj (op U)) :=
    { toFun := fun (Q : (differentialOperatorSheaf X).obj.obj (op U)) => ((externalPair (K := K) (L := L) P Q).f n).hom
      map_add' := fun (Q Q' : (differentialOperatorSheaf X).obj.obj (op U)) => congrArg ModuleCat.Hom.hom (externalSections_ext
        (g := (externalPair P Q).f n + (externalPair P Q').f n) fun p q h a b =>
          (externalPair_tmul _ _ h a b).trans
            ((congrArg (externalTmul K L h (P • a)) (add_smul _ _ b)).trans
              ((externalTmul_add' h _ _ _).trans (congrArg₂ (· + ·)
                (externalPair_tmul P Q h a b).symm (externalPair_tmul P Q' h a b).symm))))
      map_smul' := fun c (Q : (differentialOperatorSheaf X).obj.obj (op U)) => congrArg ModuleCat.Hom.hom (externalSections_ext
        (g := c • (externalPair P Q).f n) fun p q h a b =>
          (externalPair_tmul _ _ h a b).trans
            ((congrArg (externalTmul K L h (P • a))
              ((congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) => r • b)
                (Algebra.smul_def c (show differentialOperatorsOn X U from Q))).trans (mul_smul _ _ b))).trans
              ((externalTmul_smul' h c _ _).trans
                (congrArg (c • ·) (externalPair_tmul P Q h a b).symm)))) }
  map_add' (P P' : (differentialOperatorSheaf X).obj.obj (op U)) := LinearMap.ext fun (Q : (differentialOperatorSheaf X).obj.obj (op U)) => congrArg ModuleCat.Hom.hom (externalSections_ext
    (g := (externalPair P Q).f n + (externalPair P' Q).f n) fun p q h a b =>
      (externalPair_tmul _ _ h a b).trans
        ((congrArg (externalTmul K L h · (Q • b)) (add_smul _ _ a)).trans
          ((externalTmul_add h _ _ _).trans (congrArg₂ (· + ·)
            (externalPair_tmul P Q h a b).symm (externalPair_tmul P' Q h a b).symm))))
  map_smul' c (P : (differentialOperatorSheaf X).obj.obj (op U)) := LinearMap.ext fun (Q : (differentialOperatorSheaf X).obj.obj (op U)) => congrArg ModuleCat.Hom.hom (externalSections_ext
    (g := c • (externalPair P Q).f n) fun p q h a b =>
      (externalPair_tmul _ _ h a b).trans
        ((congrArg (externalTmul K L h · (Q • b))
          ((congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) => r • a)
            (Algebra.smul_def c (show differentialOperatorsOn X U from P))).trans (mul_smul _ _ a))).trans
          ((externalTmul_smul h c _ _).trans
            (congrArg (c • ·) (externalPair_tmul P Q h a b).symm))))

/-- The action of `D_X(U) ⊗_k D_X(U)` on the tensor product in degree `n`. -/
def externalAction (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (U : Opens X.left) (n : ℤ) :
    BiOperators X U →ₗ[k] Module.End k ((externalSections K L U).X n) :=
  TensorProduct.lift (externalPairBilinear K L U n)

theorem externalAction_tmul {U : Opens X.left} {n : ℤ} (P Q : differentialOperatorsOn X U)
    (z : (externalSections K L U).X n) :
    externalAction K L U n (P ⊗ₜ[k] Q) z = (externalPair (K := K) (L := L) P Q).f n z := by
  rw [externalAction, TensorProduct.lift.tmul]
  rfl

theorem externalPairBilinear_mul {U : Opens X.left} {n : ℤ}
    (P Q P' Q' : differentialOperatorsOn X U) :
    externalPairBilinear K L U n (P * P') (Q * Q') =
      externalPairBilinear K L U n P Q * externalPairBilinear K L U n P' Q' :=
  congrArg ModuleCat.Hom.hom (externalSections_ext
    (g := (externalPair P' Q').f n ≫ (externalPair P Q).f n) fun p q h a b =>
      (externalPair_tmul _ _ h a b).trans
        ((congrArg₂ (externalTmul K L h)
          (mul_smul (show (differentialOperatorSheaf X).obj.obj (op U) from P)
            (show (differentialOperatorSheaf X).obj.obj (op U) from P') a)
          (mul_smul (show (differentialOperatorSheaf X).obj.obj (op U) from Q)
            (show (differentialOperatorSheaf X).obj.obj (op U) from Q') b)).trans
          ((externalPair_tmul P Q h _ _).symm.trans
            (congrArg ((externalPair P Q).f n) (externalPair_tmul P' Q' h a b).symm))))

theorem externalPairBilinear_one (U : Opens X.left) (n : ℤ) :
    externalPairBilinear K L U n 1 1 = 1 :=
  congrArg ModuleCat.Hom.hom (externalSections_ext (g := 𝟙 _) fun p q h a b =>
    (externalPair_tmul _ _ h a b).trans
      (congrArg₂ (externalTmul K L h)
        (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) a)
        (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) b)))

variable (K L) in
/-- The action as a map of rings. -/
def externalActionHom (U : Opens X.left) (n : ℤ) :
    BiOperators X U →+* Module.End k ((externalSections K L U).X n) where
  toFun := externalAction K L U n
  map_one' := (externalAction_one U n)
  map_mul' := lift_mul (externalPairBilinear K L U n) externalPairBilinear_mul
  map_zero' := map_zero _
  map_add' := map_add _
where
  externalAction_one (U : Opens X.left) (n : ℤ) :
      externalAction K L U n ((1 : differentialOperatorsOn X U) ⊗ₜ[k] 1) = 1 := by
    rw [externalAction, TensorProduct.lift.tmul]
    exact externalPairBilinear_one U n

variable (K L) in
/-- The restriction maps of the tensor products of sections. -/
abbrev externalRestrict {U U' : Opens X.left} (h : U' ≤ U) :
    externalSections K L U ⟶ externalSections K L U' :=
  externalHom K L (linearRestrict h) (linearRestrict h)

theorem externalRestrict_tmul {U U' : Opens X.left} (hU : U' ≤ U) {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (externalRestrict K L hU).f n (externalTmul K L h a b) =
      externalTmul K L h (show (K.X p).val.obj (op U') from (K.X p).val.map (homOfLE hU).op a)
        (show (L.X q).val.obj (op U') from (L.X q).val.map (homOfLE hU).op b) :=
  externalHom_tmul _ _ h a b

theorem externalRestrict_self (U : Opens X.left) (n : ℤ) :
    (externalRestrict K L (le_refl U)).f n = 𝟙 _ :=
  externalSections_ext fun p q h a b =>
    (externalRestrict_tmul le_rfl h a b).trans (congrArg₂ (externalTmul K L h)
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        ((K.X p).val.presheaf.map_id (op U))) a)
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        ((L.X q).val.presheaf.map_id (op U))) b))

theorem externalRestrict_trans {U U' U'' : Opens X.left} (h : U' ≤ U) (h' : U'' ≤ U') (n : ℤ) :
    (externalRestrict K L h).f n ≫ (externalRestrict K L h').f n =
      (externalRestrict K L (h'.trans h)).f n :=
  externalSections_ext fun p q hpq a b =>
    ((congrArg ((externalRestrict K L h').f n) (externalRestrict_tmul h hpq a b)).trans
      (externalRestrict_tmul h' hpq _ _)).trans
        ((congrArg₂ (externalTmul K L hpq)
          ((K.X p).val.map_comp_apply (homOfLE h).op (homOfLE h').op a).symm
          ((L.X q).val.map_comp_apply (homOfLE h).op (homOfLE h').op b).symm).trans
          (externalRestrict_tmul (h'.trans h) hpq a b).symm)

theorem externalRestrict_action {U U' : Opens X.left} (h : U' ≤ U) {n : ℤ} (E : BiOperators X U)
    (z : (externalSections K L U).X n) :
    (externalRestrict K L h).f n (externalAction K L U n E z) =
      externalAction K L U' n (restrictBiOperators X h E) ((externalRestrict K L h).f n z) := by
  induction E using TensorProduct.induction_on generalizing z with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add E E' h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul P Q =>
    rw [restrictBiOperators_tmul, externalAction_tmul, externalAction_tmul]
    refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalPair P Q).f n ≫ (externalRestrict K L h).f n)
      (g := (externalRestrict K L h).f n ≫
        (externalPair (restrictOperators X h P) (restrictOperators X h Q)).f n)
      fun p q hpq a b => ?_)) z
    exact ((congrArg ((externalRestrict K L h).f n) (externalPair_tmul P Q hpq a b)).trans
      (externalRestrict_tmul h hpq _ _)).trans
        ((congrArg₂ (externalTmul K L hpq) ((K.X p).val.map_smul (homOfLE h).op P a)
          ((L.X q).val.map_smul (homOfLE h).op Q b)).trans
          ((congrArg ((externalPair _ _).f n) (externalRestrict_tmul h hpq a b)).trans
            (externalPair_tmul _ _ hpq _ _)).symm)

variable (K L) in
/-- The abelian presheaf of tensor products of sections in one degree. -/
def externalPresheaf (n : ℤ) : (Opens X.left)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ((externalSections K L U.unop).X n)
  map i := AddCommGrpCat.ofHom ((externalRestrict K L i.unop.le).f n).hom.toAddMonoidHom
  map_id U := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalRestrict_self U.unop n)) z)
  map_comp i j := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (externalRestrict_trans i.unop.le j.unop.le n)) z).symm)

variable (K L) in
/-- The module structure on the tensor product of sections. -/
@[implicit_reducible]
def externalModule (n : ℤ) (U : (Opens X.left)ᵒᵖ) :
    Module ((biOperatorPresheaf X).obj U) ((externalPresheaf K L n).obj U) :=
  Module.compHom ((externalSections K L U.unop).X n) (externalActionHom K L U.unop n)

variable (K L) in
/-- The presheaf of `D_X ⊗_k D_X`-modules in one degree. -/
def externalObj (n : ℤ) : PresheafOfModules.{u} (biOperatorPresheaf X) :=
  @PresheafOfModules.ofPresheaf _ _ (biOperatorPresheaf X) (externalPresheaf K L n)
    (externalModule K L n) fun _ _ i E z => externalRestrict_action i.unop.le E z

theorem action_comm {U : Opens X.left} {n m : ℤ} {K' L' : CochainComplex
    (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (f : (externalSections K L U).X n ⟶ (externalSections K' L' U).X m)
    (h : ∀ P Q, (externalPair P Q).f n ≫ f = f ≫ (externalPair P Q).f m) (E : BiOperators X U)
    (z : (externalSections K L U).X n) :
    f (externalAction K L U n E z) = externalAction K' L' U m E (f z) := by
  induction E using TensorProduct.induction_on generalizing z with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add E E' h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul P Q =>
    rw [externalAction_tmul, externalAction_tmul]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h P Q)) z

variable (K L) in
/-- The differential, as a map of presheaves of modules. -/
def externalD (n m : ℤ) : externalObj K L n ⟶ externalObj K L m :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        ((externalSections K L U.unop).d n m).hom.toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          ((externalRestrict K L i.unop.le).comm n m)) z) }
    fun _ E z => action_comm _ (fun P Q => (externalPair P Q).comm n m) E z

variable (K L) in
/-- The complex of presheaves of `D_X ⊗_k D_X`-modules. -/
def externalComplex : CochainComplex (PresheafOfModules.{u} (biOperatorPresheaf X)) ℤ where
  X := externalObj K L
  d := externalD K L
  shape i j h := by
    ext U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((externalSections K L U.unop).shape i j h)) z
  d_comp_d' i j l _ _ := by
    ext U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((externalSections K L U.unop).d_comp_d i j l)) z

variable {K' L' K'' L'' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}

/-- The map induced on one open. -/
abbrev externalMapSections (φ : K ⟶ K') (ψ : L ⟶ L') (U : Opens X.left) :
    externalSections K L U ⟶ externalSections K' L' U :=
  tensorHom (((linearSections X U).mapHomologicalComplex _).map φ)
    (((linearSections X U).mapHomologicalComplex _).map ψ)

theorem externalMapSections_tmul (φ : K ⟶ K') (ψ : L ⟶ L') {U : Opens X.left} {p q n : ℤ}
    (h : p + q = n) (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (externalMapSections φ ψ U).f n (externalTmul K L h a b) =
      externalTmul K' L' h ((φ.f p).val.app (op U) a) ((ψ.f q).val.app (op U) b) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_mapBifunctorMap
    (((linearSections X U).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
    (((linearSections X U).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ)
    (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ) p q n h))
    ((show (linearComplex K U).X p from a) ⊗ₜ[k] (show (linearComplex L U).X q from b))

/-- The map induced in one degree. -/
def externalMapObj (φ : K ⟶ K') (ψ : L ⟶ L') (n : ℤ) :
    externalObj K L n ⟶ externalObj K' L' n :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        ((externalMapSections φ ψ U.unop).f n).hom.toAddMonoidHom
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
          (f := (externalRestrict K L i.unop.le).f n ≫ (externalMapSections φ ψ V.unop).f n)
          (g := (externalMapSections φ ψ U.unop).f n ≫ (externalRestrict K' L' i.unop.le).f n)
          fun p q h a b =>
            ((congrArg ((externalMapSections φ ψ V.unop).f n)
              (externalRestrict_tmul i.unop.le h a b)).trans
              (externalMapSections_tmul φ ψ h _ _)).trans
              ((congrArg₂ (externalTmul K' L' h)
                (PresheafOfModules.naturality_apply (φ.f p).val (homOfLE i.unop.le).op a)
                (PresheafOfModules.naturality_apply (ψ.f q).val (homOfLE i.unop.le).op b)).trans
              ((congrArg ((externalRestrict K' L' i.unop.le).f n)
                (externalMapSections_tmul φ ψ h a b)).trans
                (externalRestrict_tmul i.unop.le h _ _)).symm))) z) }
    fun U E z => action_comm ((externalMapSections φ ψ U.unop).f n) (fun P Q =>
      externalSections_ext fun p q h a b =>
        ((congrArg ((externalMapSections φ ψ U.unop).f n) (externalPair_tmul P Q h a b)).trans
          (externalMapSections_tmul φ ψ h _ _)).trans
        ((congrArg₂ (externalTmul K' L' h)
          (map_smul ((φ.f p).val.app (op U.unop)).hom P a)
          (map_smul ((ψ.f q).val.app (op U.unop)).hom Q b)).trans
        ((congrArg ((externalPair P Q).f n) (externalMapSections_tmul φ ψ h a b)).trans
          (externalPair_tmul P Q h _ _)).symm)) E z

/-- The map of complexes induced by maps of complexes. -/
def externalMap (φ : K ⟶ K') (ψ : L ⟶ L') : externalComplex K L ⟶ externalComplex K' L' where
  f := externalMapObj φ ψ
  comm' i j _ := by
    ext U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((externalMapSections φ ψ U.unop).comm i j)) z

variable (X) in
/-- The tensor product over `k` of complexes of presheaves of sections, functorially. -/
def externalFunctor :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ×
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (PresheafOfModules.{u} (biOperatorPresheaf X)) ℤ where
  obj T := externalComplex T.1 T.2
  map φ := externalMap φ.1 φ.2
  map_id T := by
    ext n U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalMapSections (𝟙 T.1) (𝟙 T.2) U.unop).f n) (g := 𝟙 _) fun p q h a b =>
        externalMapSections_tmul _ _ h a b)) z
  map_comp {T₁ T₂ T₃} φ ψ := by
    ext n U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalMapSections (φ.1 ≫ ψ.1) (φ.2 ≫ ψ.2) U.unop).f n)
      (g := (externalMapSections φ.1 φ.2 U.unop).f n ≫ (externalMapSections ψ.1 ψ.2 U.unop).f n)
      fun p q h a b => (externalMapSections_tmul _ _ h a b).trans
        ((congrArg _ (externalMapSections_tmul φ.1 φ.2 h a b)).trans
          (externalMapSections_tmul ψ.1 ψ.2 h _ _)).symm)) z

variable (X) in
/-- The tensor product `K ⊗_k L` over the constants of two complexes of left `D_X`-modules on one
scheme `X`, a complex of modules over `D_X ⊗_k D_X`: the sheaves associated with the total complexes
of the tensor products of sections, each factor acting on its own complex.

It is a building block.  Tensored with the bidifferential operators it gives the tensor product over
`O_X` (`ClassicalLanglands.derivedTensorProduct`), and so, for the inverse images of a module on `X`
and a module on `Y` along the two projections of `X × Y`, their external product
(`LanglandsSatake.externalProduct`).

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Miller, Lectures on Algebraic Topology, Definition 25.1; Rognes, Spectral Sequences,
Definition 6.3.1
See more: standard notion (tensor product of complexes of sheaves over the constant sheaf `k`)
Convention: a building block, not the external product: the tensor product is over the constants and on `X` itself; it is `p₁⁻¹K ⊗_k p₂⁻¹L`, from which one forms the external product, restricted to the diagonal as a sheaf of abelian groups, with `D_X ⊗_k D_X` in place of the operators on `X ×_k X`. -/
def externalTensor :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ×
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ :=
  externalFunctor X ⋙ (biModuleSheafify X).mapHomologicalComplex (ComplexShape.up ℤ)

end ClassicalLanglands
