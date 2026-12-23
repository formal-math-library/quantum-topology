import Canon.ClassicalLanglands.DModule.ExternalTensor
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf
import Canon.Lemmas.SatakeTheory.ExternalProducts.Diagonal
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Single
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# Tests for the tensor product of complexes of D-modules

Maps out of the product are pairings of sections which respect the operators in each argument, and
as a sheaf of modules over the constants it is the direct sum of Mathlib's tensor products.  It is
zero with zero on either side, adds degrees, carries the differential with the sign of the left
degree, lets each factor of `D ⊗ D` act on its own complex and keeps quasi-isomorphisms over a
field.  On the affine line the functions tensored with themselves contain the polynomials in two
variables, on which `d/dx ⊗ 1` and `1 ⊗ d/dx` are the partial derivatives.  Tensored with the
bidifferential operators the product is the external product on `X × X`, pulled back to the
diagonal; on `X × Y`, for the inverse images along the projections, it gives the external product
itself.
-/

namespace ClassicalLanglands.ExternalTensorTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry TensorProduct
  DerivedGeometry.DifferentialOperatorSheafTests HomologicalComplex Polynomial

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}

/-- The class of `a ⊗ b` in the tensor product. -/
def tensorClass (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    {U : Opens X.left} {p q n : ℤ} (h : p + q = n) (a : (K.X p).val.obj (op U))
    (b : (L.X q).val.obj (op U)) : (((externalTensor X).obj (K, L)).X n).val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (externalObj K L n)).app (op U) (externalTmul K L h a b)

theorem smul_tensorClass {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U))
    (P Q : (differentialOperatorSheaf X).obj.obj (op U)) :
    (show (biOperatorSheaf X).obj.obj (op U) from (toBiOperatorSheaf X).app (op U)
        ((show differentialOperatorsOn X U from P) ⊗ₜ[k] (show differentialOperatorsOn X U from Q)))
      • tensorClass K L h a b = tensorClass K L h (P • a) (Q • b) := by
  refine ((((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (externalObj K L n)).app (op U)).hom.map_smul
      (show (biOperatorPresheaf X).obj (op U) from
        (show differentialOperatorsOn X U from P) ⊗ₜ[k] (show differentialOperatorsOn X U from Q))
      (externalTmul K L h a b)).symm.trans ?_
  exact congrArg (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (externalObj K L n)).app (op U))
      ((externalAction_tmul _ _ _).trans (externalPair_tmul P Q h a b))

theorem isZero_externalObj_of_forall {n : ℤ}
    (h : ∀ (U : Opens X.left) (z : (externalSections K L U).X n), z = 0) :
    IsZero (((externalTensor X).obj (K, L)).X n) :=
  (biModuleSheafify X).map_isZero ((IsZero.iff_id_eq_zero _).2 (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z => h U.unop z)))

theorem isZero_of_pairs_zero {n : ℤ}
    (h : ∀ p q : ℤ, p + q = n → IsZero (K.X p) ∨ IsZero (L.X q)) :
    IsZero (((externalTensor X).obj (K, L)).X n) := by
  refine isZero_externalObj_of_forall fun U z => ?_
  have e : (𝟙 ((externalSections K L U).X n)) = 0 :=
    externalSections_ext fun p q hpq a b => by
      change externalTmul K L hpq a b = 0
      rcases h p q hpq with hp | hq
      · obtain rfl : a = 0 :=
          congrArg (fun φ : K.X p ⟶ K.X p => φ.val.app (op U) a) (hp.eq_of_src (𝟙 _) 0)
        exact left_eq_add.1 ((congrArg (externalTmul K L hpq · b) (zero_add 0).symm).trans
          (externalTmul_add hpq 0 0 b))
      · obtain rfl : b = 0 :=
          congrArg (fun φ : L.X q ⟶ L.X q => φ.val.app (op U) b) (hq.eq_of_src (𝟙 _) 0)
        exact left_eq_add.1 ((congrArg (externalTmul K L hpq a) (zero_add 0).symm).trans
          (externalTmul_add' hpq a 0 0))
  exact congrArg (fun φ : (externalSections K L U).X n ⟶ (externalSections K L U).X n => φ z) e

theorem externalSections_d_tmul {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (externalSections K L U).d n (n + 1) (externalTmul K L h a b) =
      externalTmul K L (show p + 1 + q = n + 1 by omega) ((K.d p (p + 1)).val.app (op U) a) b +
      (p.negOnePow : ℤ) • externalTmul K L (show p + (q + 1) = n + 1 by omega) a
        ((L.d q (q + 1)).val.app (op U) b) := by
  have h₁ : p + 1 + q = n + 1 := by omega
  have h₂ : p + (q + 1) = n + 1 := by omega
  have e : ιTensorObj (linearComplex K U) (linearComplex L U) p q n h ≫
      (externalSections K L U).d n (n + 1) =
      ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ •
        (((MonoidalCategory.curriedTensor (ModuleCat.{u} k)).map
          ((linearComplex K U).d p (p + 1))).app ((linearComplex L U).X q) ≫
            ιTensorObj _ _ (p + 1) q (n + 1) h₁) +
      ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ •
        (((MonoidalCategory.curriedTensor (ModuleCat.{u} k)).obj ((linearComplex K U).X p)).map
          ((linearComplex L U).d q (q + 1)) ≫ ιTensorObj _ _ p (q + 1) (n + 1) h₂) := by
    rw [← mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q _ h₁,
      ← mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ h₂,
      ← mapBifunctor.ι_D₁ _ _ _ _ n (n + 1) p q h, ← mapBifunctor.ι_D₂ _ _ _ _ n (n + 1) p q h,
      ← Preadditive.comp_add, ← mapBifunctor.d_eq]
  refine (congrArg (fun φ : _ ⟶ (externalSections K L U).X (n + 1) =>
    φ ((show (linearComplex K U).X p from a) ⊗ₜ[k]
      (show (linearComplex L U).X q from b))) e).trans ?_
  simp
  rfl

/-- The functions in degree zero, as a complex of D-modules. -/
abbrev functionsComplex (X : Over (Spec (CommRingCat.of k))) :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (structureModule X)

/-- The differential, on classes. -/
theorem d_class {U : Opens X.left} {n m : ℤ} (z : (externalSections K L U).X n) :
    (((externalTensor X).obj (K, L)).d n m).val.app (op U)
      (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj K L n)).app (op U) z) =
      ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj K L m)).app (op U) ((externalSections K L U).d n m z) :=
  (congrArg (fun φ : externalObj K L n ⟶ _ => φ.app (op U) z)
    ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.naturality
      (externalD K L n m))).symm

end General

section Pairings

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The pair `P ⊗ Q` of two operators, as a section of `D_X ⊗_k D_X`. -/
def operatorPair {U : Opens X.left} (P Q : (differentialOperatorSheaf X).obj.obj (op U)) :
    (biOperatorSheaf X).obj.obj (op U) :=
  (toBiOperatorSheaf X).app (op U)
    ((show differentialOperatorsOn X U from P) ⊗ₜ[k] (show differentialOperatorsOn X U from Q))

/-- Pairings of the sections of two complexes of D-modules in degrees with sum `n`, with values in a
module over `D_X ⊗_k D_X`: biadditive maps which commute with restriction and with the operators in
each argument. -/
structure OperatorPairing
    (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (n : ℤ)
    (E : SheafOfModules.{u} (biOperatorSheaf X)) where
  /-- The value on a pair of sections. -/
  app (U : Opens X.left) (p q : ℤ) : p + q = n →
    ((K.X p).val.obj (op U) →+ (L.X q).val.obj (op U) →+ E.val.obj (op U))
  app_restrict {U V : Opens X.left} (i : V ⟶ U) {p q : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    app V p q h ((K.X p).val.map i.op a) ((L.X q).val.map i.op b) = E.val.map i.op (app U p q h a b)
  app_smul {U : Opens X.left} {p q : ℤ} (h : p + q = n)
    (P Q : (differentialOperatorSheaf X).obj.obj (op U)) (a : (K.X p).val.obj (op U))
    (b : (L.X q).val.obj (op U)) :
    app U p q h (P • a) (Q • b) = operatorPair P Q • app U p q h a b

/-- The constants in `D_X ⊗_k D_X`. -/
def pairConstant (U : (Opens X.left)ᵒᵖ) : k →+* (biOperatorSheaf X).obj.obj U :=
  ((toBiOperatorSheaf X).app U).hom.comp (algebraMap k (BiOperators X U.unop))

theorem map_pairConstant {U V : (Opens X.left)ᵒᵖ} (i : U ⟶ V) (c : k) :
    (biOperatorSheaf X).obj.map i (pairConstant U c) = pairConstant V c :=
  (ConcreteCategory.congr_hom ((toBiOperatorSheaf X).naturality i)
    (algebraMap k (BiOperators X U.unop) c)).symm.trans (congrArg ((toBiOperatorSheaf X).app V)
      ((restrictBiOperators X i.unop.le).commutes c))

theorem operatorPair_one_constant {U : Opens X.left} (c : k) :
    operatorPair 1 (constantOperator X (op U) c) = pairConstant (op U) c :=
  congrArg ((toBiOperatorSheaf X).app (op U)) (Algebra.TensorProduct.algebraMap_apply' (R := k)
    (A := differentialOperatorsOn X U) (B := differentialOperatorsOn X U) c).symm

theorem operatorPair_commutes {U : Opens X.left} (P Q : differentialOperatorsOn X U) (c : k) :
    operatorPair P Q * pairConstant (op U) c = pairConstant (op U) c * operatorPair P Q :=
  (map_mul ((toBiOperatorSheaf X).app (op U)).hom _ _).symm.trans
    ((congrArg ((toBiOperatorSheaf X).app (op U)).hom
      (Algebra.commutes (A := BiOperators X U) c (P ⊗ₜ[k] Q)).symm).trans
        (map_mul ((toBiOperatorSheaf X).app (op U)).hom _ _))

/-- The sections of a module over `D_X ⊗_k D_X` as a module over the constants. -/
@[implicit_reducible]
def pairScalars (E : SheafOfModules.{u} (biOperatorSheaf X)) (U : (Opens X.left)ᵒᵖ) :
    Module k (E.val.obj U) :=
  Module.compHom (E.val.obj U) (pairConstant U)

attribute [local instance] pairScalars

/-- Restriction of sections, linearly over the constants. -/
def pairRestrict (E : SheafOfModules.{u} (biOperatorSheaf X)) {U V : (Opens X.left)ᵒᵖ}
    (i : U ⟶ V) : ModuleCat.of k (E.val.obj U) ⟶ ModuleCat.of k (E.val.obj V) :=
  ModuleCat.ofHom
    { toFun := fun v : E.val.obj U => (E.val.map i v : E.val.obj V)
      map_add' := map_add (E.val.map i).hom
      map_smul' := fun c (v : E.val.obj U) => (E.val.map_smul i (pairConstant U c) v).trans
        (congrArg (fun s : (biOperatorSheaf X).obj.obj V => s • (E.val.map i v : E.val.obj V))
          (map_pairConstant i c)) }

/-- The action of a pair of operators, linearly over the constants. -/
def pairAct (E : SheafOfModules.{u} (biOperatorSheaf X)) {U : Opens X.left}
    (P Q : differentialOperatorsOn X U) :
    ModuleCat.of k (E.val.obj (op U)) ⟶ ModuleCat.of k (E.val.obj (op U)) :=
  ModuleCat.ofHom
    { toFun := fun v : E.val.obj (op U) => operatorPair P Q • v
      map_add' := fun v w => smul_add _ v w
      map_smul' := fun c (v : E.val.obj (op U)) =>
        (mul_smul (operatorPair P Q) (pairConstant (op U) c) v).symm.trans
          ((congrArg (fun r : (biOperatorSheaf X).obj.obj (op U) => r • v)
            (operatorPair_commutes P Q c)).trans
              (mul_smul (pairConstant (op U) c) (operatorPair P Q) v)) }

variable {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ} {n : ℤ}
  {E : SheafOfModules.{u} (biOperatorSheaf X)}

theorem externalAction_algebraMap {U : Opens X.left} (c : k) (z : (externalSections K L U).X n) :
    externalAction K L U n (algebraMap k (BiOperators X U) c) z = c • z := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  exact congrArg (fun f : Module.End k ((externalSections K L U).X n) => c • f z)
    (externalActionHom K L U n).map_one

/-- The map of sections under a map of presheaves of modules, linearly over the constants. -/
def sectionsOfHom (g : externalObj K L n ⟶
    (PresheafOfModules.restrictScalars (toBiOperatorSheaf X)).obj E.val) (U : (Opens X.left)ᵒᵖ) :
    (externalSections K L U.unop).X n ⟶ ModuleCat.of k (E.val.obj U) :=
  ModuleCat.ofHom
    { toFun := fun z : (externalSections K L U.unop).X n => (g.app U z : E.val.obj U)
      map_add' := map_add (g.app U).hom
      map_smul' := fun c z => (congrArg (g.app U) (externalAction_algebraMap c z).symm).trans
        ((g.app U).hom.map_smul (algebraMap k (BiOperators X U.unop) c) z) }

namespace OperatorPairing

variable (β : OperatorPairing K L n E)

/-- A pairing as a bilinear map over the constants. -/
def linear (U : Opens X.left) {p q : ℤ} (h : p + q = n) :
    (linearSections X U).obj (K.X p) →ₗ[k] (linearSections X U).obj (L.X q) →ₗ[k]
      E.val.obj (op U) :=
  LinearMap.mk₂ k (fun (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) =>
      β.app U p q h a b)
    (fun a a' b => congrArg (fun f => f b) (map_add (β.app U p q h) a a'))
    (fun c (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) =>
      (congrArg (β.app U p q h (constantOperator X (op U) c • a))
        (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) b)).symm.trans
          (β.app_smul h (constantOperator X (op U) c) 1 a b))
    (fun a b b' => map_add (β.app U p q h a) b b')
    (fun c (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) =>
      (congrArg (fun a => β.app U p q h a (constantOperator X (op U) c • b))
        (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) a)).symm.trans
          ((β.app_smul h 1 (constantOperator X (op U) c) a b).trans
            (congrArg (fun r : (biOperatorSheaf X).obj.obj (op U) => r • β.app U p q h a b)
              (operatorPair_one_constant c))))

/-- The induced map on the tensor product of the sections. -/
def onSections (U : Opens X.left) :
    (externalSections K L U).X n ⟶ ModuleCat.of k (E.val.obj (op U)) :=
  mapBifunctorDesc fun _ _ h => ModuleCat.ofHom (TensorProduct.lift (β.linear U h))

theorem onSections_tmul {U : Opens X.left} {p q : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    β.onSections U (externalTmul K L h a b) = β.app U p q h a b :=
  (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_mapBifunctorDesc
    (K₁ := linearComplex K U) (K₂ := linearComplex L U)
    (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ)
    (fun _ _ h => ModuleCat.ofHom (TensorProduct.lift (β.linear U h))) p q h))
    ((show (linearComplex K U).X p from a) ⊗ₜ[k] (show (linearComplex L U).X q from b))).trans
      (TensorProduct.lift.tmul _ _)

theorem onSections_action {U : Opens X.left} (e : BiOperators X U)
    (z : (externalSections K L U).X n) :
    β.onSections U (externalAction K L U n e z) =
      (show (biOperatorSheaf X).obj.obj (op U) from (toBiOperatorSheaf X).app (op U) e) •
        (show E.val.obj (op U) from β.onSections U z) := by
  induction e using TensorProduct.induction_on generalizing z with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero]
    exact ((congrArg (fun r : (biOperatorSheaf X).obj.obj (op U) =>
      r • (show E.val.obj (op U) from β.onSections U z))
        (map_zero ((toBiOperatorSheaf X).app (op U)).hom)).trans (zero_smul _ _)).symm
  | add e e' h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, h₁, h₂]
    exact ((congrArg (fun r : (biOperatorSheaf X).obj.obj (op U) =>
      r • (show E.val.obj (op U) from β.onSections U z))
        (map_add ((toBiOperatorSheaf X).app (op U)).hom e e')).trans (add_smul _ _ _)).symm
  | tmul P Q =>
    rw [externalAction_tmul]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalPair P Q).f n ≫ β.onSections U) (g := β.onSections U ≫ pairAct E P Q)
      fun p q h a b => (congrArg (β.onSections U) (externalPair_tmul P Q h a b)).trans
        ((β.onSections_tmul h _ _).trans ((β.app_smul h P Q a b).trans
          (congrArg (operatorPair P Q • ·) (β.onSections_tmul h a b).symm))))) z

/-- The induced map of presheaves of modules. -/
def onPresheaves : externalObj K L n ⟶
    (PresheafOfModules.restrictScalars (toBiOperatorSheaf X)).obj E.val :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (β.onSections U.unop).hom.toAddMonoidHom
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
          (f := (externalRestrict K L i.unop.le).f n ≫ β.onSections V.unop)
          (g := β.onSections U.unop ≫ pairRestrict E i) fun _ _ h a b =>
            (congrArg (β.onSections V.unop) (externalRestrict_tmul i.unop.le h a b)).trans
              ((β.onSections_tmul h _ _).trans ((β.app_restrict i.unop h a b).trans
                (congrArg (E.val.map i) (β.onSections_tmul h a b).symm))))) z) }
    fun _ e z => β.onSections_action e z

/-- Maps out of the tensor product over `k` are pairings of sections which respect the operators in
each argument. -/
theorem existsUnique_hom :
    ∃! g : ((externalTensor X).obj (K, L)).X n ⟶ E, ∀ (U : Opens X.left) (p q : ℤ) (h : p + q = n)
      (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)),
      g.val.app (op U) (tensorClass K L h a b) = β.app U p q h a b := by
  let e : (((externalTensor X).obj (K, L)).X n ⟶ E) ≃ (externalObj K L n ⟶
      (PresheafOfModules.restrictScalars (toBiOperatorSheaf X)).obj E.val) :=
    (PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).homEquiv
      (externalObj K L n) E
  refine ⟨e.symm β.onPresheaves, fun U p q h a b => ?_, fun g hg => e.injective ?_⟩
  · change (e (e.symm β.onPresheaves)).app (op U) (externalTmul K L h a b) = _
    rw [e.apply_symm_apply]
    exact β.onSections_tmul h a b
  · rw [e.apply_symm_apply]
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := sectionsOfHom (e g) U) (g := β.onSections U.unop) fun p q h a b =>
        (hg U.unop p q h a b).trans (β.onSections_tmul h a b).symm)) z

end OperatorPairing

end Pairings

section Sheaves

open MonoidalCategory

attribute [local instance] pairScalars Sheaf.monoidalCategory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A D-module as a presheaf of modules over the constants. -/
def constantsPresheaf (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj U := (linearSections X U.unop).obj M
  map i := (linearRestrict i.unop.le).app M
  map_id U := by
    ext s
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.val.presheaf.map_id U)) s
  map_comp i j := by
    ext s
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.val.presheaf.map_comp i j)) s

/-- A D-module as a sheaf of modules over the constants. -/
def constantsSheaf (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} k) :=
  ⟨constantsPresheaf M, Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}) M.isSheaf⟩

/-- A module over `D_X ⊗_k D_X` as a presheaf of modules over the constants. -/
def pairConstantsPresheaf (E : SheafOfModules.{u} (biOperatorSheaf X)) :
    (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (E.val.obj U)
  map i := pairRestrict E i
  map_id U := by
    ext s
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (E.val.presheaf.map_id U)) s
  map_comp i j := by
    ext s
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (E.val.presheaf.map_comp i j)) s

/-- A module over `D_X ⊗_k D_X` as a sheaf of modules over the constants. -/
def pairConstantsSheaf (E : SheafOfModules.{u} (biOperatorSheaf X)) :
    Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} k) :=
  ⟨pairConstantsPresheaf E, Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}) E.isSheaf⟩

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (n : ℤ)

/-- The tensor products of sections as a presheaf of modules over the constants. -/
def externalLinear : (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj U := (externalSections K L U.unop).X n
  map i := (externalRestrict K L i.unop.le).f n
  map_id U := externalRestrict_self U.unop n
  map_comp i j := (externalRestrict_trans i.unop.le j.unop.le n).symm

/-- The map from the tensor products of sections to the sheaf. -/
def externalLinearUnit : externalLinear K L n ⟶
    pairConstantsPresheaf (((externalTensor X).obj (K, L)).X n) where
  app U := sectionsOfHom ((PresheafOfModules.sheafificationAdjunction
    (toBiOperatorSheaf X)).unit.app (externalObj K L n)) U
  naturality U V i := by
    ext z
    exact ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology X.left)
      (externalPresheaf K L n)).naturality i) z

theorem W_externalLinearUnit :
    (Opens.grothendieckTopology X.left).W (externalLinearUnit K L n) := by
  have h₁ : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left)
      (externalLinearUnit K L n) := ⟨fun {U} x y h => Presheaf.equalizerSieve_mem
        (Opens.grothendieckTopology X.left)
        (toSheafify (Opens.grothendieckTopology X.left) (externalPresheaf K L n)) x y h⟩
  have h₂ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left)
      (externalLinearUnit K L n) := ⟨fun {U} s => Presheaf.imageSieve_mem
        (Opens.grothendieckTopology X.left)
        (toSheafify (Opens.grothendieckTopology X.left) (externalPresheaf K L n)) s⟩
  exact GrothendieckTopology.W_of_isLocallyBijective _ (externalLinearUnit K L n)

/-- The degrees with sum `n`. -/
abbrev DegreePair (n : ℤ) : Type := {i : ℤ × ℤ // i.1 + i.2 = n}

/-- The tensor products of the sections in two degrees. -/
abbrev degreeProduct (i : DegreePair n) : (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k :=
  constantsPresheaf (K.X i.1.1) ⊗ constantsPresheaf (L.X i.1.2)

/-- The inclusions of the summands. -/
def externalCofan : Cofan (degreeProduct K L n) :=
  Cofan.mk (externalLinear K L n) fun i =>
    { app := fun U => ιTensorObj (linearComplex K U.unop) (linearComplex L U.unop) i.1.1 i.1.2 n i.2
      naturality := fun _ _ j => ModuleCat.hom_ext (TensorProduct.ext' fun a b =>
        (externalRestrict_tmul (K := K) (L := L) j.unop.le i.2 a b).symm) }

/-- The map out of the tensor products of sections given by maps on the summands. -/
abbrev externalDesc (s : Cofan (degreeProduct K L n)) (U : (Opens X.left)ᵒᵖ) :
    (externalSections K L U.unop).X n ⟶ s.pt.obj U :=
  mapBifunctorDesc (K₁ := linearComplex K U.unop) (K₂ := linearComplex L U.unop)
    (F := curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ)
    fun p q h => (s.inj ⟨(p, q), h⟩).app U

theorem externalDesc_tmul (s : Cofan (degreeProduct K L n)) (U : (Opens X.left)ᵒᵖ) {p q : ℤ}
    (h : p + q = n) (a : (K.X p).val.obj U) (b : (L.X q).val.obj U) :
    externalDesc K L n s U (externalTmul K L h a b) =
      (s.inj ⟨(p, q), h⟩).app U ((show (linearSections X U.unop).obj (K.X p) from a) ⊗ₜ[k]
        (show (linearSections X U.unop).obj (L.X q) from b)) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_mapBifunctorDesc
    (K₁ := linearComplex K U.unop) (K₂ := linearComplex L U.unop)
    (F := curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ)
    (fun p q h => (s.inj ⟨(p, q), h⟩).app U) p q h)) _

/-- The tensor products of sections are the direct sum over the degrees. -/
def isColimitExternalCofan : IsColimit (externalCofan K L n) :=
  Cofan.IsColimit.mk _ (fun s =>
      { app := externalDesc K L n s
        naturality := fun U V j => externalSections_ext fun p q h a b =>
          (congrArg (externalDesc K L n s V) (externalRestrict_tmul j.unop.le h a b)).trans
            ((externalDesc_tmul K L n s V h _ _).trans ((ConcreteCategory.congr_hom
              ((s.inj ⟨(p, q), h⟩).naturality j)
                ((show (linearSections X U.unop).obj (K.X p) from a) ⊗ₜ[k]
                  (show (linearSections X U.unop).obj (L.X q) from b))).trans
                (congrArg (s.pt.map j) (externalDesc_tmul K L n s U h a b).symm))) })
    (fun s i => by
      ext U : 2
      exact ModuleCat.hom_ext (TensorProduct.ext' fun a b => externalDesc_tmul K L n s U i.2 a b))
    (fun s m hm => by
      ext U : 2
      exact externalSections_ext fun p q h a b =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨(p, q), h⟩) U)
          ((show (linearSections X U.unop).obj (K.X p) from a) ⊗ₜ[k]
            (show (linearSections X U.unop).obj (L.X q) from b))).trans
          (externalDesc_tmul K L n s U h a b).symm)

theorem hasColimitsOfShape_degreePair : HasColimitsOfShape (Discrete (DegreePair n))
    (Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} k)) :=
  Sheaf.instHasColimitsOfShape

attribute [local instance] hasColimitsOfShape_degreePair

/-- As a sheaf of modules over the constants the product is, in degree `n`, the direct sum over
`p + q = n` of Mathlib's tensor products of the sheaves of `k`-modules in degrees `p` and `q`. -/
theorem nonempty_sigma_tensor_iso :
    Nonempty (pairConstantsSheaf (((externalTensor X).obj (K, L)).X n) ≅
      ∐ fun i : DegreePair n => constantsSheaf (K.X i.1.1) ⊗ constantsSheaf (L.X i.1.2)) := by
  let J := Opens.grothendieckTopology X.left
  have := (J.W_iff _).1 (W_externalLinearUnit K L n)
  exact ⟨sheafificationIso (pairConstantsSheaf (((externalTensor X).obj (K, L)).X n)) ≪≫
    (asIso ((presheafToSheaf J (ModuleCat.{u} k)).map (externalLinearUnit K L n))).symm ≪≫
    (presheafToSheaf J (ModuleCat.{u} k)).mapIso
      ((isColimitExternalCofan K L n).coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫
    PreservesCoproduct.iso _ _ ≪≫ Sigma.mapIso fun i =>
      (Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{u} k)) _ _).symm ≪≫
        ((sheafificationIso (constantsSheaf (K.X i.1.1))).symm ⊗ᵢ
          (sheafificationIso (constantsSheaf (L.X i.1.2))).symm)⟩

end Sheaves

section Functions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A function as a section in degree zero. -/
def zeroSection {U : X.left.Opens} (s : Γ(X.left, U)) :
    ((functionsComplex X).X 0).val.obj (op U) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule X)).inv.val.app (op U) s

/-- Degree zero of the functions is the functions. -/
def degreeZero (p : ℤ) : (functionsComplex X).X p ⟶ structureModule X :=
  if h : p = 0 then (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 _ p h).hom else 0

/-- The functions as a module over the constants. -/
def functionsLinear (U : X.left.Opens) :
    (linearSections X U).obj (structureModule X) →ₗ[k] Γ(X.left, U) where
  toFun s := s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem degreeZero_zeroSection {U : X.left.Opens} (s : Γ(X.left, U)) :
    (degreeZero X 0).val.app (op U) (zeroSection X s) = s := by
  rw [degreeZero, dif_pos rfl]
  exact congrArg (fun φ : structureModule X ⟶ structureModule X =>
    φ.val.app (op U) s) (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv_hom_id

theorem smul_zeroSection {U : X.left.Opens} (P : (differentialOperatorSheaf X).obj.obj (op U))
    (s : Γ(X.left, U)) :
    P • zeroSection X s =
      zeroSection X ((show differentialOperatorsOn X U from P).1 ⟨U, le_rfl⟩ s) :=
  (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule X)).inv.val.app
    (op U)).hom.map_smul P s).symm

/-- The functions as sections in degree zero, linearly over the constants. -/
def zeroLinear (U : X.left.Opens) :
    Γ(X.left, U) →ₗ[k] (linearComplex (functionsComplex X) U).X 0 where
  toFun s := zeroSection X s
  map_add' := map_add ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (structureModule X)).inv.val.app (op U)).hom
  map_smul' c s := (smul_zeroSection X (constantOperator X (op U) c) s).symm

/-- The sections of the product of the functions with themselves as tensors of functions. -/
def twoVariables (U : X.left.Opens) :
    (externalSections (functionsComplex X) (functionsComplex X) U).X 0 ⟶
      ModuleCat.of k (Γ(X.left, U) ⊗[k] Γ(X.left, U)) :=
  mapBifunctorDesc fun p q _ => ModuleCat.ofHom (TensorProduct.map
    (functionsLinear X U ∘ₗ ((linearSections X U).map (degreeZero X p)).hom)
    (functionsLinear X U ∘ₗ ((linearSections X U).map (degreeZero X q)).hom))

theorem twoVariables_tmul (U : X.left.Opens) {p q : ℤ} (h : p + q = 0)
    (a : ((functionsComplex X).X p).val.obj (op U))
    (b : ((functionsComplex X).X q).val.obj (op U)) :
    twoVariables X U (externalTmul _ _ h a b) =
      (show Γ(X.left, U) from (degreeZero X p).val.app (op U) a) ⊗ₜ[k]
        (show Γ(X.left, U) from (degreeZero X q).val.app (op U) b) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_mapBifunctorDesc
    (K₁ := linearComplex (functionsComplex X) U) (K₂ := linearComplex (functionsComplex X) U)
    (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ) _ p q h))
    ((show (linearComplex (functionsComplex X) U).X p from a) ⊗ₜ[k]
      (show (linearComplex (functionsComplex X) U).X q from b))

theorem twoVariables_restrict {U V : X.left.Opens} (h : V ≤ U)
    (z : (externalSections (functionsComplex X) (functionsComplex X) U).X 0) :
    twoVariables X V ((externalRestrict _ _ h).f 0 z) =
      TensorProduct.map (restrictSections X h).toLinearMap (restrictSections X h).toLinearMap
        (twoVariables X U z) := by
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := (externalRestrict _ _ h).f 0 ≫ twoVariables X V)
    (g := twoVariables X U ≫ ModuleCat.ofHom (TensorProduct.map
      (restrictSections X h).toLinearMap (restrictSections X h).toLinearMap))
    fun p q hpq a b => ?_)) z
  refine (congrArg (twoVariables X V) (externalRestrict_tmul h hpq a b)).trans ?_
  refine (twoVariables_tmul X V hpq _ _).trans (Eq.trans ?_ (congrArg (TensorProduct.map
    (restrictSections X h).toLinearMap (restrictSections X h).toLinearMap)
      (twoVariables_tmul X U hpq a b)).symm)
  exact congrArg₂ (· ⊗ₜ[k] ·)
    (PresheafOfModules.naturality_apply (degreeZero X p).val (homOfLE h).op a)
    (PresheafOfModules.naturality_apply (degreeZero X q).val (homOfLE h).op b)

/-- On an integral scheme the tensors of functions embed. -/
theorem twoVariables_eq_of_class_eq [IsIntegral X.left] {U : X.left.Opens} [Nonempty U]
    (z w : (externalSections (functionsComplex X) (functionsComplex X) U).X 0)
    (h : ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj (functionsComplex X) (functionsComplex X) 0)).app (op U) z =
      ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj (functionsComplex X) (functionsComplex X) 0)).app (op U) w) :
    twoVariables X U z = twoVariables X U w := by
  obtain ⟨x, hx⟩ := (inferInstance : Nonempty U)
  obtain ⟨V, i, hV, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left)
      (externalPresheaf (functionsComplex X) (functionsComplex X) 0)) (X := op U) z w h x hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hi : Function.Injective (restrictSections X i.le).toLinearMap :=
    map_injective_of_isIntegral X.left i
  refine TensorProduct.map_injective_of_flat_flat _ _ hi hi ?_
  exact (twoVariables_restrict X i.le z).symm.trans ((congrArg (twoVariables X V) hV).trans
    (twoVariables_restrict X i.le w))

/-- The functions in two variables as sections of the product of the functions with themselves. -/
def functionsTensor (U : X.left.Opens) : Γ(X.left, U) ⊗[k] Γ(X.left, U) →+
    (((externalTensor X).obj (functionsComplex X, functionsComplex X)).X 0).val.obj (op U) :=
  (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (externalObj (functionsComplex X) (functionsComplex X) 0)).app (op U)).hom.toAddMonoidHom.comp
  ((ιTensorObj (linearComplex (functionsComplex X) U) (linearComplex (functionsComplex X) U)
    0 0 0 (zero_add 0)).hom ∘ₗ TensorProduct.map (zeroLinear X U) (zeroLinear X U)).toAddMonoidHom

theorem functionsTensor_tmul {U : X.left.Opens} (f g : Γ(X.left, U)) :
    functionsTensor X U (f ⊗ₜ g) = tensorClass (functionsComplex X) (functionsComplex X)
      (zero_add 0) (zeroSection X f) (zeroSection X g) :=
  rfl

theorem twoVariables_zeroSection {U : X.left.Opens} (z : Γ(X.left, U) ⊗[k] Γ(X.left, U)) :
    twoVariables X U ((ιTensorObj (linearComplex (functionsComplex X) U)
      (linearComplex (functionsComplex X) U) 0 0 0 (zero_add 0)).hom
        (TensorProduct.map (zeroLinear X U) (zeroLinear X U) z)) = z := by
  refine LinearMap.congr_fun (f := (twoVariables X U).hom ∘ₗ (ιTensorObj
    (linearComplex (functionsComplex X) U) (linearComplex (functionsComplex X) U) 0 0 0
      (zero_add 0)).hom ∘ₗ TensorProduct.map (zeroLinear X U) (zeroLinear X U))
        (g := LinearMap.id) (TensorProduct.ext' fun f g => ?_) z
  exact (twoVariables_tmul X U (zero_add 0) _ _).trans
    (congrArg₂ (· ⊗ₜ[k] ·) (degreeZero_zeroSection X f) (degreeZero_zeroSection X g))

theorem functionsTensor_injective [IsIntegral X.left] {U : X.left.Opens} [Nonempty U] :
    Function.Injective (functionsTensor X U) := fun z w h =>
  (twoVariables_zeroSection X z).symm.trans ((twoVariables_eq_of_class_eq X _ _ h).trans
    (twoVariables_zeroSection X w))

/-- The product of the functions with themselves contains the functions in two variables, and a pair
of operators acts on them by one operator in each variable. -/
theorem exists_functions [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] :
    ∃ φ : Γ(X.left, U) ⊗[k] Γ(X.left, U) →+
        (((externalTensor X).obj (functionsComplex X, functionsComplex X)).X 0).val.obj (op U),
      Function.Injective φ ∧ ∀ (P Q : differentialOperatorsOn X U) (f g : Γ(X.left, U)),
        operatorPair P Q • φ (f ⊗ₜ g) = φ (P.1 ⟨U, le_rfl⟩ f ⊗ₜ Q.1 ⟨U, le_rfl⟩ g) :=
  ⟨functionsTensor X U, functionsTensor_injective X, fun P Q f g =>
    (smul_tensorClass (zero_add 0) _ _ P Q).trans (congrArg₂ (tensorClass _ _ (zero_add 0))
      (smul_zeroSection X P f) (smul_zeroSection X Q g))⟩

end Functions

/-- The affine line. -/
abbrev affineLine (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) := specOver k k[X]

/-- The operator `d/dx` on the affine line. -/
abbrev lineDerivative (k : Type u) [Field k] : differentialOperatorsOn (affineLine k) ⊤ :=
  derivationOperator (derivative' (R := k))

/-- On the affine line the product of the functions with themselves contains the polynomials in two
variables, and `d/dx ⊗ 1` and `1 ⊗ d/dx` act on them as the two partial derivatives. -/
theorem exists_polynomials (k : Type u) [Field k] :
    ∃ φ : k[X] ⊗[k] k[X] →+ (((externalTensor (affineLine k)).obj
        (functionsComplex (affineLine k), functionsComplex (affineLine k))).X 0).val.obj (op ⊤),
      Function.Injective φ ∧ ∀ f g : k[X],
        operatorPair (lineDerivative k) 1 • φ (f ⊗ₜ g) = φ (derivative f ⊗ₜ g) ∧
          operatorPair 1 (lineDerivative k) • φ (f ⊗ₜ g) = φ (f ⊗ₜ derivative g) := by
  let σ := functionsOnSpec k k[X]
  have : IsIntegral (affineLine k).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of k[X])))
  have : Nonempty (⊤ : (affineLine k).left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  obtain ⟨φ, hφ, h⟩ := exists_functions (affineLine k) ⊤
  refine ⟨φ.comp (TensorProduct.map σ.toLinearMap σ.toLinearMap).toAddMonoidHom,
    hφ.comp (TensorProduct.map_injective_of_flat_flat _ _ σ.injective σ.injective),
    fun f g => ⟨(h _ _ _ _).trans ?_, (h _ _ _ _).trans ?_⟩⟩
  · exact congrArg (fun a => φ (a ⊗ₜ σ g)) (derivationOperator_apply _ f)
  · exact congrArg (fun a => φ (σ f ⊗ₜ a)) (derivationOperator_apply _ g)

section Laws

/-- The tensor product with zero on the right is zero. -/
theorem isZero_externalTensor_right : ∀ (k : Type) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : CochainComplex (SheafOfModules.{0} (differentialOperatorSheaf X)) ℤ),
    IsZero L → IsZero ((externalTensor X).obj (K, L)) := by
  intro k _ X K L hL
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n => ?_)
  exact (isZero_of_pairs_zero fun p q _ => Or.inr
    ((HomologicalComplex.eval _ _ q).map_isZero hL)).eq_of_src _ _

/-- The tensor product with zero on the left is zero. -/
theorem isZero_externalTensor_left : ∀ (k : Type) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : CochainComplex (SheafOfModules.{0} (differentialOperatorSheaf X)) ℤ),
    IsZero K → IsZero ((externalTensor X).obj (K, L)) := by
  intro k _ X K L hK
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n => ?_)
  exact (isZero_of_pairs_zero fun p q _ => Or.inl
    ((HomologicalComplex.eval _ _ p).map_isZero hK)).eq_of_src _ _

/-- Degrees add: modules in degrees `p` and `q` give nothing outside degree `p + q`. -/
theorem isZero_externalTensor_degree : ∀ (k : Type) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (M N : SheafOfModules.{0} (differentialOperatorSheaf X)) (p q n : ℤ), p + q ≠ n →
    IsZero (((externalTensor X).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj M,
      (HomologicalComplex.single _ (ComplexShape.up ℤ) q).obj N)).X n) := by
  intro k _ X M N p q n hn
  refine isZero_of_pairs_zero fun i j hij => ?_
  by_cases hi : i = p
  · exact Or.inr (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))
  · exact Or.inl (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

/-- A pair of operators acts on `a ⊗ b` by the first on `a` and by the second on `b`. -/
theorem pair_smul_class : ∀ (k : Type) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : CochainComplex (SheafOfModules.{0} (differentialOperatorSheaf X)) ℤ) (U : Opens X.left)
    (p q n : ℤ) (h : p + q = n) (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U))
    (P Q : (differentialOperatorSheaf X).obj.obj (op U)),
    (show (biOperatorSheaf X).obj.obj (op U) from (toBiOperatorSheaf X).app (op U)
        ((show differentialOperatorsOn X U from P) ⊗ₜ[k]
          (show differentialOperatorsOn X U from Q))) •
      (show (((externalTensor X).obj (K, L)).X n).val.obj (op U) from
        ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
          (externalObj K L n)).app (op U) (externalTmul K L h a b)) =
      ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj K L n)).app (op U) (externalTmul K L h (P • a) (Q • b)) := by
  intro k _ X K L U p q n h a b P Q
  exact smul_tensorClass h a b P Q

/-- The differential is `d (a ⊗ b) = d a ⊗ b + (-1) ^ p • a ⊗ d b` for `a` in degree `p`. -/
theorem differential_class : ∀ (k : Type) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : CochainComplex (SheafOfModules.{0} (differentialOperatorSheaf X)) ℤ) (U : Opens X.left)
    (p q n p' q' m : ℤ) (h : p + q = n) (h₁ : p' + q = m) (h₂ : p + q' = m), n + 1 = m →
    ∀ (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)),
    (((externalTensor X).obj (K, L)).d n m).val.app (op U)
      (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj K L n)).app (op U) (externalTmul K L h a b)) =
      ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (externalObj K L m)).app (op U)
          (externalTmul K L h₁ ((K.d p p').val.app (op U) a) b +
            (p.negOnePow : ℤ) • externalTmul K L h₂ a ((L.d q q').val.app (op U) b)) := by
  rintro k _ X K L U p q n p' q' _ h h₁ h₂ rfl a b
  obtain rfl : p' = p + 1 := by omega
  obtain rfl : q' = q + 1 := by omega
  exact (d_class (externalTmul K L h a b)).trans (congrArg
    (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
      (externalObj K L (n + 1))).app (op U)) (externalSections_d_tmul h a b))

/-- Maps act factor by factor. -/
theorem map_class {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {K K' L L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (φ : K ⟶ K') (ψ : L ⟶ L') {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (((externalTensor X).map (show (K, L) ⟶ (K', L') from (φ, ψ))).f n).val.app (op U)
        (tensorClass K L h a b) =
      tensorClass K' L' h ((φ.f p).val.app (op U) a) ((ψ.f q).val.app (op U) b) := by
  refine (congrArg (fun η : externalObj K L n ⟶ _ => η.app (op U) (externalTmul K L h a b))
    ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.naturality
      (externalMapObj φ ψ n))).symm.trans ?_
  exact congrArg (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (externalObj K' L' n)).app (op U)) (externalMapSections_tmul φ ψ h a b)

/-- Over a field the product is exact in each factor: it keeps quasi-isomorphisms. -/
theorem quasiIso_map {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {K K' L L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (φ : K ⟶ K') (ψ : L ⟶ L') [QuasiIso φ] [QuasiIso ψ] :
    QuasiIso ((externalTensor X).map (show (K, L) ⟶ (K', L') from (φ, ψ))) :=
  quasiIso_externalTensor_map φ ψ

attribute [local instance] LanglandsSatake.smooth_prod in
/-- The external product of two D-modules along the diagonal is their product over the constants,
tensored with the bidifferential operators. -/
theorem nonempty_diagonal_externalProduct_iso {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (transferPullback (diag X) (((LanglandsSatake.externalProduct X X).obj M).obj N) ≅
      (bidifferentialBimodule X).sheafTensorOnSheaves.obj (((externalTensor X).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M,
          (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).X 0)) :=
  let ⟨θ, _⟩ := SatakeTheory.exists_diagonalPullbackIso M N
  ⟨θ⟩

/-- The external product on `X × Y` is the product over the constants, on `X × Y`, of the inverse
images of the two modules along the projections, tensored with the bidifferential operators. -/
theorem nonempty_externalProduct_iso {k : Type u} [Field k] (X Y : Over (Spec (CommRingCat.of k)))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty (((LanglandsSatake.externalProduct X Y).obj M).obj N ≅
      (bidifferentialBimodule (X ⨯ Y)).sheafTensorOnSheaves.obj (((externalTensor (X ⨯ Y)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
            (transferPullback (prod.fst : X ⨯ Y ⟶ X) M),
          (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
            (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N))).X 0)) :=
  ⟨eqToIso (LanglandsSatake.externalProduct_obj_obj X Y M N)⟩

end Laws

end
end ClassicalLanglands.ExternalTensorTests
