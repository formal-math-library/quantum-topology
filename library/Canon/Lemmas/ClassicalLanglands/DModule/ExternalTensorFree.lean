import Canon.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FreeModule

/-!
# The tensor product over the base of `D_X` with itself

For complexes supported in degree zero the tensor product over `k` is supported in degree zero,
and for `D_X` twice it is the free module of rank one over `D_X ⊗_k D_X`.

## Main results

* `ClassicalLanglands.nonempty_externalTensor_free`
* `ClassicalLanglands.isZero_externalTensor_of_isZero`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

namespace ClassicalLanglands

section Unit

variable {T : TopCat.{u}} {R₀ : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) α]

/-- Maps out of the sheaf of modules of the unit presheaf are maps out of the unit. -/
def sheafificationUnitHomEquiv (M : SheafOfModules.{u} R) :
    ((PresheafOfModules.sheafification α).obj (PresheafOfModules.unit R₀) ⟶ M) ≃
      (SheafOfModules.unit R ⟶ M) :=
  ((PresheafOfModules.sheafificationAdjunction α).homEquiv _ M).trans
    ((PresheafOfModules.unitHomEquiv _).trans M.unitHomEquiv.symm)

/-- The sheaf of modules of the unit presheaf is the unit. -/
theorem nonempty_sheafification_unit_iso :
    Nonempty ((PresheafOfModules.sheafification α).obj (PresheafOfModules.unit R₀) ≅
      SheafOfModules.unit R) :=
  ⟨Coyoneda.ext _ _ (fun {M} => sheafificationUnitHomEquiv α M)
    (fun {M} => (sheafificationUnitHomEquiv α M).symm)
    (fun f => Equiv.symm_apply_apply _ f) (fun f => Equiv.apply_symm_apply _ f)
    fun {M M'} f g => (sheafificationUnitHomEquiv α M').symm_apply_eq.2 <| by
      refine M'.unitHomEquiv.injective (Subtype.ext (funext fun U => Eq.symm ?_))
      refine (congrArg (fun s : M'.sections => s.1 U) (M'.unitHomEquiv.apply_symm_apply _)).trans ?_
      refine (congrArg (fun φ => φ.app U (1 : R₀.obj U))
        ((PresheafOfModules.sheafificationAdjunction α).homEquiv_naturality_right
          ((sheafificationUnitHomEquiv α M).symm f) g)).trans ?_
      exact congrArg (g.val.app U) (congrArg (fun s : M.sections => s.1 U)
        ((M.unitHomEquiv.symm_apply_eq).1
          ((sheafificationUnitHomEquiv α M).apply_symm_apply f)))⟩

end Unit

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

/-- A degree of the tensor product whose summands have a zero factor is zero. -/
theorem isZero_externalObj (n : ℤ) (h : ∀ p q, p + q = n → IsZero (K.X p) ∨ IsZero (L.X q)) :
    IsZero (externalObj K L n) := by
  refine (IsZero.iff_id_eq_zero _).2 (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun z => ?_))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := 𝟙 ((externalSections K L U.unop).X n)) (g := 0) fun p q hpq a b =>
      externalTmul_eq_zero hpq a b (h p q hpq))) z

/-- The tensor product with a zero complex is zero. -/
theorem isZero_externalTensor_of_isZero (hK : (∀ p, IsZero (K.X p)) ∨ ∀ q, IsZero (L.X q)) :
    IsZero ((externalTensor X).obj (K, L)) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n =>
    IsZero.eq_of_src ?_ _ _)
  exact (biModuleSheafify X).map_isZero
    (isZero_externalObj K L n fun p q _ => hK.imp (fun h => h p) (fun h => h q))

variable (X)

/-- `D_X` in degree zero. -/
abbrev operatorsComplex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  (HomologicalComplex.single (SheafOfModules.{u} (differentialOperatorSheaf X))
    (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit (differentialOperatorSheaf X))

/-- The sections of the single term of `D_X` are the operators. -/
def operatorsValue (U : Opens X.left) :
    (linearComplex (operatorsComplex X) U).X 0 ⟶ ModuleCat.of k (differentialOperatorsOn X U) :=
  (linearSections X U).map (singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit (differentialOperatorSheaf X))).hom ≫
  ModuleCat.ofHom
    (X := (linearSections X U).obj (SheafOfModules.unit (differentialOperatorSheaf X)))
    { toFun := fun P : differentialOperatorsOn X U => P
      map_add' := fun _ _ => rfl
      map_smul' := fun c (P : differentialOperatorsOn X U) => (Algebra.smul_def c P).symm }

/-- The operator `1` in degree zero. -/
def operatorsGenerator (U : Opens X.left) : ((operatorsComplex X).X 0).val.obj (op U) :=
  (singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit (differentialOperatorSheaf X))).inv.val.app (op U)
    (1 : differentialOperatorsOn X U)

theorem smul_operatorsGenerator {U : Opens X.left} (a : ((operatorsComplex X).X 0).val.obj (op U)) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from operatorsValue X U a) •
      operatorsGenerator X U = a := by
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit (differentialOperatorSheaf X))
  let r : (differentialOperatorSheaf X).obj.obj (op U) := e.hom.val.app (op U) a
  refine (map_smul (e.inv.val.app (op U)).hom r
    (1 : (differentialOperatorSheaf X).obj.obj (op U))).symm.trans ?_
  refine (congrArg (e.inv.val.app (op U)) (mul_one r)).trans ?_
  exact congrArg (fun g : _ ⟶ (operatorsComplex X).X 0 => g.val.app (op U) a) e.hom_inv_id

theorem operatorsValue_smul_generator {U : Opens X.left} (P : differentialOperatorsOn X U) :
    operatorsValue X U ((show (differentialOperatorSheaf X).obj.obj (op U) from P) •
      operatorsGenerator X U) = P := by
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit (differentialOperatorSheaf X))
  refine (congrArg (e.hom.val.app (op U)) (map_smul (e.inv.val.app (op U)).hom
    (show (differentialOperatorSheaf X).obj.obj (op U) from P)
    (1 : (differentialOperatorSheaf X).obj.obj (op U))).symm).trans ?_
  exact (congrArg (fun g : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ _ =>
    g.val.app (op U) (P * 1)) e.inv_hom_id).trans (mul_one P)

/-- The class of `1 ⊗ 1`. -/
abbrev externalGenerator (U : Opens X.left) :
    (externalSections (operatorsComplex X) (operatorsComplex X) U).X 0 :=
  externalTmul (operatorsComplex X) (operatorsComplex X) (add_zero 0)
    (operatorsGenerator X U) (operatorsGenerator X U)

theorem externalAction_generator {U : Opens X.left} (P Q : differentialOperatorsOn X U) :
    externalAction _ _ U 0 (P ⊗ₜ[k] Q) (externalGenerator X U) =
      externalTmul (operatorsComplex X) (operatorsComplex X) (add_zero 0)
        ((show (differentialOperatorSheaf X).obj.obj (op U) from P) • operatorsGenerator X U)
        ((show (differentialOperatorSheaf X).obj.obj (op U) from Q) • operatorsGenerator X U) :=
  (externalAction_tmul P Q _).trans (externalPair_tmul P Q _ _ _)

theorem bijective_externalAction_generator (U : Opens X.left) :
    Function.Bijective fun E : BiOperators X U =>
      externalAction _ _ U 0 E (externalGenerator X U) := by
  let f : BiOperators X U →ₗ[k] (externalSections (operatorsComplex X) (operatorsComplex X) U).X 0 :=
    (LinearMap.applyₗ (externalGenerator X U)).comp (externalAction _ _ U 0)
  let C := linearComplex (operatorsComplex X) U
  let F : ∀ p q : ℤ, ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (p, q) = (0 : ℤ) →
      (((MonoidalCategory.curriedTensor (ModuleCat.{u} k)).obj (C.X p)).obj (C.X q) ⟶
        ModuleCat.of k (BiOperators X U)) := fun p q _ =>
    if hp : p = 0 then if hq : q = 0 then
      ModuleCat.ofHom (TensorProduct.map (eqToHom (congrArg C.X hp) ≫ operatorsValue X U).hom
        (eqToHom (congrArg C.X hq) ≫ operatorsValue X U).hom) else 0 else 0
  let r : (externalSections (operatorsComplex X) (operatorsComplex X) U).X 0 ⟶
      ModuleCat.of k (BiOperators X U) :=
    mapBifunctorDesc (K₁ := C) (K₂ := C) (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k))
      (c := ComplexShape.up ℤ) F
  have hr : ∀ a b : ((operatorsComplex X).X 0).val.obj (op U),
      r (externalTmul _ _ (add_zero 0) a b) = operatorsValue X U a ⊗ₜ[k] operatorsValue X U b :=
    fun a b => by
      have e := ι_mapBifunctorDesc (K₁ := C) (K₂ := C)
        (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ)
        F (0 : ℤ) (0 : ℤ) (add_zero 0)
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e)
        ((show C.X 0 from a) ⊗ₜ[k] (show C.X 0 from b))
  have hl : ∀ E, r (f E) = E := fun E => by
    induction E using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add E E' h h' => rw [map_add, map_add, h, h']
    | tmul P Q =>
      refine (congrArg r (externalAction_generator X P Q)).trans ((hr _ _).trans ?_)
      rw [operatorsValue_smul_generator, operatorsValue_smul_generator]
  refine ⟨Function.LeftInverse.injective hl, fun z => ⟨r z, ?_⟩⟩
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := r ≫ ModuleCat.ofHom f) (g := 𝟙 _) fun p q h a b => ?_)) z
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = 0 := by omega
    refine (congrArg f (hr a b)).trans ((externalAction_generator X _ _).trans ?_)
    rw [smul_operatorsGenerator, smul_operatorsGenerator]
    rfl
  · have hz := externalTmul_eq_zero h a b (Or.inl (isZero_single_obj_X _ _ _ _ hp))
    refine (congrArg (r ≫ ModuleCat.ofHom f) hz).trans ((map_zero _).trans ?_)
    exact (congrArg (fun z => z) hz).symm

/-- The classes of `1 ⊗ 1` as a section. -/
def externalGeneratorSection :
    (externalObj (operatorsComplex X) (operatorsComplex X) 0).sections :=
  PresheafOfModules.sectionsMk (fun U => externalGenerator X U.unop) fun U V i => by
    refine (externalRestrict_tmul i.unop.le _ _ _).trans ?_
    have e : ((operatorsComplex X).X 0).val.map (homOfLE i.unop.le).op
        (operatorsGenerator X U.unop) = operatorsGenerator X V.unop :=
      (PresheafOfModules.naturality_apply (singleObjXSelf (ComplexShape.up ℤ) 0
          (SheafOfModules.unit (differentialOperatorSheaf X))).inv.val (homOfLE i.unop.le).op
          (1 : differentialOperatorsOn X U.unop)).symm.trans
        (congrArg _ (map_one ((differentialOperatorSheaf X).obj.map (homOfLE i.unop.le).op).hom))
    exact congrArg₂ (externalTmul _ _ (add_zero 0)) e e

/-- The degree zero term of the tensor product of `D_X` with itself is free of rank one. -/
theorem isIso_externalGenerator :
    IsIso ((PresheafOfModules.unitHomEquiv _).symm (externalGeneratorSection X)) := by
  let g := (PresheafOfModules.unitHomEquiv _).symm (externalGeneratorSection X)
  have h : ∀ U, Function.Bijective (g.app U) := fun U => bijective_externalAction_generator X U.unop
  have : ∀ U, IsIso (g.app U) := fun U => (ConcreteCategory.isIso_iff_bijective _).2 (h U)
  exact ⟨(PresheafOfModules.isoMk (fun U => asIso (g.app U)) fun _ _ i => g.naturality i).inv,
    (PresheafOfModules.isoMk (fun U => asIso (g.app U)) fun _ _ i => g.naturality i).hom_inv_id,
    (PresheafOfModules.isoMk (fun U => asIso (g.app U)) fun _ _ i => g.naturality i).inv_hom_id⟩

/-- The tensor product over `k` of `D_X` with itself is `D_X ⊗_k D_X` in degree zero. -/
theorem nonempty_externalTensor_free :
    Nonempty ((externalTensor X).obj (operatorsComplex X, operatorsComplex X) ≅
      (HomologicalComplex.single (SheafOfModules.{u} (biOperatorSheaf X)) (ComplexShape.up ℤ) 0).obj
        (RelativeBimodule.freeModule (biOperatorSheaf X))) := by
  have := isIso_externalGenerator X
  obtain ⟨e₁⟩ := nonempty_sheafification_unit_iso (toBiOperatorSheaf X)
  obtain ⟨e₂⟩ := nonempty_sheafification_unit_iso (𝟙 (biOperatorSheaf X).obj)
  let e : ((externalTensor X).obj (operatorsComplex X, operatorsComplex X)).X 0 ≅
      RelativeBimodule.freeModule (biOperatorSheaf X) :=
    (biModuleSheafify X).mapIso
      (asIso ((PresheafOfModules.unitHomEquiv _).symm (externalGeneratorSection X))).symm ≪≫
      e₁ ≪≫ e₂.symm
  have hz : ∀ n : ℤ, n ≠ 0 →
      IsZero (((externalTensor X).obj (operatorsComplex X, operatorsComplex X)).X n) := fun n hn =>
    (biModuleSheafify X).map_isZero (isZero_externalObj _ _ n fun p q h => by
      by_cases hp : p = 0
      · exact Or.inr (isZero_single_obj_X _ _ _ _ (by omega))
      · exact Or.inl (isZero_single_obj_X _ _ _ _ hp))
  let g : (externalTensor X).obj (operatorsComplex X, operatorsComplex X) ⟶
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (RelativeBimodule.freeModule (biOperatorSheaf X)) :=
    mkHomToSingle e.hom fun i hi => (hz i (by
      intro h
      subst h
      exact absurd hi (by simp))).eq_of_src _ _
  have : ∀ n, IsIso (g.f n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      rw [mkHomToSingle_f]
      infer_instance
    · exact (hz n hn).isIso (isZero_single_obj_X _ _ _ _ hn) _
  have := Hom.isIso_of_components g
  exact ⟨asIso g⟩

end ClassicalLanglands
