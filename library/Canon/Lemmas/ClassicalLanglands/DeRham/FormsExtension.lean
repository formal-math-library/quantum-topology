import Canon.ClassicalLanglands.RelativeForms
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechAcyclic

/-!
# Forms with values in the extension of a D-module from an open

For an open `D` and a left `D_X`-module `M`, the forms on `W` with values in `j_* j^* M` are the
forms on `D ⊓ W` with values in `M`, compatibly with restriction and the de Rham differential. So
the sheaf of these forms is the extension from `D` of the sheaf of forms.

## Main results

* `ClassicalLanglands.formsExtendEquiv`: the bijection on sections.
* `ClassicalLanglands.relativeFormsExtendIso`: the isomorphism of sheaves.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {A B : X.Modules} {D : X.Opens}

/-- A module whose sections over every `W` are those of `B` over `D ⊓ W`, compatibly with
restriction and scalars, is the extension of `B` from `D`. -/
def isoExtendOpen (f : ∀ W : X.Opens, Γ(A, W) ≃+ Γ(B, D ⊓ W))
    (hres : ∀ {W V : X.Opens} (h : V ≤ W) (x : Γ(A, W)),
      f V (A.res h x) = B.res (inf_le_inf_left D h) (f W x))
    (hsmul : ∀ (W : X.Opens) (r : Γ(X, W)) (x : Γ(A, W)),
      f W (r • x) = X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • f W x) :
    A ≅ extendOpen D B where
  hom := homOfSections
    (fun W => (extendEquiv D B W).symm.toAddMonoidHom.comp (f W).toAddMonoidHom)
    (fun {W V} h x => (extendEquiv D B V).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((hres h x).trans ((extendEquiv_res h _).trans
        (congrArg _ (AddEquiv.apply_symm_apply _ _))).symm)))
    (fun W r x => (extendEquiv D B W).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((hsmul W r x).trans ((extendEquiv_smul r _).trans
        (congrArg _ (AddEquiv.apply_symm_apply _ _))).symm)))
  inv := homOfSections
    (fun W => (f W).symm.toAddMonoidHom.comp (extendEquiv D B W).toAddMonoidHom)
    (fun {W V} h x => (f V).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((extendEquiv_res h x).trans ((hres h _).trans
        (congrArg _ (AddEquiv.apply_symm_apply _ _))).symm)))
    (fun W r x => (f W).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((extendEquiv_smul r x).trans ((hsmul W r _).trans
        (congrArg _ (AddEquiv.apply_symm_apply _ _))).symm)))
  hom_inv_id := hom_ext _ _ fun W => by
    ext x
    exact (f W).injective ((AddEquiv.apply_symm_apply _ _).trans (AddEquiv.apply_symm_apply _ _))
  inv_hom_id := hom_ext _ _ fun W => by
    ext x
    exact (extendEquiv D B W).injective
      ((AddEquiv.apply_symm_apply _ _).trans (AddEquiv.apply_symm_apply _ _))

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable (D : X.left.Opens) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {j : ℕ}

/-- The underlying module of the extension of a D-module from an open. -/
abbrev extendedValues : X.left.Modules :=
  (forgetAction X).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)

/-- The sections of the extension over `W` are the sections of the module over `D ⊓ W`. -/
def extendedSections (W : X.left.Opens) :
    Γ(extendedValues D M, W) ≃+ Γ((forgetAction X).obj M, D ⊓ W) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A function acts on a section of the extension through its restriction. -/
theorem extendedSections_smul {W : X.left.Opens} (a : Γ(X.left, W))
    (x : Γ(extendedValues D M, W)) :
    extendedSections D M W (a • x) =
      restrictSections X (inf_le_right : D ⊓ W ≤ W) a • extendedSections D M W x :=
  smul_extendFromOpen (structureToDifferentialOperatorSheaf X) D M W a x

/-- Restriction of sections of the extension. -/
theorem extendedSections_res {W W' : X.left.Opens} (h : W' ≤ W)
    (x : Γ(extendedValues D M, W)) :
    extendedSections D M W' (restrictModuleSection (extendedValues D M) h x) =
      restrictModuleSection ((forgetAction X).obj M) (inf_le_inf_left D h)
        (extendedSections D M W x) :=
  rfl

variable {D M} {W : X.left.Opens}

/-- Sections of the extension over the part of a domain are sections of the module. -/
def valuesOfExtended (E : FormDomain (𝟙 X) (D ⊓ W)) :
    PullSections (𝟙 X) (extendedValues D M) (E.map (inf_le_right : D ⊓ W ≤ W)).le_preimage
      →ₗ[Γ(X.left, E.base)] PullSections (𝟙 X) ((forgetAction X).obj M) E.le_preimage where
  toFun x := restrictModuleSection ((forgetAction X).obj M)
    (le_inf (E.le.trans inf_le_left) le_rfl : E.dom ≤ D ⊓ E.dom) (extendedSections D M E.dom x)
  map_add' x y := (congrArg _ (map_add (extendedSections D M E.dom) x y)).trans (map_add _ _ _)
  map_smul' a x := by
    refine (congrArg (restrictModuleSection ((forgetAction X).obj M) _)
      (extendedSections_smul D M (pullSection (𝟙 X) E.le_preimage a) x)).trans ?_
    refine (Scheme.Modules.map_smul ((forgetAction X).obj M) _ _ _).trans ?_
    refine congrArg (fun r : Γ(X.left, E.dom) => r •
      restrictModuleSection ((forgetAction X).obj M) _ (extendedSections D M E.dom x)) ?_
    exact (restrictSections_restrictSections X (inf_le_right : D ⊓ E.dom ≤ E.dom)
      (le_inf (E.le.trans inf_le_left) le_rfl) _).trans (restrictSections_self X _ _)

/-- The part of a domain over `D`. -/
abbrev domainInside (D : X.left.Opens) (E : FormDomain (𝟙 X) W) : FormDomain (𝟙 X) (D ⊓ W) :=
  .mk E.base (D ⊓ E.dom) (inf_le_inf_left D E.le) (inf_le_right.trans E.le_preimage)

/-- Sections of the module over the part of a domain in `D` are sections of the extension. -/
def extendedOfValues (E : FormDomain (𝟙 X) W) :
    PullSections (𝟙 X) ((forgetAction X).obj M) (domainInside D E).le_preimage
      →ₗ[Γ(X.left, E.base)] PullSections (𝟙 X) (extendedValues D M) E.le_preimage where
  toFun x := (extendedSections D M E.dom).symm x
  map_add' := map_add _
  map_smul' a x := by
    apply (extendedSections D M E.dom).injective
    refine Eq.trans ?_ (extendedSections_smul D M (pullSection (𝟙 X) E.le_preimage a)
      ((extendedSections D M E.dom).symm x)).symm
    refine ((extendedSections D M E.dom).apply_symm_apply _).trans (congrArg₂
      (fun (r : Γ(X.left, D ⊓ E.dom)) (y : Γ((forgetAction X).obj M, D ⊓ E.dom)) => r • y)
      ?_ ((extendedSections D M E.dom).apply_symm_apply x).symm)
    exact (ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map (𝟙 X : X ⟶ X).left E.le_preimage
        (homOfLE (inf_le_right : D ⊓ E.dom ≤ E.dom)).op) a).symm

/-- A form with values in the extension, as a form on the part over `D`. -/
def formsOfExtended (η : RelativeForm (𝟙 X) (extendedValues D M) j W) :
    RelativeForm (𝟙 X) ((forgetAction X).obj M) j (D ⊓ W) :=
  ⟨fun E => (valuesOfExtended E).compAlternatingMap (η.eval (E.map inf_le_right)),
    fun E E' hb hd v => by
      refine Eq.trans ?_
        (congrArg (valuesOfExtended E')
          (η.res_eval (E.map inf_le_right) (E'.map inf_le_right) hb hd v))
      exact (Scheme.Modules.res_res (M := (forgetAction X).obj M) _ _ _).trans
        (Scheme.Modules.res_res (M := (forgetAction X).obj M) _ _ _).symm⟩

/-- A form on the part over `D`, as a form with values in the extension. -/
def extendedOfForms (θ : RelativeForm (𝟙 X) ((forgetAction X).obj M) j (D ⊓ W)) :
    RelativeForm (𝟙 X) (extendedValues D M) j W :=
  ⟨fun E => (extendedOfValues E).compAlternatingMap (θ.eval (domainInside D E)),
    fun E E' hb hd v => θ.res_eval (domainInside D E) (domainInside D E') hb
      (inf_le_inf_left D hd) v⟩

/-- Forms with values in the extension from `D` are forms on the part over `D`. -/
def formsExtendEquiv :
    RelativeForm (𝟙 X) (extendedValues D M) j W ≃+
      RelativeForm (𝟙 X) ((forgetAction X).obj M) j (D ⊓ W) where
  toFun := formsOfExtended
  invFun := extendedOfForms
  left_inv η := RelativeForm.ext fun E v => by
    have h := η.res_eval E ((domainInside D E).map inf_le_right) le_rfl
      (inf_le_right : D ⊓ E.dom ≤ E.dom) v
    refine Eq.trans (congrArg (restrictModuleSection ((forgetAction X).obj M) _) h.symm) ?_
    exact (Scheme.Modules.res_res (M := (forgetAction X).obj M) _ _ _).trans
      (Scheme.Modules.res_self (M := (forgetAction X).obj M) _)
  right_inv θ := RelativeForm.ext fun E v =>
    (θ.res_eval (domainInside D (E.map inf_le_right)) E le_rfl
      (le_inf (E.le.trans inf_le_left) le_rfl) v)
  map_add' η η' := RelativeForm.ext fun E v => map_add (valuesOfExtended E) _ _

/-- The bijection commutes with restriction. -/
theorem formsExtendEquiv_restrict {W' : X.left.Opens} (h : W' ≤ W)
    (η : RelativeForm (𝟙 X) (extendedValues D M) j W) :
    formsExtendEquiv (RelativeForm.restrict h η) =
      RelativeForm.restrict (inf_le_inf_left D h) (formsExtendEquiv η) :=
  rfl

/-- The bijection is linear over the functions. -/
theorem formsExtendEquiv_smul (a : Γ(X.left, W))
    (η : RelativeForm (𝟙 X) (extendedValues D M) j W) :
    formsExtendEquiv (a • η) =
      restrictSections X (inf_le_right : D ⊓ W ≤ W) a • formsExtendEquiv η :=
  RelativeForm.ext fun E v => by
    refine (congrArg (restrictModuleSection ((forgetAction X).obj M) _)
      (extendedSections_smul D M (restrictSections X (E.le.trans inf_le_right) a)
        (η.eval (E.map inf_le_right) v))).trans ?_
    refine (Scheme.Modules.map_smul ((forgetAction X).obj M) _ _ _).trans ?_
    refine congrArg (fun r : Γ(X.left, E.dom) =>
      r • (formsExtendEquiv η).eval E v) ?_
    exact ((restrictSections_restrictSections X (inf_le_right : D ⊓ E.dom ≤ E.dom)
      (le_inf (E.le.trans inf_le_left) le_rfl) _).trans (restrictSections_self X _ _)).trans
        (restrictSections_restrictSections X (inf_le_right : D ⊓ W ≤ W) E.le a).symm

variable (D M j) in
/-- The sheaf of forms with values in the extension from `D` is the extension of the sheaf of
forms. -/
def relativeFormsExtendIso :
    (relativeForms (𝟙 X) j).obj (extendedValues D M) ≅
      Scheme.Modules.extendOpen D ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj M)) :=
  Scheme.Modules.isoExtendOpen
    (A := (relativeForms (𝟙 X) j).obj (extendedValues D M))
    (B := (relativeForms (𝟙 X) j).obj ((forgetAction X).obj M))
    (fun _ => formsExtendEquiv) (fun h η => formsExtendEquiv_restrict h η)
    fun _ r η => formsExtendEquiv_smul r η

/-- The bijection carries the transition map to restriction. -/
theorem formsExtendEquiv_mapValues {D' : X.left.Opens} (h : D' ≤ D)
    (η : RelativeForm (𝟙 X) (extendedValues D M) j W) :
    formsExtendEquiv (RelativeForm.mapValues
        ((forgetAction X).map ((extendFromOpenMap (differentialOperatorSheaf X) h).app M)) η) =
      RelativeForm.restrict (inf_le_inf_right W h) (formsExtendEquiv η) :=
  RelativeForm.ext fun _ _ =>
    (Scheme.Modules.res_res (M := (forgetAction X).obj M) _ _ _)

end ClassicalLanglands

end
