import Canon.Lemmas.ClassicalLanglands.DeRham.KaehlerSections
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafExact

/-!
# The algebraic de Rham complex is the de Rham complex of the structure module

For a smooth scheme `X` over a field of characteristic zero the algebraic de Rham complex is the
complex `DR(O_X)` of the left `D_X`-module `O_X`. The form `a db₁ ∧ ⋯ ∧ db_p` has the value
`a det (vᵢ bⱼ)` on vector fields `v₁, …, v_p`.

## Main results

* `ClassicalLanglands.AlgebraicDeRham.existsUnique_iso`: the isomorphism.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open KaehlerDifferential (D)

namespace ClassicalLanglands.AlgebraicDeRham

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (K : Scheme.DeRhamComplex (E := k) X.hom) {p : ℕ}

variable (p) in
/-- The sections over a chart as a map of vector spaces. -/
def sectionsMap (B : Chart X) : ((formsSheaf X p).obj (structureModule X)).obj.obj (op B.1.1) ⟶
    (K.complex.X (p : ℤ)).obj.obj (op B.1.1) :=
  ModuleCat.ofHom (R := CommRingCat.of k)
    (X := ((formsSheaf X p).obj (structureModule X)).obj.obj (op B.1.1))
    (Y := (K.complex.X (p : ℤ)).obj.obj (op B.1.1)) (sectionsLinear K B)

variable (p) in
/-- The forms with values in the structure module as sections of the de Rham complex. -/
def sheafMap : (formsSheaf X p).obj (structureModule X) ⟶ K.complex.X (p : ℤ) where
  hom := TopCat.Sheaf.restrictHomEquivHom _ _ (isBasis_chart (X := X))
    { app B := sectionsMap K p B.unop
      naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun η =>
        sectionsLinear_restrict K f.unop.hom.le η) }

theorem sheafMap_app (B : Chart X) : (sheafMap K p).hom.app (op B.1.1) = sectionsMap K p B :=
  TopCat.Sheaf.extend_hom_app _ _ (isBasis_chart (X := X)) _ B

theorem forms_sheafMap (B : Chart X) (η : RelativeForm (𝟙 X) (structureValues X) p B.1.1) :
    forms K B (((sheafMap K p).hom.app (op B.1.1)).hom η) = FieldForm.ofForm η :=
  have h : ((sheafMap K p).hom.app (op B.1.1)).hom η = sectionsLinear K B η :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (sheafMap_app K B)) η
  (congrArg (forms K B) h).trans (forms_sectionsLinear K B η)

instance : IsIso (sheafMap K p) := by
  refine TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_chart (X := X)) fun B => ?_
  rw [sheafMap_app, ConcreteCategory.isIso_iff_bijective]
  exact (forms K B).symm.bijective.comp
    (FieldForm.bijective_ofForm (p := p) B.isAffineOpen B.coordinates)

/-- The map commutes with the differentials. -/
theorem sheafMap_d : sheafMap K p ≫ K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
    (formsSheafD X p).app (structureModule X) ≫ sheafMap K (p + 1) := by
  refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext _ _ (isBasis_chart (X := X)) fun B => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext
    fun (η : RelativeForm (𝟙 X) (structureValues X) p B.1.1) => (forms K B).injective ?_)
  refine (forms_d K _).trans ((congrArg (FieldForm.differential p) (forms_sheafMap K B η)).trans ?_)
  exact (FieldForm.ofForm_dForm η).symm.trans (forms_sheafMap K B _).symm

/-- The isomorphism in one degree. -/
def component : ∀ i : ℤ,
    ((deRhamSheaf X).obj (structureModule X)).obj.X i ≅ K.complex.X i
  | .ofNat p => (deRhamSheafEvalIso X p).app (structureModule X) ≪≫ asIso (sheafMap K p)
  | .negSucc p => (isZero_deRhamSheaf_X X _ (Int.negSucc_lt_zero p)).iso
      (K.isZero_X_of_neg _ (Int.negSucc_lt_zero p))

/-- The isomorphism commutes with the differentials. -/
theorem component_d (p : ℕ) :
    (component K (p : ℤ)).hom ≫ K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      ((deRhamSheaf X).obj (structureModule X)).obj.d (p : ℤ) ((p + 1 : ℕ) : ℤ) ≫
        (component K ((p + 1 : ℕ) : ℤ)).hom := by
  have hd : ((deRhamSheafNat X).obj (structureModule X)).d p (p + 1) =
      (formsSheafD X p).app (structureModule X) :=
    congrArg (fun f : formsSheaf X p ⟶ formsSheaf X (p + 1) => f.app (structureModule X))
      (CochainComplex.of_d ..)
  have h := ((deRhamSheafNat X).obj (structureModule X)).extend_d_eq ComplexShape.embeddingUpNat
    (i' := (p : ℤ)) (j' := ((p + 1 : ℕ) : ℤ)) (i := p) (j := p + 1) rfl rfl
  rw [hd] at h
  refine Eq.trans ?_ (congrArg (· ≫ (component K ((p + 1 : ℕ) : ℤ)).hom) h).symm
  let e (j : ℕ) := ((deRhamSheafNat X).obj (structureModule X)).extendXIso
    ComplexShape.embeddingUpNat (i := j) (i' := (j : ℤ)) rfl
  have hc {C : Type (u + 1)} [Category.{u} C] {a b c d z : C} (f : a ⟶ b) (g : b ⟶ c) (i : d ≅ c)
      (h : c ⟶ z) : f ≫ g ≫ h = (f ≫ g ≫ i.inv) ≫ i.hom ≫ h := by simp
  exact (Category.assoc _ _ _).trans ((congrArg ((e p).hom ≫ ·) (sheafMap_d K)).trans
    (hc (e p).hom _ (e (p + 1)) (sheafMap K (p + 1))))

/-- The isomorphism of complexes. -/
def iso : K.complex ≅ ((deRhamSheaf X).obj (structureModule X)).obj :=
  (HomologicalComplex.Hom.isoOfComponents (component K) fun i j hij => by
    obtain rfl : i + 1 = j := hij
    match i with
    | .ofNat p => exact component_d K p
    | .negSucc p => exact (isZero_deRhamSheaf_X X _ (Int.negSucc_lt_zero p)).eq_of_src _ _).symm

/-- The alternating form on vector fields of a section of `DR(O_X)`. -/
def fieldForm (U : X.left.Opens) (p : ℕ) :
    (((deRhamSheaf X).obj (structureModule X)).obj.X (p : ℤ)).obj.obj (op U) →+ FieldForm X U p :=
  (FieldForm.ofForm (X := X) (B := U) (p := p)).comp
    (((deRhamSheafEvalIso X p).hom.app (structureModule X)).hom.app (op U)).hom.toAddMonoidHom

/-- The form of a section of the algebraic de Rham complex over a chart. -/
theorem fieldForm_iso (B : Chart X) (x : (K.complex.X (p : ℤ)).obj.obj (op B.1.1)) :
    fieldForm B.1.1 p ((((iso K).hom.f (p : ℤ)).hom.app (op B.1.1)).hom x) = forms K B x := by
  let y := (((iso K).hom.f (p : ℤ)).hom.app (op B.1.1)).hom x
  have hx : (((component K (p : ℤ)).hom).hom.app (op B.1.1)).hom y = x :=
    congrArg (fun f : K.complex.X (p : ℤ) ⟶ K.complex.X (p : ℤ) => (f.hom.app (op B.1.1)).hom x)
      (component K (p : ℤ)).inv_hom_id
  exact (forms_sheafMap K B _).symm.trans (congrArg (forms K B) hx)

omit [CharZero k] [Smooth X.hom] in
/-- Maps of sheaves commute with restriction. -/
theorem app_map {F G : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat} (f : F ⟶ G)
    {U U' : X.left.Opens} (h : U' ≤ U) (x : F.obj.obj (op U)) :
    (f.hom.app (op U')).hom ((F.obj.map (homOfLE h).op).hom x) =
      (G.obj.map (homOfLE h).op).hom ((f.hom.app (op U)).hom x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.hom.naturality (homOfLE h).op)) x

omit [CharZero k] [Smooth X.hom] in
/-- The forms commute with restriction. -/
theorem eval_fieldForm_restrict {U U' : X.left.Opens} (h : U' ≤ U)
    (x : (((deRhamSheaf X).obj (structureModule X)).obj.X (p : ℤ)).obj.obj (op U))
    (v : Fin p → vectorFields X U) :
    FieldForm.eval (fun i => restrictVectorField h (v i)) (fieldForm U' p
      (((((deRhamSheaf X).obj (structureModule X)).obj.X (p : ℤ)).obj.map (homOfLE h).op).hom x)) =
        restrictSections X h (FieldForm.eval v (fieldForm U p x)) := by
  let η : RelativeForm (𝟙 X) (structureValues X) p U :=
    (((deRhamSheafEvalIso X p).hom.app (structureModule X)).hom.app (op U)).hom x
  refine Eq.trans ?_ (FieldForm.eval_ofForm_restrict h η v)
  exact congrArg (fun θ => FieldForm.eval (fun i => restrictVectorField h (v i))
    (FieldForm.ofForm θ)) (app_map ((deRhamSheafEvalIso X p).hom.app (structureModule X)) h x)

/-- The form of `a db₁ ∧ ⋯ ∧ db_p`. -/
theorem eval_fieldForm_iso (U : X.left.affineOpens) (a : Γ(X.left, U.1))
    (b : Fin p → Γ(X.left, U.1)) (v : Fin p → vectorFields X U.1) :
    FieldForm.eval v (fieldForm U.1 p ((((iso K).hom.f (p : ℤ)).hom.app (op U.1)).hom
      ((K.sectionsEquiv U p).symm (a • exteriorPower.ιMulti _ p fun j => D k _ (b j))))) =
        a * (Matrix.of fun i j => vectorFieldApply (v i) (b j)).det := by
  refine sections_ext_nhds X fun x hx => ?_
  obtain ⟨_, ⟨B, rfl⟩, hxB, h⟩ := Opens.isBasis_iff_nbhd.1 (isBasis_chart (X := X)) hx
  refine ⟨B.1.1, h, hxB, (eval_fieldForm_restrict h _ v).symm.trans ?_⟩
  let y := (K.sectionsEquiv U p).symm (a • exteriorPower.ιMulti _ p fun j => D k _ (b j))
  refine (congrArg (fun z => FieldForm.eval _ (fieldForm B.1.1 p z))
    (app_map ((iso K).hom.f (p : ℤ)) h y)).symm.trans
    ((congrArg (FieldForm.eval _) ((fieldForm_iso K B _).trans
      ((congrArg (forms K B) (map_symm K h a b)).trans (forms_symm K _ _)))).trans ?_)
  rw [map_smul, FieldForm.eval_ofFunctions_restrict, smul_eq_mul, map_mul]
  rfl

omit [Smooth X.hom] in
/-- Over a chart a section of `DR(O_X)` is determined by its form. -/
theorem injective_fieldForm (B : Chart X) : Function.Injective (fieldForm B.1.1 p) := by
  let e := (deRhamSheafEvalIso X p).app (structureModule X)
  refine (FieldForm.bijective_ofForm (p := p) B.isAffineOpen B.coordinates).1.comp
    (Function.LeftInverse.injective (g := (e.inv.hom.app (op B.1.1)).hom) fun x => ?_)
  exact congrArg (fun f => (f.hom.app (op B.1.1)).hom x) e.hom_inv_id

/-- **The algebraic de Rham complex is the de Rham complex of the structure module.** Under exactly
one isomorphism `a db₁ ∧ ⋯ ∧ db_p` has the value `a det (vᵢ bⱼ)` on vector fields `v₁, …, v_p`. -/
theorem existsUnique_iso :
    ∃! e : K.complex ≅ ((deRhamSheaf X).obj (structureModule X)).obj,
      ∀ (U : X.left.affineOpens) (p : ℕ) (a : Γ(X.left, U.1)) (b : Fin p → Γ(X.left, U.1))
        (v : Fin p → vectorFields X U.1),
        FieldForm.eval v (fieldForm U.1 p (((e.hom.f (p : ℤ)).hom.app (op U.1)).hom
          ((K.sectionsEquiv U p).symm (a • exteriorPower.ιMulti _ p fun j => D k _ (b j))))) =
            a * (Matrix.of fun i j => vectorFieldApply (v i) (b j)).det := by
  refine ⟨iso K, fun U p a b v => eval_fieldForm_iso K U a b v, fun e he => Iso.ext
    (HomologicalComplex.hom_ext _ _ fun i => ?_)⟩
  match i with
  | .negSucc p => exact (K.isZero_X_of_neg _ (Int.negSucc_lt_zero p)).eq_of_src _ _
  | .ofNat p =>
    refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext _ _ (isBasis_chart (X := X)) fun B =>
      ModuleCat.hom_ext (LinearMap.ext fun x => injective_fieldForm (p := p) B ?_))
    let f (e : K.complex ≅ ((deRhamSheaf X).obj (structureModule X)).obj) :
        (K.complex.X (p : ℤ)).obj.obj (op B.1.1) →+ FieldForm X B.1.1 p :=
      (fieldForm B.1.1 p).comp ((e.hom.f (p : ℤ)).hom.app (op B.1.1)).hom.toAddMonoidHom
    have h : f e = f (iso K) := ComplementaryLemmas.DeRham.sections_hom_ext K fun a b =>
      AlternatingMap.ext fun v => (he B.1 p a b v).trans (eval_fieldForm_iso K B.1 a b v).symm
    exact DFunLike.congr_fun h x

end ClassicalLanglands.AlgebraicDeRham

end
