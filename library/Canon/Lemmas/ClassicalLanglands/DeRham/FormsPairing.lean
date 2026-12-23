import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.DeRham.Tautological

/-!
# Differential forms on vector fields

A section of `Ωʲ_{X/k}` is an alternating form on vector fields: `da₁ ∧ … ∧ daⱼ` has the value
`det (v_b a_l)` on `(v₁, …, vⱼ)`.

## Main definitions

* `ClassicalLanglands.FormsPairing.formPairing`: the form on vector fields given by a section.

## Main results

* `ClassicalLanglands.FormsPairing.eval_formPairingOn`: the value of `da₁ ∧ … ∧ daⱼ`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands.FormsPairing

/-- The determinant of the values of a semilinear map, as an alternating map. -/
def detForm {A R L N : Type*} [CommRing A] [CommRing R] {σ : A →+* R} [AddCommGroup L]
    [Module A L] [AddCommGroup N] [Module A N] {j : ℕ} (f : L →ₛₗ[σ] (Fin j → R)) (e : R →+ N)
    (he : ∀ a r, e (σ a * r) = a • e r) : L [⋀^Fin j]→ₗ[A] N where
  toFun v := e (Matrix.of fun b => f (v b)).det
  map_update_add' {i} v b x y := by
    obtain rfl := Subsingleton.elim i (instDecidableEqFin j)
    simp only [Function.apply_update (fun _ => f) v b, map_add]
    exact (congrArg e (Matrix.det_updateRow_add _ b _ _)).trans (map_add e _ _)
  map_update_smul' {i} v b a x := by
    obtain rfl := Subsingleton.elim i (instDecidableEqFin j)
    simp only [Function.apply_update (fun _ => f) v b, LinearMap.map_smulₛₗ]
    exact (congrArg e (Matrix.det_updateRow_smul _ b _ _)).trans (he a _)
  map_eq_zero_of_eq' v b b' h hb :=
    (congrArg e (Matrix.det_zero_of_row_eq hb (congrArg f h))).trans (map_zero e)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The structure sheaf as a module over itself. -/
abbrev functions (X : Over (Spec (CommRingCat.of k))) : X.left.Modules :=
  Scheme.Modules.structureModule X.left

/-- Functions act on functions by multiplication. -/
theorem smul_functions {U V : X.left.Opens} (h : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U) (a : Γ(X.left, U))
    (s : Γ(X.left, V)) :
    (a • (show PullSections (𝟙 X) (functions X) h from s) : PullSections (𝟙 X) (functions X) h) =
      pullSection (𝟙 X) h a * s :=
  rfl

/-- The values of vector fields on a function. -/
def evalField {U : X.left.Opens} (a : Γ(X.left, U)) (D : FormDomain (𝟙 X) U) :
    vectorFields X D.base →ₗ[Γ(X.left, D.base)] PullSections (𝟙 X) (functions X) D.le_preimage where
  toFun v := v.1.1 ⟨D.dom, D.le_preimage⟩ (restrictSections X D.le a)
  map_add' _ _ := rfl
  map_smul' b v := congrArg (· * v.1.1 ⟨D.dom, D.le_preimage⟩ (restrictSections X D.le a))
    (pullSection_id D.le_preimage b).symm

/-- The differential of a function as a form on vector fields. -/
def differential {U : X.left.Opens} (a : Γ(X.left, U)) : RelativeForm (𝟙 X) (functions X) 1 U :=
  ⟨fun D => AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1) (evalField a D),
    fun D D' _ hd v => ((v 0).1.2.1 ⟨D.dom, D.le_preimage⟩ ⟨D'.dom, hd.trans D.le_preimage⟩ hd
      (restrictSections X D.le a)).trans (congrArg ((v 0).1.1 ⟨D'.dom, hd.trans D.le_preimage⟩)
        (restrictSections_restrictSections X D.le hd a))⟩

/-- The value of the differential. -/
theorem eval_differential {U : X.left.Opens} (a : Γ(X.left, U)) (D : FormDomain (𝟙 X) U)
    (v : Fin 1 → vectorFields X D.base) :
    (differential a).eval D v = (v 0).1.1 ⟨D.dom, D.le_preimage⟩ (restrictSections X D.le a) :=
  rfl

theorem differential_add {U : X.left.Opens} (a b : Γ(X.left, U)) :
    differential (a + b) = differential a + differential b :=
  RelativeForm.ext fun D v => (congrArg _ (map_add (restrictSections X D.le) a b)).trans
    (map_add ((v 0).1.1 ⟨D.dom, D.le_preimage⟩) _ _)

theorem differential_mul {U : X.left.Opens} (a b : Γ(X.left, U)) :
    differential (a * b) = a • differential b + b • differential a :=
  RelativeForm.ext fun D v => (congrArg _ (map_mul (restrictSections X D.le) a b)).trans
    ((v 0).2 ⟨D.dom, D.le_preimage⟩ _ _)

theorem differential_algebraMap {U : X.left.Opens} (r : k) :
    differential (algebraMap k Γ(X.left, U) r) = 0 :=
  RelativeForm.ext fun D v => by
    refine (congrArg ((v 0).1.1 ⟨D.dom, D.le_preimage⟩)
      ((restrictSections X D.le).commutes r)).trans ?_
    exact vectorFieldApply_algebraMap (restrictVectorField D.le_preimage (v 0)) r

theorem restrict_differential {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U)) :
    RelativeForm.restrict h (differential a) = differential (restrictSections X h a) :=
  RelativeForm.ext fun D v => congrArg ((v 0).1.1 ⟨D.dom, D.le_preimage⟩)
    (restrictSections_restrictSections X h D.le a).symm

/-- The one-forms on vector fields. -/
abbrev oneForms (X : Over (Spec (CommRingCat.of k))) : X.left.Modules :=
  (relativeForms (𝟙 X) 1).obj (functions X)

/-- The differential as a derivation over the constants. -/
def derivation : (Scheme.DifferentialsComparison.toPresheafModule (oneForms X)).Derivation'
    X.hom.constToPresheaf :=
  PresheafOfModules.Derivation'.mk
    (fun U => ModuleCat.Derivation.mk (fun a => differential (U := U.unop) a)
      differential_add differential_mul fun r => differential_algebraMap (U := U.unop) r)
    fun _ _ i a => (restrict_differential i.unop.le a).symm

/-- A section of `Ω_{X/k}` as a form on vector fields. -/
def onePairing (X : Over (Spec (CommRingCat.of k))) :
    X.hom.relativeDifferentialsSheaf ⟶ oneForms X :=
  (Scheme.DifferentialsComparison.relativeDifferentialsIso X.hom).inv ≫
    (Scheme.DifferentialsComparison.homEquiv X.hom.constToPresheaf (oneForms X)).symm derivation

theorem onePairing_d {U : X.left.Opens} (a : Γ(X.left, U)) :
    (onePairing X).app U (X.hom.relativeDifferentialsSheafDerivation.d (X := op U) a) =
      differential a := by
  let e := Scheme.DifferentialsComparison.relativeDifferentialsIso X.hom
  let φ := X.hom.constToPresheaf
  let g := (Scheme.DifferentialsComparison.homEquiv φ (oneForms X)).symm derivation
  have h := Scheme.DifferentialsComparison.relativeDifferentialsIso_hom_d X.hom (op U) a
  have h' : e.inv.app U (X.hom.relativeDifferentialsSheafDerivation.d (X := op U) a) =
      (Scheme.DifferentialsComparison.sheafDerivation φ).d (X := op U) a := by
    rw [← h]
    exact ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f U) e.hom_inv_id) _
  refine (congrArg (g.app U) h').trans ?_
  refine (Scheme.DifferentialsComparison.homEquiv_d φ g a).symm.trans ?_
  exact PresheafOfModules.Derivation.congr_d (Equiv.apply_symm_apply _ _) a

variable {j : ℕ} {U : X.left.Opens}

/-- The values of vector fields under one-forms. -/
def valuesMap (θ : Fin j → RelativeForm (𝟙 X) (functions X) 1 U) (D : FormDomain (𝟙 X) U) :
    vectorFields X D.base →ₛₗ[pullSection (𝟙 X) D.le_preimage] (Fin j → Γ(X.left, D.dom)) where
  toFun v l := (θ l).eval D fun _ => v
  map_add' v w := funext fun l =>
    map_add ((AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1)).symm ((θ l).eval D)) v w
  map_smul' a v := funext fun l =>
    map_smul ((AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1)).symm ((θ l).eval D)) a v

/-- The values of one-forms on vector fields. -/
def valuesOn (D : FormDomain (𝟙 X) U) (v : Fin j → vectorFields X D.base) :
    RelativeForm (𝟙 X) (functions X) 1 U →ₛₗ[(restrictSections X D.le).toRingHom]
      (Fin j → Γ(X.left, D.dom)) where
  toFun θ b := θ.eval D fun _ => v b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a product of one-forms on a domain. -/
def wedgeAt (θ : Fin j → RelativeForm (𝟙 X) (functions X) 1 U) (D : FormDomain (𝟙 X) U) :
    vectorFields X D.base [⋀^Fin j]→ₗ[Γ(X.left, D.base)]
      PullSections (𝟙 X) (functions X) D.le_preimage :=
  detForm (valuesMap θ D) (AddMonoidHom.id Γ(X.left, D.dom)) (smul_functions D.le_preimage)

/-- The product of one-forms. -/
def wedgeForm (θ : Fin j → RelativeForm (𝟙 X) (functions X) 1 U) :
    RelativeForm (𝟙 X) (functions X) j U :=
  ⟨wedgeAt θ, fun D D' hb hd v => by
    refine ((restrictSections X hd).toRingHom.map_det _).trans
      (congrArg Matrix.det (Matrix.ext fun b l => ?_))
    exact (θ l).res_eval D D' hb hd fun _ => v b⟩

theorem eval_wedgeForm (θ : Fin j → RelativeForm (𝟙 X) (functions X) 1 U) (D : FormDomain (𝟙 X) U)
    (v : Fin j → vectorFields X D.base) :
    (wedgeForm θ).eval D v = (Matrix.of fun b => valuesMap θ D (v b)).det :=
  rfl

/-- The product of one-forms as an alternating map. -/
def wedge (j : ℕ) (U : X.left.Opens) :
    RelativeForm (𝟙 X) (functions X) 1 U [⋀^Fin j]→ₗ[Γ(X.left, U)]
      RelativeForm (𝟙 X) (functions X) j U :=
  letI (D : FormDomain (𝟙 X) U) : Module Γ(X.left, U) Γ(X.left, D.dom) :=
    Module.compHom _ (restrictSections X D.le).toRingHom
  let δ (D : FormDomain (𝟙 X) U) (v : Fin j → vectorFields X D.base) :=
    detForm (valuesOn D v) (AddMonoidHom.id Γ(X.left, D.dom)) fun _ _ => rfl
  have hδ (D : FormDomain (𝟙 X) U) (v : Fin j → vectorFields X D.base) (θ) :
      (wedgeForm θ).eval D v = δ D v θ :=
    (Matrix.det_transpose (Matrix.of fun b => valuesMap θ D (v b))).symm
  { toFun := wedgeForm
    map_update_add' := fun θ l x y => RelativeForm.ext fun D v => by
      refine (hδ D v _).trans (((δ D v).map_update_add θ l x y).trans ?_)
      exact congrArg₂ (· + ·) (hδ D v _).symm (hδ D v _).symm
    map_update_smul' := fun θ l a x => RelativeForm.ext fun D v => by
      refine (hδ D v _).trans (((δ D v).map_update_smul θ l a x).trans ?_)
      exact congrArg (a • ·) (hδ D v _).symm
    map_eq_zero_of_eq' := fun θ l l' h hl => RelativeForm.ext fun D v =>
      (hδ D v θ).trans ((δ D v).map_eq_zero_of_eq θ h hl) }

theorem wedge_apply (θ : Fin j → RelativeForm (𝟙 X) (functions X) 1 U) :
    wedge j U θ = wedgeForm θ :=
  rfl

/-- Products of one-forms commute with restriction. -/
theorem restrict_wedgeForm {V : X.left.Opens} (h : V ≤ U)
    (θ : Fin j → RelativeForm (𝟙 X) (functions X) 1 U) :
    RelativeForm.restrict h (wedgeForm θ) = wedgeForm fun l => RelativeForm.restrict h (θ l) :=
  rfl

/-- A section of `Ω_{X/k}` as a form on vector fields, linearly. -/
def onePairingOn (U : X.left.Opens) :
    Γ(X.hom.relativeDifferentialsSheaf, U) →ₗ[Γ(X.left, U)]
      RelativeForm (𝟙 X) (functions X) 1 U :=
  ((onePairing X).val.app (op U)).hom

/-- The forms of sections commute with restriction. -/
theorem onePairingOn_map {U V : X.left.Opensᵒᵖ} (i : U ⟶ V)
    (ω : X.hom.relativeDifferentialsSheaf.val.obj U) :
    onePairingOn V.unop (X.hom.relativeDifferentialsSheaf.val.map i ω) =
      RelativeForm.restrict i.unop.le (onePairingOn U.unop ω) :=
  PresheafOfModules.naturality_apply (onePairing X).val i ω

/-- Products of forms of sections commute with restriction. -/
theorem wedge_onePairingOn_map {U V : X.left.Opensᵒᵖ} (i : U ⟶ V)
    (ω : Fin j → X.hom.relativeDifferentialsSheaf.val.obj U) :
    wedge j V.unop (fun l => onePairingOn V.unop
        (X.hom.relativeDifferentialsSheaf.val.map i (ω l))) =
      RelativeForm.restrict i.unop.le (wedge j U.unop fun l => onePairingOn U.unop (ω l)) := by
  rw [wedge_apply, wedge_apply, restrict_wedgeForm]
  exact congrArg wedgeForm (funext fun l => onePairingOn_map i (ω l))

/-- A section of `Ωʲ_{X/k}` as a form on vector fields. -/
def formPairing (X : Over (Spec (CommRingCat.of k))) (j : ℕ) :
    X.hom.relativeDifferentialForms j ⟶ (relativeForms (𝟙 X) j).obj (functions X) :=
  Scheme.Modules.sheafifyLift (PresheafOfModules.exteriorPowerDesc (R := X.left.presheaf)
    (M := X.hom.relativeDifferentialsSheaf.val)
    (Q := ((relativeForms (𝟙 X) j).obj (functions X)).val) j
    (fun U => (wedge j U.unop).compLinearMap (onePairingOn U.unop))
    fun _ _ i ω => wedge_onePairingOn_map i ω)

/-- The form on vector fields given by a section of `Ωʲ_{X/k}`, linearly. -/
def formPairingOn (j : ℕ) (U : X.left.Opens) :
    Γ(X.hom.relativeDifferentialForms j, U) →ₗ[Γ(X.left, U)]
      RelativeForm (𝟙 X) (functions X) j U :=
  ((formPairing X j).val.app (op U)).hom

/-- The section `da₁ ∧ … ∧ daⱼ` of `Ωʲ_{X/k}`. -/
abbrev wedgeD (a : Fin j → Γ(X.left, U)) : Γ(X.hom.relativeDifferentialForms j, U) :=
  Scheme.Modules.wedge (exteriorPower.ιMulti Γ(X.left, U) j fun l =>
    X.hom.relativeDifferentialsSheafDerivation.d (X := op U) (a l))

/-- The form of `da₁ ∧ … ∧ daⱼ` is the product of the differentials. -/
theorem formPairingOn_wedgeD (a : Fin j → Γ(X.left, U)) :
    formPairingOn j U (wedgeD a) = wedgeForm fun l => differential (a l) := by
  refine (CurveBridge.sheafifyLift_app _ (op U) _).trans ?_
  refine (ModuleCat.exteriorPower.desc_mk _ _).trans ?_
  exact congrArg wedgeForm (funext fun l => onePairing_d (a l))

/-- **The product `da₁ ∧ … ∧ daⱼ` has the value `det (v_b a_l)` on `(v₁, …, vⱼ)`.** -/
theorem eval_formPairingOn (a : Fin j → Γ(X.left, U)) (D : FormDomain (𝟙 X) U)
    (v : Fin j → vectorFields X D.base) :
    (formPairingOn j U (wedgeD a)).eval D v =
      (Matrix.of fun b l =>
        (v b).1.1 ⟨D.dom, D.le_preimage⟩ (restrictSections X D.le (a l))).det := by
  rw [formPairingOn_wedgeD, eval_wedgeForm]
  exact congrArg (Matrix.det (R := Γ(X.left, D.dom)))
    (Matrix.ext fun b l => eval_differential (a l) D fun _ => v b)

end ClassicalLanglands.FormsPairing

end
