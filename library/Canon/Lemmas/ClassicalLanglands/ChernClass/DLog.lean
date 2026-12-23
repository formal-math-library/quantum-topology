import Canon.Lemmas.ClassicalLanglands.ChernClass.FrameForms
import Canon.Lemmas.ClassicalLanglands.ChernClass.UnitExtension
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafFunctor
import Canon.Lemmas.ClassicalLanglands.DeRham.StructureForms
import Canon.Lemmas.FurtherNotions.LanglandsTests.CartanFormula
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# The logarithmic derivative of units

The logarithmic derivative `dlog g = g⁻¹ dg` is a homomorphism from the sheaf of units to the sheaf
of closed one-forms.

## Main definitions

* `ClassicalLanglands.closedOneForms X`: the sheaf of closed one-forms.
* `ClassicalLanglands.dlog X`: the homomorphism.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

section Forms

attribute [local instance] isFlatConnection_functions

-- on a domain over itself the functions act through the base
attribute [local instance high]
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatLeftSchemePresheafOpOpensPullSections

/-- The logarithmic derivative `g⁻¹ dg` of a unit, as a one-form. -/
def logForm {W : X.left.Opens} (g : Γ(X.left, W)ˣ) :
    RelativeForm (𝟙 X) (structureValues X) 1 W :=
  (↑g⁻¹ : Γ(X.left, W)) • dForm (structureModule X) 0 W (RelativeForm.constForm (↑g : Γ(X.left, W)))

/-- The value of the differential of a function on a vector field `v` is `v(f)`. -/
theorem eval_dForm_constForm {W : X.left.Opens} (f : Γ(X.left, W)) (D : FormDomain (𝟙 X) W)
    (v : Fin 1 → vectorFields X D.base) :
    (dForm (structureModule X) 0 W (RelativeForm.constForm (N := structureValues X) f)).eval D v =
      (vectorFieldApply (restrictVectorField (show D.dom ≤ D.base from D.le_preimage) (v 0))
        (X.left.presheaf.map (homOfLE D.le).op f) : Γ(X.left, D.dom)) := by
  let C := tautologicalConnection (structureModule X)
  let : LieRingModule (vectorFields X D.base)
      (PullSections (𝟙 X) (structureValues X) D.le_preimage) := C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) (structureValues X) D.le_preimage) := C.isFlatConnection D.le_preimage
  refine (FurtherNotions.LanglandsTests.diff_zero_apply
    ((RelativeForm.constForm (N := structureValues X) f).eval D) v).trans ?_
  rfl

/-- Functions act on the structure module by multiplication. -/
theorem smul_structureValues {V : X.left.Opens} (c s : Γ(X.left, V)) :
    @HSMul.hSMul Γ(X.left, V) Γ(structureValues X, V) _ _ c s = c * s := by
  change restrictSections X le_rfl c * s = c * s
  rw [restrictSections_self]

/-- The value of the logarithmic derivative on a vector field `v` is `g⁻¹ v(g)`. -/
theorem eval_logForm {W : X.left.Opens} (g : Γ(X.left, W)ˣ) (D : FormDomain (𝟙 X) W)
    (v : Fin 1 → vectorFields X D.base) :
    (logForm g).eval D v = (X.left.presheaf.map (homOfLE D.le).op ↑g⁻¹ *
      vectorFieldApply (restrictVectorField (show D.dom ≤ D.base from D.le_preimage) (v 0))
        (X.left.presheaf.map (homOfLE D.le).op ↑g) : Γ(X.left, D.dom)) := by
  refine (RelativeForm.smul_eval (↑g⁻¹ : Γ(X.left, W)) (dForm (structureModule X) 0 W
    (RelativeForm.constForm (N := structureValues X) (↑g : Γ(X.left, W)))) D v).trans ?_
  rw [eval_dForm_constForm (X := X) (↑g : Γ(X.left, W)) D v]
  exact smul_structureValues _ _

/-- The second derivatives of a logarithm are symmetric. -/
theorem log_derivatives {V : X.left.Opens} {f u : Γ(X.left, V)} (h : u * f = 1)
    (P Q : vectorFields X V) :
    vectorFieldApply P (u * vectorFieldApply Q f) - vectorFieldApply Q (u * vectorFieldApply P f) =
      u * vectorFieldApply ⁅P, Q⁆ f := by
  have h₁ : ∀ R : vectorFields X V, vectorFieldApply R u = -(u * u) * vectorFieldApply R f := by
    intro R
    have h' : vectorFieldApply R 1 = 0 := by simpa using vectorFieldApply_mul R 1 1
    have e := vectorFieldApply_mul R u f
    rw [h, h'] at e
    linear_combination (-u) * e - vectorFieldApply R u * h
  have h₂ : vectorFieldApply ⁅P, Q⁆ f =
      vectorFieldApply P (vectorFieldApply Q f) - vectorFieldApply Q (vectorFieldApply P f) := rfl
  rw [vectorFieldApply_mul, vectorFieldApply_mul, h₁, h₁, h₂]
  ring

/-- The logarithmic derivative is a closed form. -/
theorem dForm_logForm {W : X.left.Opens} (g : Γ(X.left, W)ˣ) :
    dForm (structureModule X) 1 W (logForm g) = 0 := by
  refine RelativeForm.ext fun D v => ?_
  let C := tautologicalConnection (structureModule X)
  let : LieRingModule (vectorFields X D.base)
      (PullSections (𝟙 X) (structureValues X) D.le_preimage) := C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) (structureValues X) D.le_preimage) := C.isFlatConnection D.le_preimage
  refine (DeRhamForm.diff_one ((logForm g).eval D) v).trans ?_
  have h : D.dom ≤ D.base := D.le_preimage
  have e := log_derivatives (V := D.dom) (u := X.left.presheaf.map (homOfLE D.le).op ↑g⁻¹)
    (f := X.left.presheaf.map (homOfLE D.le).op ↑g) (by rw [← map_mul, Units.inv_mul, map_one])
    (restrictVectorField h (v 0)) (restrictVectorField h (v 1))
  have e₁ := eval_logForm g D fun _ => v 1
  have e₂ := eval_logForm g D fun _ => v 0
  have e₃ := eval_logForm g D fun _ => ⁅v 0, v 1⁆
  refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg (fun s => ⁅v 0, s⁆) e₁)
    (congrArg (fun s => ⁅v 1, s⁆) e₂)) e₃).trans ?_
  rw [← restrictVectorField_lie h] at e
  exact sub_eq_zero.2 e

/-- The logarithmic derivative of a product. -/
theorem logForm_mul {W : X.left.Opens} (g g' : Γ(X.left, W)ˣ) :
    logForm (g * g') = logForm g + logForm g' := by
  refine RelativeForm.ext fun D v => ?_
  have h : D.dom ≤ D.base := D.le_preimage
  have e : ∀ (a b a' b' : Γ(X.left, D.dom)) (_ : a' * a = 1) (_ : b' * b = 1)
      (R : vectorFields X D.dom), (a' * b') * vectorFieldApply R (a * b) =
        a' * vectorFieldApply R a + b' * vectorFieldApply R b := by
    intro a b a' b' ha hb R
    rw [vectorFieldApply_mul]
    linear_combination (b' * vectorFieldApply R b) * ha + (a' * vectorFieldApply R a) * hb
  have e' := e (X.left.presheaf.map (homOfLE D.le).op ↑g)
    (X.left.presheaf.map (homOfLE D.le).op ↑g') (X.left.presheaf.map (homOfLE D.le).op ↑g⁻¹)
    (X.left.presheaf.map (homOfLE D.le).op ↑g'⁻¹)
    (by rw [← map_mul, Units.inv_mul, map_one]) (by rw [← map_mul, Units.inv_mul, map_one])
    (restrictVectorField h (v 0))
  rw [← map_mul, ← map_mul, mul_comm (↑g⁻¹ : Γ(X.left, W))] at e'
  refine (eval_logForm (g * g') D v).trans (Eq.trans ?_ (congrArg₂ (· + ·) (eval_logForm g D v)
    (eval_logForm g' D v)).symm)
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  exact e'

/-- The logarithmic derivative of a restriction. -/
theorem restrict_logForm {V W : X.left.Opens} (h : V ≤ W) (g : Γ(X.left, W)ˣ) :
    RelativeForm.restrict h (logForm g) =
      logForm (Units.map (X.left.presheaf.map (homOfLE h).op).hom.toMonoidHom g) := by
  refine RelativeForm.ext fun D v => ?_
  have e (a : Γ(X.left, W)) : X.left.presheaf.map (homOfLE (D.le.trans h)).op a =
      X.left.presheaf.map (homOfLE D.le).op (X.left.presheaf.map (homOfLE h).op a) :=
    ConcreteCategory.congr_hom (X.left.presheaf.map_comp (homOfLE h).op (homOfLE D.le).op) a
  refine (eval_logForm g (D.map h) v).trans (Eq.trans ?_ (eval_logForm _ D v).symm)
  exact congrArg₂ (fun a b => a * vectorFieldApply (restrictVectorField _ (v 0)) b) (e _) (e _)

end Forms

variable (X)

/-- The closed one-forms, as a presheaf of vector spaces over the base field. -/
def closedOneFormsPresheaf : (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (LinearMap.ker (formsSheafDiff X (structureModule X) 1 U))
  map i := ModuleCat.ofHom (LinearMap.restrict (R := k)
    (((formsSheaf X 1).obj (structureModule X)).obj.map i).hom fun _ hs =>
      (congrArg (((formsSheaf X 2).obj (structureModule X)).obj.map i).hom hs).trans (map_zero _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Closed one-forms make up a sheaf. -/
theorem isSheaf_closedOneFormsPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.left) (closedOneFormsPresheaf X) := by
  have hF (j : ℕ) := (isSheaf_iff_isSheaf_of_type _ _).1 ((Presheaf.isSheaf_iff_isSheaf_forget _ _
    (forget _)).1 ((formsSheaf X j).obj (structureModule X)).property)
  let G : Subfunctor (((formsSheaf X 1).obj (structureModule X)).obj ⋙ forget _) :=
    { obj U := {s | formsSheafDiff X (structureModule X) 1 U s = 0}
      map i _ hs := (congrArg (((formsSheaf X 2).obj (structureModule X)).obj.map i).hom hs).trans
        (map_zero _) }
  refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _)).2
    ((isSheaf_iff_isSheaf_of_type _ _).2 ?_)
  refine Presieve.isSheaf_iso _ (NatIso.ofComponents fun _ => Iso.refl _)
    ((G.isSheaf_iff (hF 1)).2 fun U s hs => ?_)
  refine ((hF 2).isSeparated _ hs).ext fun V f hf => ?_
  exact hf.trans
    (map_zero (((formsSheaf X 2).obj (structureModule X)).obj.map f.op).hom).symm

/-- The sheaf of closed one-forms. -/
def closedOneForms : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat :=
  ⟨closedOneFormsPresheaf X, isSheaf_closedOneFormsPresheaf X⟩

/-- Closed one-forms are one-forms. -/
def closedOneForms.ι : closedOneForms X ⟶ (formsSheaf X 1).obj (structureModule X) where
  hom.app U := ModuleCat.ofHom (R := CommRingCat.of k) (X := (closedOneForms X).obj.obj U)
    (Y := ((formsSheaf X 1).obj (structureModule X)).obj.obj U)
    (LinearMap.ker (formsSheafDiff X (structureModule X) 1 U)).subtype
  hom.naturality _ _ _ := rfl

/-- The differential of a closed one-form is zero. -/
theorem closedOneForms.ι_comp :
    closedOneForms.ι X ≫ (formsSheafD X 1).app (structureModule X) = 0 :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
    fun s => LinearMap.mem_ker.1 s.2)))

variable {X}

/-- The logarithmic derivative of a unit as a closed one-form. -/
def closedLogForm {U : X.left.Opens} (g : Γ(X.left, U)ˣ) :
    LinearMap.ker (formsSheafDiff X (structureModule X) 1 (op U)) :=
  ⟨logForm g, dForm_logForm g⟩

/-- The closed form of a product. -/
theorem closedLogForm_mul {U : X.left.Opens} (g g' : Γ(X.left, U)ˣ) :
    closedLogForm (g * g') = closedLogForm g + closedLogForm g' :=
  Subtype.ext (logForm_mul g g')

/-- The closed form of a restriction. -/
theorem map_closedLogForm {U V : X.left.Opens} (h : V ≤ U) (g : Γ(X.left, U)ˣ) :
    ((closedOneFormsPresheaf X).map (homOfLE h).op).hom (closedLogForm g) =
      closedLogForm (Units.map (X.left.presheaf.map (homOfLE h).op).hom.toMonoidHom g) :=
  Subtype.ext (restrict_logForm h g)

variable (X)

/-- **The logarithmic derivative** `dlog g = g⁻¹ dg`, a homomorphism from the sheaf of units to the
sheaf of closed one-forms. -/
def dlog : UnitsHom (closedOneForms X) where
  app U := AddMonoidHom.mk' (fun g => closedLogForm (X := X) (U := U) g.toMul)
    fun g g' => closedLogForm_mul (X := X) (U := U) g.toMul g'.toMul
  map_app {U V} h g := map_closedLogForm (X := X) (U := U) (V := V) h g

end ClassicalLanglands

end
