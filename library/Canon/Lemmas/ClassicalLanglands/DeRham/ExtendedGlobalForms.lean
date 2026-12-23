import Canon.Lemmas.ClassicalLanglands.DeRham.DeRhamFunctor
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsExtensionDiff
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections

/-!
# Global forms with values in the extension from an open

The global forms with values in `j_* j^* M` for an open `B` are the forms on `B` with values in
`M`, linearly over the base field, compatibly with the differentials and with the maps between
extensions.

## Main results

* `ClassicalLanglands.extendedGlobalEquiv`, `ClassicalLanglands.extendedGlobalEquiv_smul`
* `ClassicalLanglands.extendedGlobalEquiv_d`, `ClassicalLanglands.extendedGlobalEquiv_map`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {D B : X.left.Opens} {j : ℕ}

/-- Restriction of forms along an equality of opens. -/
def RelativeForm.restrictEquiv {N : X.left.Modules} {V V' : X.left.Opens} (h : V = V') :
    RelativeForm (𝟙 X) N j V ≃+ RelativeForm (𝟙 X) N j V' where
  toFun := RelativeForm.restrict h.ge
  invFun := RelativeForm.restrict h.le
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := map_add _

variable (M j) in
/-- Global forms with values in the extension from `D` are forms on `B = D ⊓ ⊤`. -/
def extendedGlobalEquiv (h : D ⊓ ⊤ = B) :
    (globalForms X j).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M) ≃+
      RelativeForm (𝟙 X) ((forgetAction X).obj M) j B :=
  (formsExtendEquiv (W := ⊤)).trans (RelativeForm.restrictEquiv h)

/-- The constants act through their image in the functions. -/
theorem extendedGlobalEquiv_smul (h : D ⊓ ⊤ = B) (c : k)
    (η : (globalForms X j).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)) :
    extendedGlobalEquiv M j h (c • η) =
      algebraMap k Γ(X.left, B) c • extendedGlobalEquiv M j h η := by
  refine (congrArg (extendedGlobalEquiv M j h)
    (Scheme.Modules.sectionsFunctorEquiv_smul (A := CommRingCat.of k) (structureMap X)
      ((relativeForms (𝟙 X) j).obj (extendedValues D M)) c η)).trans ?_
  refine (congrArg (RelativeForm.restrict h.ge) (formsExtendEquiv_smul _ (ofGlobalForms η))).trans ?_
  refine (RelativeForm.restrict_smul _ _ _).trans (congrArg (fun a : Γ(X.left, B) =>
    a • extendedGlobalEquiv M j h η) ?_)
  exact (restrictSections_restrictSections X _ _ _).trans
    (Scheme.Modules.baseToSections_res (A := CommRingCat.of k) (structureMap X) _ c)

/-- The differential of the complex of global forms is that of forms. -/
theorem extendedGlobalEquiv_d (h : D ⊓ ⊤ = B)
    (η : (globalForms X j).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)) :
    extendedGlobalEquiv M (j + 1) h
        (((formsFunctor X).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)).d j (j + 1)
          η) = dForm M j B (extendedGlobalEquiv M j h η) := by
  subst h
  refine (congrArg (extendedGlobalEquiv M (j + 1) rfl)
    (ConcreteCategory.congr_hom (formsFunctor_obj_d X _ j) η)).trans ?_
  exact formsExtendEquiv_dForm (ofGlobalForms η)

/-- The maps between extensions are restrictions. -/
theorem extendedGlobalEquiv_map {D' B' : X.left.Opens} (h : D ⊓ ⊤ = B) (h' : D' ⊓ ⊤ = B')
    (hD : D' ≤ D) (hB : B' ≤ B)
    (η : (globalForms X j).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)) :
    extendedGlobalEquiv M j h'
        ((globalForms X j).map ((extendFromOpenMap (differentialOperatorSheaf X) hD).app M) η) =
      RelativeForm.restrict hB (extendedGlobalEquiv M j h η) := by
  subst h h'
  exact formsExtendEquiv_mapValues hD (ofGlobalForms η)

end ClassicalLanglands

end
