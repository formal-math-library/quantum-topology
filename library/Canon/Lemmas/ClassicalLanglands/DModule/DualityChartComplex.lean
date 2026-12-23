import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.ClassicalLanglands.TopForm.DualityGenerator
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The complex `D_X ⊗ ω⁻¹[dim]` in a chart

Over a chart `U` with `m` coordinates the complex `D_X ⊗ ω⁻¹[dim]`, as a complex of modules for the
first action, is `D_X` in degree `-m`, through the generator of `D_X ⊗ ω⁻¹`.

## Main results

* `ClassicalLanglands.nonempty_supported_dualityComplex_iso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The complex `D_X ⊗ ω⁻¹[dim]` with the first action. -/
abbrev firstDualityComplex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  ((SheafOfModules.restrictScalars (firstFactor X)).mapHomologicalComplex _).obj (dualityComplex X)

variable {X} {m : ℕ} {U : X.left.Opens}

omit [CharZero k] [Smooth X.hom] in
theorem le_dualityLocus_neg (hn : U ≤ dimensionLocus X m) : U ≤ dualityLocus X (-(m : ℤ)) :=
  hn.trans (le_iSup₂_of_le m (neg_neg _).symm le_rfl)

omit [CharZero k] in
theorem notMem_dualityLocus (hn : U ≤ dimensionLocus X m) {j : ℤ} (hj : j ≠ -(m : ℤ)) {x : X.left}
    (hx : x ∈ U) : x ∉ dualityLocus X j := fun h => by
  obtain ⟨n, h⟩ := Opens.mem_iSup.1 h
  obtain ⟨hnj, h⟩ := Opens.mem_iSup.1 h
  obtain rfl := dimensionLocus_unique (hn hx) h
  exact hj (by omega)

/-- Away from the degree of the dimension the complex vanishes over the chart. -/
theorem isZero_supported_firstDualityComplex (hn : U ≤ dimensionLocus X m) {j : ℤ}
    (hj : j ≠ -(m : ℤ)) :
    IsZero (sectionsSupportedIn ((firstDualityComplex X).X j) U) := by
  refine isZero_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkAb_sectionsSupportedInι ((firstDualityComplex X).X j) hx
    exact (isZero_stalkAb_sectionsSupportedIn (dualityTarget X)
      (notMem_dualityLocus hn hj hx)).of_iso
        (@asIso _ _ _ _ _ this)
  · exact isZero_stalkAb_sectionsSupportedIn _ hx

variable (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin m))
  (hn : U ≤ dimensionLocus X m)

/-- `P ↦ (P ⊗ 1) · gen` on the sections supported in the chart. -/
def generatorHom : sectionsSupportedIn (SheafOfModules.unit (differentialOperatorSheaf X)) U ⟶
    (SheafOfModules.restrictScalars (firstFactor X)).obj (dualityTarget X) :=
  (supportedHomEquiv _ _).symm (SheafHomComplex.unitHomOfSection U
    (show ((SheafOfModules.restrictScalars (firstFactor X)).obj (dualityTarget X)).val.obj (op U)
      from dualityGenerator hU c hn))

theorem generatorHom_app {V : X.left.Opens} (hV : V ≤ U)
    (s : (sectionsSupportedIn (SheafOfModules.unit (differentialOperatorSheaf X)) U).val.obj
      (op V)) :
    ((generatorHom hU c hn).val.app (op V) s : (dualityTarget X).val.obj (op V)) =
      (firstFactor X).hom.app (op V) s.1 •
        restrictSection (dualityTarget X) hV (dualityGenerator hU c hn) := by
  let M := (SheafOfModules.restrictScalars (firstFactor X)).obj (dualityTarget X)
  let gen : M.val.obj (op U) := dualityGenerator hU c hn
  let g := SheafHomComplex.unitHomOfSection U gen
  have h : restrictSection M (inf_le_right : U ⊓ V ≤ V) (gluedImage g s) = g.val.app (op V) s.1 :=
    (isGlued_gluedImage g s).1
  have h' := congrArg (restrictSection M (le_inf hV le_rfl : V ≤ U ⊓ V)) h
  rw [restrictSection_restrictSection, restrictSection_self] at h'
  refine h'.trans ?_
  let r : (differentialOperatorSheaf X).obj.obj (op V) := s.1
  have hg : g.val.app (op V) r = r • g.val.app (op V) (1 : (differentialOperatorSheaf X).obj.obj
      (op V)) := (congrArg (g.val.app (op V)) (mul_one r).symm).trans
    ((g.val.app (op V)).hom.map_smul r (1 : (differentialOperatorSheaf X).obj.obj (op V)))
  have h1 : (g.val.app (op V) (1 : (differentialOperatorSheaf X).obj.obj (op V)) :
      M.val.obj (op (U ⊓ V))) = restrictSection M inf_le_left gen :=
    congrArg (fun t : ((openDirectImage U).obj M).sections => (t.val (op V) :
      M.val.obj (op (U ⊓ V))))
      (Equiv.apply_symm_apply ((openDirectImage U).obj M).unitHomEquiv _)
  refine (congrArg (restrictSection M (le_inf hV le_rfl : V ≤ U ⊓ V)) (hg.trans
    (congrArg (r • ·) h1))).trans ?_
  refine (PresheafOfModules.map_smul M.val (homOfLE (le_inf hV le_rfl : V ≤ U ⊓ V)).op
    ((differentialOperatorSheaf X).obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op r)
    (restrictSection M inf_le_left gen)).trans ?_
  refine congrArg₂ (fun (a : (differentialOperatorSheaf X).obj.obj (op V))
    (b : M.val.obj (op V)) => a • b) ?_ (restrictSection_restrictSection M _ _ gen)
  rfl

theorem bijective_generatorHom {V : X.left.Opens} (hV : V ≤ U) :
    Function.Bijective ((generatorHom hU c hn).val.app (op V)) := by
  let M := SheafOfModules.unit (differentialOperatorSheaf X)
  have hs : Function.Bijective fun s : (sectionsSupportedIn M U).val.obj (op V) => s.1 :=
    ⟨fun _ _ h => Subtype.ext h, fun a => ⟨⟨a, fun x hx hxU => absurd (hV hx) hxU⟩, rfl⟩⟩
  have e := funext fun s : (sectionsSupportedIn M U).val.obj (op V) =>
    generatorHom_app hU c hn hV s
  exact Eq.mpr (congrArg Function.Bijective e)
    (Function.Bijective.comp (bijective_smul_dualityGenerator hU c hn hV) hs)

include hU c hn in
/-- Over a chart the sections of `D_X ⊗ ω⁻¹` are those of `D_X`. -/
theorem nonempty_supported_dualityTarget_iso :
    Nonempty (sectionsSupportedIn (SheafOfModules.unit (differentialOperatorSheaf X)) U ≅
      sectionsSupportedIn ((firstDualityComplex X).X (-(m : ℤ))) U) := by
  let M := SheafOfModules.unit (differentialOperatorSheaf X)
  have := isIso_sectionsSupportedInι_self U M (le_refl U)
  have := isIso_sectionsSupportedInMap U (generatorHom hU c hn)
    fun V hV => bijective_generatorHom hU c hn hV
  let i : (firstDualityComplex X).X (-(m : ℤ)) ⟶
      (SheafOfModules.restrictScalars (firstFactor X)).obj (dualityTarget X) :=
    (SheafOfModules.restrictScalars (firstFactor X)).map
      (sectionsSupportedInι (dualityTarget X) (dualityLocus X (-(m : ℤ))))
  have := isIso_sectionsSupportedInMap U i fun V hV =>
    ⟨fun _ _ h => Subtype.ext h, fun a => ⟨⟨a, fun x hx hxL =>
      absurd (le_dualityLocus_neg hn (hV hx)) hxL⟩, rfl⟩⟩
  exact ⟨(asIso (sectionsSupportedInι (sectionsSupportedIn M U) U)).symm ≪≫
    asIso (sectionsSupportedInMap (generatorHom hU c hn) U) ≪≫
      (asIso (sectionsSupportedInMap i U)).symm⟩

include hU c hn in
/-- **Over a chart with `m` coordinates `D_X ⊗ ω⁻¹[dim]` is `D_X` in degree `-m`.** -/
theorem nonempty_supported_dualityComplex_iso :
    Nonempty (((sectionsSupportedInFunctor U).mapHomologicalComplex _).obj (firstDualityComplex X) ≅
      ((sectionsSupportedInFunctor U).mapHomologicalComplex _).obj
        ((CochainComplex.singleFunctor _ (-(m : ℤ))).obj
          (SheafOfModules.unit (differentialOperatorSheaf X)))) := by
  obtain ⟨e⟩ := nonempty_supported_dualityTarget_iso hU c hn
  let G := sectionsSupportedInFunctor (R := differentialOperatorSheaf X) U
  let A := G.obj (SheafOfModules.unit (differentialOperatorSheaf X))
  let f : (G.mapHomologicalComplex _).obj (firstDualityComplex X) ⟶
      (HomologicalComplex.single _ (ComplexShape.up ℤ) (-(m : ℤ))).obj A :=
    HomologicalComplex.mkHomToSingle e.inv fun i _ => by
      refine (congrArg (· ≫ e.inv) (congrArg G.map
        ((SheafOfModules.restrictScalars (firstFactor X)).map_zero _ _))).trans ?_
      exact (congrArg (· ≫ e.inv) (G.map_zero _ _)).trans zero_comp
  have : ∀ j, IsIso (f.f j) := fun j => by
    by_cases hj : j = -(m : ℤ)
    · subst hj
      have h : f.f (-(m : ℤ)) =
          e.inv ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(m : ℤ)) A).inv :=
        HomologicalComplex.mkHomToSingle_f _ _
      exact Eq.mpr (congrArg IsIso h)
        (@IsIso.comp_isIso _ _ _ _ _ e.inv
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(m : ℤ)) A).inv
          (Iso.isIso_inv e) (Iso.isIso_inv _))
    · exact (isZero_supported_firstDualityComplex hn hj).isIso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ A j hj) _
  have := HomologicalComplex.Hom.isIso_of_components f
  exact ⟨asIso f ≪≫ ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ)
    (-(m : ℤ))).app _).symm⟩

end ClassicalLanglands
