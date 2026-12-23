import Canon.Lemmas.ClassicalLanglands.DModule.DualityFree
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.ChartGenerator
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover

/-!
# The dual of the free module on a chart is localising

With the second action `D_X ⊗ ω⁻¹` is free on the generator of a chart. So the cohomology of the
dual of the free module on a chart is, near it, again free on one generator and localises on the
chart.

## Main results

* `ClassicalLanglands.isLocalizingOn_chartDual_freeOn`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Ringed

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {M N P : SheafOfModules.{u} R} {U V : Opens T}

/-- An isomorphism keeps a map bijective on sections. -/
theorem bijective_app_comp_iso {f : M ⟶ N} (e : N ≅ P)
    (hf : Function.Bijective (f.val.app (op V))) :
    Function.Bijective ((f ≫ e.hom).val.app (op V)) :=
  (ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation R (op V)).map e.hom)).comp hf

/-- The map given by a section is bijective where the section is a basis. -/
theorem bijective_sectionHom_app (s : M.val.obj (op U)) (h : V ≤ U)
    (hs : Function.Bijective fun a : R.obj.obj (op V) =>
      (a • restrictSection M h s : M.val.obj (op V))) :
    Function.Bijective ((sectionHom U s).val.app (op V)) :=
  (Function.Bijective.of_comp_iff _ (bijective_smul_restrictSection (R := R) U h)).1
    ((congrArg Function.Bijective (funext fun a : R.obj.obj (op V) =>
      (((sectionHom U s).val.app (op V)).hom.map_smul a _).trans
        (congrArg (a • ·) ((restrictSection_app (sectionHom U s) h _).symm.trans
          (congrArg (restrictSection M h) (sectionHom_app U s)))))).mpr hs)

end Ringed

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

variable {m : ℕ} {U : X.left.Opens} (hU : IsAffineOpen U)
  (c : CoordinateSystem k Γ(X.left, U) (Fin m)) (hn : U ≤ dimensionLocus X m)

omit [CharZero k] [Smooth X.hom] in
/-- A map bijective on the sections inside an open carries localising there to its target. -/
theorem isLocalizingOn_of_bijective {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hf : ∀ V ≤ U, Function.Bijective (f.val.app (op V)))
    (hM : ((forgetAction X).obj M).IsLocalizingOn U) :
    ((forgetAction X).obj N).IsLocalizingOn U := by
  have hr : ∀ {V : X.left.Opens} (h : V ≤ U) (t : sectionsModule X M U),
      restrictModule X N h (sectionsMapLinear f U t) =
        sectionsMapLinear f V (restrictModule X M h t) := fun h t =>
    restrictModule_sectionsMapLinear f h t
  refine isLocalizingOn_of_mulOn U (fun g y => ?_) fun g t ht => ?_
  · obtain ⟨z, rfl⟩ := (hf _ (X.left.basicOpen_le g)).2 y
    obtain ⟨j, t, ht⟩ := hM.exists_lift g z
    refine ⟨j, sectionsMapLinear f U t, (hr _ t).trans ?_⟩
    exact (congrArg (sectionsMapLinear f _) ht).trans (sectionsMapLinear_smul f _ _ z)
  · obtain ⟨z, rfl⟩ := (hf U le_rfl).2 t
    have hz : restrictModule X M (X.left.basicOpen_le g) z = 0 :=
      (hf _ (X.left.basicOpen_le g)).1 ((hr _ z).symm.trans (ht.trans
        (map_zero (sectionsMapLinear f (X.left.basicOpen g))).symm))
    obtain ⟨j, hj⟩ := hM.exists_torsion g z hz
    exact ⟨j, (sectionsMapLinear_smul f U _ z).symm.trans
      ((congrArg (sectionsMapLinear f U) hj).trans (map_zero _))⟩

include hU in
/-- A sheaf of sections supported in an affine open is localising there if it has a basis. -/
theorem isLocalizingOn_of_basis {N P : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (s : (sectionsSupportedIn N U).val.obj (op U)) (e : sectionsSupportedIn N U ≅ P)
    (hs : ∀ V (h : V ≤ U), Function.Bijective fun a : (differentialOperatorSheaf X).obj.obj (op V) =>
      (a • restrictSection (sectionsSupportedIn N U) h s :
        (sectionsSupportedIn N U).val.obj (op V))) :
    ((forgetAction X).obj P).IsLocalizingOn U :=
  isLocalizingOn_of_bijective (sectionHom U s ≫ e.hom)
    (fun V h => bijective_app_comp_iso e (bijective_sectionHom_app s h (hs V h)))
    (isLocalizingOn_freeOn U hU)

include hU c hn in
/-- **The dual of the free module on a chart is localising there.** -/
theorem isLocalizingOn_chartDual_freeOn :
    ((forgetAction X).obj ((chartDual X U (-(m : ℤ))).obj
      (op (freeOn (differentialOperatorSheaf X) U)))).IsLocalizingOn U := by
  obtain ⟨e, -⟩ := exists_iso_chartDual_freeOn (X := X) U (-(m : ℤ))
  let T := dualityTarget X
  let s := freeTargetSection hU c hn 1
  refine isLocalizingOn_of_basis hU s e fun V hV => ?_
  let r : (sectionsSupportedIn ((freeTarget X U (dualityComplex X)).X (-(m : ℤ))) U).val.obj
      (op V) → T.val.obj (op V) := fun t => restrictSection T (le_inf hV le_rfl : V ≤ U ⊓ V)
    (show ((dualityComplex X).X (-(m : ℤ))).val.obj (op (U ⊓ V)) from t.1).1
  have hr : Function.Injective r := fun t t' h => Subtype.ext (Subtype.ext
    (((restrictSection_restrictSection T _ _ _).trans (restrictSection_self T _)).symm.trans
      ((congrArg (restrictSection T (inf_le_right : U ⊓ V ≤ V)) h).trans
        ((restrictSection_restrictSection T _ _ _).trans (restrictSection_self T _)))))
  have key : ∀ P : (differentialOperatorSheaf X).obj.obj (op V), r (P • restrictSection _ hV s) =
      (secondFactor X).hom.app (op V) P • restrictSection T hV (dualityGenerator hU c hn) := by
    intro P
    refine (SheafHomComplex.map_smul_action (ψ := secondFactor X) T
      (le_inf hV le_rfl : V ≤ U ⊓ V)
      ((differentialOperatorSheaf X).obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op P)
      _).trans ?_
    refine congrArg₂ (fun r t => ((secondFactor X).hom.app (op V) r • t : T.val.obj (op V))) ?_
      ?_
    · exact (SheafHomComplex.map_map_operators (S := differentialOperatorSheaf X) _ _ P).trans
        (ConcreteCategory.congr_hom ((differentialOperatorSheaf X).obj.map_id (op V)) P)
    · refine (restrictSection_restrictSection T _ _ _).trans
        ((restrictSection_restrictSection T _ _ _).trans ?_)
      refine congrArg (restrictSection T hV) ?_
      exact (congrArg (· • dualityGenerator hU c hn)
        (map_one ((firstFactor X).hom.app (op U)).hom)).trans (one_smul _ _)
  have hk := (congrArg Function.Bijective (funext key)).mpr
    (bijective_secondFactor_smul_dualityGenerator hU c hn hV)
  exact (Function.Bijective.of_comp_iff' ⟨hr, Function.Surjective.of_comp hk.2⟩ _).1 hk

end ClassicalLanglands

end
