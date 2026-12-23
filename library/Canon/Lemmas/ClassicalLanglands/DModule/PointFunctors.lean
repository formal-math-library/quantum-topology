import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageIdentity
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.DModule.PointModules
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Duality and direct image on the rational point

On the rational point both duality and the direct image along the identity take `D` in degree zero
to itself.

## Main results

* `ClassicalLanglands.RationalPoint.nonempty_duality_unit_iso`
* `ClassicalLanglands.RationalPoint.nonempty_directImage_id_unit_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands.RationalPoint

attribute [local instance] sectionsAlgebra

/-- `D` in degree zero. -/
abbrev operatorsComplex {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit (differentialOperatorSheaf X))

/-- The free sheaf of modules of rank one is the sheaf of rings. -/
def freeModuleUnitIso {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    RelativeBimodule.freeModule R ≅ SheafOfModules.unit R :=
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).app (SheafOfModules.unit R)

variable {X : Over (Spec (CommRingCat.of ℚ))} [Subsingleton X.left] [Nonempty X.left]
  [Smooth X.hom] [HasDerivedCategory.{w} (SheafOfModules.{0} (differentialOperatorSheaf X))]
  (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤))) (hX : dimensionLocus X 0 = ⊤)

include hk hX

/-- **On the rational point `D` is its own dual.** -/
theorem nonempty_duality_unit_iso :
    Nonempty ((duality X).obj (op (operatorsComplex X)) ≅ operatorsComplex X) := by
  let e : (duality X).obj (op (operatorsComplex X)) ≅ DerivedCategory.Q.obj
      ((dualComplexFunctor X (dualityResolution X)).obj
        (op (SheafHomComplex.unitComplex (differentialOperatorSheaf X)))) :=
    (duality X).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).op.symm ≪≫
      (dualityQIso X).app (op (SheafHomComplex.unitComplex (differentialOperatorSheaf X)))
  have h : ∀ j, Nonempty ((DerivedCategory.homologyFunctor _ j).obj
      ((duality X).obj (op (operatorsComplex X))) ≅
        (SheafOfModules.restrictScalars (secondFactor X)).obj
          (sectionsSupportedIn (dualityTarget X) (dualityLocus X j))) := fun j =>
    ⟨(DerivedCategory.homologyFunctor _ j).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
      SheafHomComplex.unitHomologyIso (φ := firstFactor X) (ψ := secondFactor X)
        (fun U => firstFactor_mul_secondFactor X U.unop) (dualityResolution X) (dualityResolutionι X)
        (fun _ _ => rfl) j⟩
  have hzero : ∀ j : ℤ, j ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ j).obj
      ((duality X).obj (op (operatorsComplex X)))) := fun j hj => by
      obtain ⟨i⟩ := h j
      refine IsZero.of_iso (isZero_of_stalkAb _ fun x => ?_) i
      exact isZero_stalkAb_sectionsSupportedIn (dualityTarget X)
        (notMem_dualityLocus (U := ⊤) (m := 0) hX.ge (by simpa using hj) trivial)
  have : ((duality X).obj (op (operatorsComplex X))).IsGE 0 :=
    (DerivedCategory.isGE_iff _ 0).2 fun j hj => hzero j hj.ne
  have : ((duality X).obj (op (operatorsComplex X))).IsLE 0 :=
    (DerivedCategory.isLE_iff _ 0).2 fun j hj => hzero j hj.ne'
  obtain ⟨A, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((duality X).obj (op (operatorsComplex X))) 0
  let a' : A ≅ (DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op (operatorsComplex X))) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso a.symm
  obtain ⟨i⟩ := h 0
  obtain ⟨b⟩ := nonempty_supported_dualityTarget_iso_unit hk hX (L := dualityLocus X 0)
    (top_le_iff.1 (hX.ge.trans (le_dualityLocus_neg (m := 0) le_rfl)))
  exact ⟨a ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (a' ≪≫ i ≪≫ b.symm)⟩

/-- **On the rational point the direct image of `D` along the identity is `D`.** -/
theorem nonempty_directImage_id_unit_iso :
    Nonempty ((directImage (𝟙 X)).obj (operatorsComplex X) ≅ operatorsComplex X) := by
  obtain ⟨a⟩ := nonempty_directImage_id_free (X := X)
  obtain ⟨b⟩ := nonempty_pushforwardModules_id_iso_unit hk hX
  let T := transferBimoduleLeft (𝟙 X)
  exact ⟨(directImage (𝟙 X)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
      (freeModuleUnitIso _).symm) ≪≫ a ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso ((pushforwardModules (𝟙 X)).mapIso
      (T.sheafTensorOnSheaves.mapIso (freeModuleUnitIso _) ≪≫
        T.sheafTensorUnitIso (formRelativeAction (𝟙 X)).isSheaf) ≪≫ b.symm)⟩

omit [Subsingleton X.left] [Smooth X.hom] hk hX in
/-- `D` on one point is not zero. -/
theorem not_isZero_homology_operatorsComplex :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj (operatorsComplex X)) := fun h => by
  have := nontrivial_sections_top (X := X)
  have h' := (IsZero.iff_id_eq_zero _).1
    (h.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm)
  have h1 := congrArg (fun f : SheafOfModules.unit (differentialOperatorSheaf X) ⟶
      SheafOfModules.unit (differentialOperatorSheaf X) =>
    f.val.app (op ⊤) (1 : differentialOperatorsOn X ⊤)) h'
  exact one_ne_zero (α := Γ(X.left, ⊤))
    (congrArg (fun P : differentialOperatorsOn X ⊤ => P.1 ⟨⊤, le_rfl⟩ 1) h1)

omit hk hX

theorem subsingleton_rationalPoint : Subsingleton rationalPoint.left :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℚ))

theorem algebraMap_surjective_rationalPoint :
    Function.Surjective (algebraMap ℚ Γ(rationalPoint.left, ⊤)) := fun a => by
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv q = a :=
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat)
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).2 a
  refine ⟨q, Eq.trans ?_ hq⟩
  exact congrArg (fun φ : ℚ →+* Γ(rationalPoint.left, ⊤) => φ q) (Subsingleton.elim _ _)

end ClassicalLanglands.RationalPoint

end
