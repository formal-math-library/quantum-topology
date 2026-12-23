import Canon.Lemmas.ClassicalLanglands.CurveBridge.DifferentialFibre
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafFunctor
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The de Rham complex is exact in the D-module

On a smooth scheme over a field of characteristic zero a short exact sequence of left D-modules
gives a short exact sequence of de Rham complexes of sheaves, and the sheaves of forms with values
in a flasque module are flasque.

## Main results

* `ClassicalLanglands.shortExact_map_deRhamSheaf`
* `ClassicalLanglands.isFlasque_deRhamSheaf`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The terms of the de Rham complex. -/
def deRhamSheafEvalIso (j : ℕ) :
    deRhamSheaf X ⋙ CochainComplex.Plus.ι _ ⋙ HomologicalComplex.eval _ _ (j : ℤ) ≅
      formsSheaf X j :=
  NatIso.ofComponents
    (fun M => ((deRhamSheafNat X).obj M).extendXIso ComplexShape.embeddingUpNat rfl)
    fun f => by
      refine (congrArg (· ≫ _) (HomologicalComplex.extendMap_f ((deRhamSheafNat X).map f)
        ComplexShape.embeddingUpNat (i := j) rfl)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

/-- There are no forms of negative degree. -/
theorem isZero_deRhamSheaf_X (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {i : ℤ}
    (hi : i < 0) : IsZero (((deRhamSheaf X).obj M).obj.X i) :=
  HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i fun j (hj : (j : ℤ) = i) => by
    omega

variable {X} [CharZero k] [Smooth X.hom]
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}

/-- Forms of one degree are exact in the values. -/
theorem shortExact_map_formsSheaf (hS : S.ShortExact) (j : ℕ) :
    (S.map (formsSheaf X j)).ShortExact := by
  have := preservesHomology_relativeForms_id (X := X) (i := j)
  have h₁ := hS.map_of_exact (forgetAction X)
  have := h₁.mono_f
  have := h₁.epi_g
  have h₂ : ((S.map (forgetAction X)).map (relativeForms (𝟙 X) j)).ShortExact := h₁.map _
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₂ := S.map (formsSheaf X j))
    (Iso.refl ((formsSheaf X j).obj S.X₁)) (Iso.refl ((formsSheaf X j).obj S.X₂))
    (Iso.refl ((formsSheaf X j).obj S.X₃)) ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm))
    (Scheme.Modules.shortExact_map_toConstantScalars (R := CommRingCat.of k) (structureMap X) h₂)

/-- **The de Rham complex is exact in the D-module.** -/
theorem shortExact_map_deRhamSheaf (hS : S.ShortExact) :
    (S.map (deRhamSheaf X ⋙ CochainComplex.Plus.ι _)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  by_cases hi : i < 0
  · have h (M) := isZero_deRhamSheaf_X X M hi
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (h S.X₂)
        mono_f := (h S.X₁).mono _
        epi_g := (h S.X₃).epi _ }
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hi)
    exact ShortComplex.shortExact_of_iso (S.mapNatIso (deRhamSheafEvalIso X j)).symm
      (shortExact_map_formsSheaf hS j)

omit S in
/-- The forms with values in a module with flasque sections are flasque. -/
theorem isFlasque_deRhamSheaf {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ((forgetAction X).obj M).IsFlasque) (i : ℤ) :
    TopCat.Sheaf.IsFlasque (((deRhamSheaf X).obj M).obj.X i) := by
  have hP := isAcyclicClass_isFlasque (k := k) (X := X.left.toTopCat)
  by_cases hi : i < 0
  · exact hP.of_isZero (isZero_deRhamSheaf_X X M hi)
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hi)
    exact hP.of_iso ((deRhamSheafEvalIso X j).app M).symm
      (Scheme.Modules.isFlasque_toConstantScalars (R := CommRingCat.of k) (structureMap X)
        (isFlasque_relativeForms hM))

end ClassicalLanglands

end
