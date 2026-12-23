/-
Tor of quotients of flat modules by flat submodules.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor

/-!
# Tor of quotients of flat modules by flat submodules

A quotient of a flat module by a flat submodule has a flat resolution in two terms.  So tensored
with any module its flat resolutions have no cohomology below degree minus one.

## Main results

* `CochainComplex.exactAt_tensorRight_of_lt_neg_one`
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

variable {A : Type u} [CommRing A] {S : ShortComplex (ModuleCat.{u} A)}

/-- **No higher Tor** for a quotient of a flat module by a flat submodule. -/
theorem exactAt_tensorRight_of_lt_neg_one (hS : S.ShortExact) [Module.Flat A S.X₁]
    [Module.Flat A S.X₂] {G : CochainComplex (ModuleCat.{u} A) ℤ} [G.IsStrictlyLE 0]
    (hG : ∀ p, Module.Flat A (G.X p))
    (ρ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj S.X₃) [QuasiIso ρ] (L : ModuleCat.{u} A)
    {n : ℤ} (hn : n < -1) :
    (((tensorRight L).mapHomologicalComplex _).obj G).ExactAt n := by
  let single := HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0
  let C := mappingCone (single.map S.f)
  let d : C ⟶ single.obj S.X₃ := mappingCone.descShortComplex (S.map single)
  have : QuasiIso d := mappingCone.quasiIso_descShortComplex (hS.map_of_exact single)
  have hzero (i : ℤ) (hi : i ≠ 0) (hi' : i + 1 ≠ 0) : IsZero (C.X i) :=
    IsZero.of_iso (biprod_isZero_iff _ _ |>.2
      ⟨isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₁ _ hi',
        isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₂ _ hi⟩)
      (HomologicalComplex.homotopyCofiber.XIsoBiprod (single.map S.f) i (i + 1) rfl)
  have : C.IsStrictlyLE 0 := by
    rw [isStrictlyLE_iff]
    exact fun i hi => hzero i (by omega) (by omega)
  have hsingle (M : ModuleCat.{u} A) [Module.Flat A M] (i : ℤ) :
      Module.Flat A ((single.obj M).X i) := by
    by_cases hi : i = 0
    · subst hi
      exact Module.Flat.of_linearEquiv (singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
      infer_instance
  have hC (i : ℤ) : Module.Flat A (C.X i) := by
    have := hsingle S.X₁ (i + 1)
    have := hsingle S.X₂ i
    have : Module.Flat A ((single.obj S.X₁).X (i + 1) × (single.obj S.X₂).X i) :=
      Module.Flat.prod_of_flat
    exact Module.Flat.of_linearEquiv
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod (single.map S.f) i (i + 1) rfl) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
  obtain ⟨e⟩ := nonempty_homology_tensorRight_iso ρ hG hC d L n
  rw [exactAt_iff_isZero_homology]
  refine IsZero.of_iso ?_ e
  rw [← exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _
    ((tensorRight L).map_isZero (hzero n (by omega) (by omega)))

end CochainComplex

end
