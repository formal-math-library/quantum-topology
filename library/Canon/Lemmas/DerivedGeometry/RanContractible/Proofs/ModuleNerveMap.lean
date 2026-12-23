import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.DerivedGeometry.RanContractible.MapArrows
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.RelativeNerveArrowsFibre

/-!
# The nerve of the modules over one algebra in the family of all modules

A value of a diagram is the fibre of its relative nerve.  In the same way the coherent nerve of the
modules over one algebra is the part of the family of modules over that algebra and the set with one
point.

## Main results

* `InfinityCat.Monadicity.isPullback_valueIncl`: a value is a fibre of the relative nerve.
* `DerivedGeometry.RanContractible.exists_lift_moduleNerveMap`: maps to the family over one algebra
  factor through its modules.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory Limits
  CartesianMonoidalCategory SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.Monadicity

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})

/-- A value is the fibre of the relative nerve over its object. -/
theorem isPullback_valueIncl (X : I) :
    IsPullback (valueIncl F X) (SSet.stdSimplex.isTerminalObj₀.from (F.obj X))
      (Export.relativeNerve.proj F) (SSet.const (objVertex X)) := by
  refine (isPullback_fibre_point (Export.relativeNerve.proj F ≫ 𝟙 _)
    ((𝟙 (nerve I) : nerve I ⟶ nerve I).app _ (objVertex X))).of_iso
    (fibreValueIso F (𝟙 _) X).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine (Category.comp_id _).trans ?_
    exact ((Iso.inv_comp_eq _).2 (show valueIncl F X = valueToFibre F (𝟙 _) X ≫ _ from rfl)).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp
  · simp

end InfinityCat.Monadicity

namespace DerivedGeometry.RanContractible

open CoherentNerve (vertexOf StrictArrows mapOfEnriched)
open InfinityCat.Monadicity (valueIncl objVertex)

variable {k : Type u} [CommRing k]

/-- The modules over one algebra lie over the algebra and the set with one point. -/
theorem moduleNerveMap_proj (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    moduleNerveMap R ≫ moduleFamilyProj k =
      SSet.const (show (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}) _⦋0⦌ from
        (algebraVertex R, InfinityCat.NFin.pt 1)) := by
  have hA : moduleNerveMap R ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) :=
    (congrArg (· ≫ moduleFamilyToAlgebra k) (toModuleCategory_incl R).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (toModuleCategory R ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg
          ((InfinityCat.underlying (modProj (algebraVertex R))).ι ≫ ·)
            (InfinityCat.fibre_ι_comp (moduleFamilyToAlgebra k) _)).trans
              (SSet.comp_const _ _)))).trans (SSet.comp_const _ _)))
  have hN : moduleNerveMap R ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt 1) :=
    (congrArg (· ≫ moduleFamilyToNFin k) (toModuleCategory_incl R).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (toModuleCategory R ≫ ·)
        ((Category.assoc _ _ _).trans (InfinityCat.fibre_ι_comp (modProj (algebraVertex R)) _))).trans
          (SSet.comp_const _ _)))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, moduleFamilyProj, lift_fst, hA, SSet.const_comp]
    rfl
  · rw [Category.assoc, moduleFamilyProj, lift_snd, hN, SSet.const_comp]
    rfl

variable (V W : SemifreeModule (groundAlgebra k).obj) {J : Type (u + 1)} [Category.{u} J]
  (ι : J ⥤ CommDGAlgCat.{u} k) (hι : ∀ j, IsSemifree (ι.obj j))

/-- A map over one algebra and the set with one point factors through its modules. -/
theorem exists_lift_moduleNerveMap (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    {L : SSet.{u + 1}} (g : L ⟶ moduleFamily k)
    (hA : g ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R))
    (hN : g ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt 1)) :
    ∃ h, h ≫ moduleNerveMap R = g := by
  let g₁ : L ⟶ (Mod (algebraVertex R) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift g (InfinityCat.range_le_fibre _ _ _ hA)
  let g₂ : L ⟶ moduleCategory R :=
    SSet.Subcomplex.lift g₁ (InfinityCat.range_le_fibre _ _ _
      (show g₁ ≫ modProj (algebraVertex R) = _ from (Category.assoc _ _ _).symm.trans hN))
  refine ⟨g₂ ≫ (moduleNerveIso R).inv, ?_⟩
  rw [← toModuleCategory_incl R, Category.assoc]
  exact congrArg (g₂ ≫ ·) ((moduleNerveIso R).inv_hom_id_assoc _)

instance mono_moduleNerveMap (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    Mono (moduleNerveMap R) :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    (moduleNerveMap_injective R d)

end DerivedGeometry.RanContractible
