import Canon.Lemmas.DerivedGeometry.ModulePairs.Forms
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.ConstantForms
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.HomotopicRestriction

/-!
# Quasi-isomorphisms of commutative dg algebras with a module

A map of pairs is a quasi-isomorphism when its maps of algebras and of modules are.  The constants
in the forms on a simplex are one, and so is the resolution of the forms.

## Main definitions and results

* `DerivedGeometry.ModulePair.quasiIsomorphisms k`
* `DerivedGeometry.SemifreePair.quasiIsomorphisms k`
* `DerivedGeometry.SemifreePair.toLevel_mem_quasiIsomorphisms`
* `DerivedGeometry.SemifreePair.resolutionMap_mem_quasiIsomorphisms`
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace ModulePair

variable (k) in
/-- The maps of pairs that are quasi-isomorphisms of algebras and of modules. -/
def quasiIsomorphisms : MorphismProperty (ModulePair k) := fun X _ f =>
  IsHomologyBijective (algMap f) ∧ DGModule.quasiIsomorphisms X.alg.obj (DGModuleOver.Hom.map f)

instance : (quasiIsomorphisms k).HasTwoOutOfThreeProperty where
  comp_mem {X _ _} f g hf hg := ⟨hf.1.trans hg.1, (DGModule.quasiIsomorphisms X.alg.obj).comp_mem
    (DGModuleOver.Hom.map f) (DGModule.restrictHom _ (DGModuleOver.Hom.map g)) hf.2 hg.2⟩
  of_postcomp {X _ _} f g hg hfg := ⟨IsHomologyBijective.of_trans hg.1 hfg.1,
    (DGModule.quasiIsomorphisms X.alg.obj).of_postcomp (DGModuleOver.Hom.map f)
      (DGModule.restrictHom (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map g))
      (DGModule.quasiIsomorphisms_restrictHom _ hg.2) hfg.2⟩
  of_precomp {X _ _} f g hf hfg := ⟨hf.1.of_comp_left hfg.1,
    (DGModule.quasiIsomorphisms X.alg.obj).of_precomp
      (DGModuleOver.Hom.map f) (DGModule.restrictHom _ (DGModuleOver.Hom.map g)) hf.2 hfg.2⟩

end ModulePair

namespace SemifreePair

variable (k) in
/-- The maps of semifree pairs that are quasi-isomorphisms of algebras and of modules. -/
def quasiIsomorphisms : MorphismProperty (SemifreePair k) :=
  (ModulePair.quasiIsomorphisms k).inverseImage (ModulePair.ofSemifree k)

variable [Algebra ℚ k] (X : SemifreePair k) {m m' : SimplexCategoryᵒᵖ}

/-- The constants in the forms on a simplex are a quasi-isomorphism. -/
theorem toLevel_mem_quasiIsomorphisms (m : SimplexCategoryᵒᵖ) :
    ModulePair.quasiIsomorphisms k (X.toLevel m) :=
  ⟨isHomologyBijective_constants X.alg.1 m.unop.len,
    DGModule.quasiIsomorphisms_toBaseChangeHom_of_isHomologyBijective
      (f := (constIncl X.alg.1).app m) (isHomologyBijective_constants X.alg.1 m.unop.len) X.module⟩

/-- The restrictions of the forms along maps of simplices are quasi-isomorphisms. -/
theorem levelMap_mem_quasiIsomorphisms (θ : m ⟶ m') :
    ModulePair.quasiIsomorphisms k (X.levelMap θ) :=
  (ModulePair.quasiIsomorphisms k).of_precomp (X.toLevel m) _ (X.toLevel_mem_quasiIsomorphisms m)
    (by
      rw [toLevel_levelMap]
      exact X.toLevel_mem_quasiIsomorphisms m')

/-- The resolution of the forms on a simplex is a quasi-isomorphism. -/
theorem resolutionMap_mem_quasiIsomorphisms (m : SimplexCategoryᵒᵖ) :
    ModulePair.quasiIsomorphisms k (X.level m).resolutionMap := by
  refine ⟨?_, ?_⟩
  · exact isHomologyBijective_resolutionProj_of_exact fun j hj =>
      exists_tensorForms_primitive_of_neg (fun i hi a ha =>
        (Submodule.eq_bot_iff _).1 (X.alg.2.deg_eq_bot i hi) a ha) m.unop j hj
  · exact (DGModuleOver.isAcyclicSurjection_resolutionMap
      (X.level m).overResolution.toDGModuleOver).quasiIsomorphisms

end SemifreePair

end DerivedGeometry
