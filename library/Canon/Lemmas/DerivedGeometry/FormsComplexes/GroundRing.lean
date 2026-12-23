import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.TowerForms
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Constants
import Canon.Lemmas.DerivedGeometry.FormsComplexes.OneAlgebra
import Canon.Lemmas.DerivedGeometry.SimplicialModules.GroundLocalisation

/-!
# Semifree modules over the ground ring as simplicial modules

Over a ring that contains the rational numbers the constants in the forms with values in a semifree
module are a quasi-isomorphism.  So over the ground ring the simplicial modules of semifree modules
are a localisation of the semifree modules.

## Main definitions and results

* `DerivedGeometry.SemifreePair.constantForms R`: the constants.
* `DerivedGeometry.SemifreePair.isLocalizationAt_simplicialModule_ground`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential

noncomputable section

namespace DerivedGeometry.SemifreePair

open SimplicialModuleTuple

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The ground ring maps to the cycles of degree zero of forms. -/
abbrev groundToCycles : Prestack.point.groundRing k ⟶ cycleAlgebra R.1 :=
  (Prestack.point.isInitialGroundRing k).to _

variable {R} in
/-- The forms with values in a map of modules, on elements. -/
theorem degreeValue_moduleForms_map {M N : SemifreeModuleCat R.1.obj} (f : M ⟶ N) (m : ℤ)
    (n : SimplexCategoryᵒᵖ) (x : (((moduleForms R).obj M).X m).obj n) :
    ModulePair.degreeValue (forms (⟨R, N⟩ : SemifreePair k)) m n
        ((((moduleForms R).map f).f m).app n x) =
      DGModuleOver.Hom.apply (levelHom (ofHom f.hom) n)
        (ModulePair.degreeValue (forms (⟨R, M⟩ : SemifreePair k)) m n x) :=
  congrArg (fun F : (toComplexes k).obj ((ofModule R).obj M) ⟶
      (toComplexes k).obj ((ofModule R).obj N) =>
    ModulePair.degreeValue (forms (⟨R, N⟩ : SemifreePair k)) m n (ComplexOver.Hom.value F m n x))
    (exists_incl_map_eq_toComplexes f).choose_spec

/-- **The constants in the forms** with values in the modules over one algebra. -/
def constantForms : semifreePieces R.1 ⋙ constantComplexes (CommRingCat.of k) ⟶
    moduleForms R ⋙ restrictComplex (groundToCycles R) where
  app M := ModulePair.constants ((toForms k).app ⟨R, M⟩)
  naturality M N f := HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      refine ModulePair.degreeValue_injective (forms (⟨R, N⟩ : SemifreePair k)) m n ?_
      refine Eq.trans ?_ (degreeValue_moduleForms_map f m n
        (ModulePair.constantValue ((toForms k).app ⟨R, M⟩) m n x)).symm
      exact congrArg (fun F : (ModulePair.ofSemifree k).obj ⟨R, M⟩ ⟶ level ⟨R, N⟩ n =>
        DGModuleOver.Hom.apply F (DGModule.pieceVal _ m x)) (toLevel_levelHom (ofHom f.hom) n).symm)

/-- The constants are a quasi-isomorphism. -/
theorem quasiIso_constantForms_app [Algebra ℚ k] (M : SemifreeModuleCat R.1.obj) :
    QuasiIso ((constantForms R).app M) :=
  ModulePair.quasiIso_constants ((toForms k).app ⟨R, M⟩) (quasiIsomorphisms_toLevel ⟨R, M⟩)

variable (k) in
/-- The cycles of degree zero of the forms over the ground ring are constant. -/
theorem isIso_groundToCycles_ground [Algebra ℚ k] : IsIso (groundToCycles (groundSemifree k)) := by
  have : ∀ n, IsIso ((groundToCycles (groundSemifree k)).app n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_algebraMap_zeroCycles_groundAlgebra (k := k) n)
  exact NatIso.isIso_of_isIso_app _

variable (k) in
/-- **Over the ground ring the simplicial modules of semifree modules are their localisation** at
the quasi-isomorphisms. -/
theorem isLocalizationAt_simplicialModule_ground [Algebra ℚ k] :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj))
      (nerveMap (simplicialModule (groundSemifree k)) ≫ fibreUnit _) :=
  have := isIso_groundToCycles_ground k
  isLocalizationAt_nerveMap_fibreUnit_of_constantPieces (asIso (groundToCycles (groundSemifree k)))
    (moduleForms (groundSemifree k)) (constantForms (groundSemifree k))
    fun M => quasiIso_le_totalQuasiIsos _ (quasiIso_constantForms_app (groundSemifree k) M)

end DerivedGeometry.SemifreePair

end
