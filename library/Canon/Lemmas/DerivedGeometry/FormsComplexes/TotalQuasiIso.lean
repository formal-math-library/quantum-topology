import Canon.Lemmas.DerivedGeometry.FormsComplexes.ComplexOver
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FlatTransport

/-!
# Resolutions keep total quasi-isomorphisms over maps of algebras

A map from a complex of simplicial modules to the restriction of one over another simplicial algebra
gives a map of the resolutions.  It is a total quasi-isomorphism when the map of complexes is one.

## Main results

* `DerivedGeometry.ComplexOver.isTotalQuasiIso_toTuples_map`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}

namespace SimplicialModuleTuple

/-- On complexes the map of resolutions over a map of algebras is the identity. -/
theorem flatHom_resolvedScalars (b : ModuleComplex (algebraRing B)) :
    flatHom φ (resolvedScalars φ b) (isHomLift_resolvedScalars φ b) ≫
        (restrictComplex φ).map ((resolutionCounit B).app b) =
      (resolutionCounit A).app ((restrictComplex φ).obj b) :=
  HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (sumPart b n m) (resolvedProj_resolvedScalars φ b n
        (degreeValue ((fibreResolution A).obj ((restrictComplex φ).obj b)) m n x)))

end SimplicialModuleTuple

open SimplicialModuleTuple

/-- **The resolution keeps total quasi-isomorphisms** over maps of algebras. -/
theorem ComplexOver.isTotalQuasiIso_toTuples_map {X Y : ComplexOver k} (f : X ⟶ Y)
    (hf : totalQuasiIsos (algebraRing X.alg) (Hom.map f)) :
    IsTotalQuasiIso ((toTuples k).map f) := by
  let φ : X.alg ⟶ Y.alg := Hom.algHom f
  let g : X.complex ⟶ (restrictComplex φ).obj Y.complex := Hom.map f
  have hlift : (base k).IsHomLift (pushBase φ) ((toTuples k).map f) := by
    have := isHomLift_resolvedScalars φ Y.complex
    have := ((fibreResolution X.alg).map g).2
    exact IsHomLift.comp_lift_id_left (base k) _ (resolvedScalars φ Y.complex)
      ((fibreResolution X.alg).map g).1
  refine isTotalQuasiIso_of_flatHom (X := (fibreResolution X.alg).obj X.complex)
    (Y := (fibreResolution Y.alg).obj Y.complex) ((toTuples k).map f) hlift ?_
  have h₁ := comp_flatHom φ (resolvedScalars φ Y.complex) (isHomLift_resolvedScalars φ Y.complex)
    ((fibreResolution X.alg).map g) hlift
  have h₂ : flatHom φ ((toTuples k).map f) hlift ≫
      (restrictComplex φ).map ((resolutionCounit Y.alg).app Y.complex) =
        (resolutionCounit X.alg).app X.complex ≫ g :=
    (congrArg (· ≫ (restrictComplex φ).map ((resolutionCounit Y.alg).app Y.complex)) h₁.symm).trans
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (flatHom_resolvedScalars Y.complex))).trans
        ((resolutionCounit X.alg).naturality g))
  refine totalQuasiIsos_of_comp_right (totalQuasiIsos_restrictComplex_map φ
    (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit Y.complex))) ?_
  exact h₂.symm ▸ (totalQuasiIsos _).comp_mem _ _
    (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit X.complex)) hf

end DerivedGeometry
