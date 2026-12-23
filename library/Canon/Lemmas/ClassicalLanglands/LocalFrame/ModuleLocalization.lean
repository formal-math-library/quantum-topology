/-
Quasi-coherent D-modules on basic open subsets.
-/
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization

/-!
# Restriction of quasi-coherent D-modules is localisation along frames

For a quasi-coherent `D_X`-module, an affine open with coordinates and a function on it, the
restriction of sections to the basic open subset is a localisation along the frames, so
characteristic varieties of sections restrict.

## Main results

* `DerivedGeometry.isModuleLocalization_restriction`.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The sections of a sheaf of `D_X`-modules on an open. -/
abbrev sectionsModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    Type u :=
  M.val.obj (op U)

omit [CharZero k] in
/-- Sections over `U` form a module over `D_X(U)`. -/
instance instModuleSectionsModule (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) : Module (differentialOperatorsOn X U) (sectionsModule X M U) :=
  inferInstanceAs (Module ((differentialOperatorSheaf X).obj.obj (op U)) (M.val.obj (op U)))

/-- Restriction of sections. -/
def restrictModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U V : X.left.Opens}
    (h : V ≤ U) : sectionsModule X M U →+ sectionsModule X M V where
  toFun s := M.val.map (homOfLE h).op s
  map_zero' := map_zero (M.val.map (homOfLE h).op).hom
  map_add' := map_add (M.val.map (homOfLE h).op).hom

omit [CharZero k] in
theorem restrictModule_smul (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U V : X.left.Opens} (h : V ≤ U) (P : differentialOperatorsOn X U)
    (s : sectionsModule X M U) :
    restrictModule X M h (P • s) = restrictOperators X h P • restrictModule X M h s :=
  (M.val.map (homOfLE h).op).hom.map_smul P s

variable {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (g : Γ(X.left, U))

/-- On an affine open with coordinates, restriction to a basic open subset localises along the
frames. -/
theorem isModuleLocalization_restriction (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hM : ((forgetAction X).obj M).IsQuasicoherent) :
    letI := restrictionAlgebra X (X.left.basicOpen_le g)
    DifferentialFrame.IsModuleLocalization (Submonoid.powers g) (differentialFrameOn X hU c)
      (differentialFrameBasicOpen X hU g c) (restrictOperators X (X.left.basicOpen_le g)).toRingHom
      (restrictModule X M (X.left.basicOpen_le g)) := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have hloc := Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := (forgetAction X).obj M) hU
  refine
    { isLocalization := hU.isLocalization_basicOpen g
      map_coeff := restrictOperators_coeff X hU g c
      map_op := restrictOperators_op X hU g c
      map_smul := restrictModule_smul X M (X.left.basicOpen_le g)
      surj := fun y => ?_
      exists_of_eq_zero := fun m hm => ?_ }
  · obtain ⟨j, t, ht⟩ := hloc.exists_lift g y
    refine ⟨g ^ j, ⟨j, rfl⟩, t, ?_⟩
    rw [coe_differentialFrameOn_coeff, map_pow]
    exact ht.symm
  · obtain ⟨j, hj⟩ := hloc.exists_torsion g m hm
    refine ⟨g ^ j, ⟨j, rfl⟩, ?_⟩
    rw [coe_differentialFrameOn_coeff]
    exact hj

end DerivedGeometry
