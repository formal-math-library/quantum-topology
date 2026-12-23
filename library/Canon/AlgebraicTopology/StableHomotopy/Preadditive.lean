import Canon.AlgebraicTopology.StableHomotopy.Additive

/-!
# The homotopy category of spectra is preadditive

The sets `[X, Y] = ho S(X, Y)` of homotopy classes of maps of spectra are abelian groups, and
composition is additive in both variables.  The instance below records this.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The homotopy category of spectra is preadditive: the sets of morphisms are the abelian
groups of homotopy classes of maps of spectra, and composition is additive in both variables. -/
noncomputable instance : Preadditive HomotopyCategory.{u} where
  homGroup A B := homotopyClassesAddCommGroup A B
  add_comp _ _ _ f g φ := hoAdd_comp φ f g
  comp_add _ _ B v f g := comp_hoAdd (ofHo B) v f g

end SequentialSpectrum
