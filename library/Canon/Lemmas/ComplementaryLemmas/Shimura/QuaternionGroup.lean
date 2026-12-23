import Canon.AlgebraicGeometry.Shimura.KottwitzTriple
import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionUnits

/-!
# The units of the Hamilton quaternions as an anisotropic group

The group scheme `A ↦ ℍ[A]ˣ` is anisotropic modulo its centre over an ordered field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGroup

namespace ComplementaryLemmas.QuaternionGroup

/-- **The units of the quaternions are anisotropic modulo their centre** over an ordered field. -/
theorem isAnisotropicModCentre_units {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsAnisotropicModCentre (units K) := commute_cocharacter

/-- The units of the rational quaternions are anisotropic modulo their centre over the reals. -/
theorem isAnisotropicModCentre_real : IsAnisotropicModCentre (restrictScalars ℚ ℝ ⋙ units ℚ) :=
  isAnisotropicModCentre_units (K := ℝ)

end ComplementaryLemmas.QuaternionGroup
