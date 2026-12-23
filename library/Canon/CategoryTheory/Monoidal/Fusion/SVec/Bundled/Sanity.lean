import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

namespace SVecBundledSanity

/-- The sign row: `c_{f,f} = -𝟙`. -/
theorem braiding_odd : (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 _ := SVecFD.braiding_odd

/-- The twist row: `θ_f = -𝟙`. -/
theorem twist_odd : (BalancedCategory.twist SVecFD.odd).hom = -𝟙 _ := SVecFD.twist_odd

/-- `f ≇ 𝟙`. -/
theorem odd_not_iso_unit : IsEmpty (SVecFD.odd ≅ 𝟙_ SVecFD) := SVecFD.odd_not_iso_unit

/-- The unit is simple and `≅ 𝟙` (the smallest case of `simple_iso`). -/
theorem simple_iso_unit : Nonempty (𝟙_ SVecFD ≅ 𝟙_ SVecFD) ∨ Nonempty (𝟙_ SVecFD ≅ SVecFD.odd) :=
  haveI : Simple (𝟙_ SVecFD) := GMat.simple_simpleObj (σ := superSign) 0
  SVecFD.simple_iso _

/-- In `Rep(ℤ/2)` the odd line has self-braiding `+𝟙` (where a sign error shows). -/
theorem repZ2_braiding_odd : (β_ RepZ2FD.odd RepZ2FD.odd).hom = 𝟙 _ := RepZ2FD.braiding_odd

end SVecBundledSanity
