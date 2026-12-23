import Canon.ClassicalLanglands.DModule.Linear
import Canon.ClassicalLanglands.DModule.Resolution

/-!
# The constants in the differential operators

The constants of a scheme over a ring `k`, as a map from the constant presheaf of rings `k` to
`D_X`. Derived tensor products over `D_X` are computed by resolutions induced along it.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k]

/-- The constants as a map `k → D_X` of presheaves of rings. -/
def constantsHom (X : Over (Spec (CommRingCat.of k))) :
    constRing X.left.toTopCat k ⟶ (differentialOperatorSheaf X).obj where
  app U := RingCat.ofHom (constantOperator X U)
  naturality _ _ i := RingCat.hom_ext (RingHom.ext fun c => (map_constantOperator i c).symm)

end ClassicalLanglands
