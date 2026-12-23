import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.Topology.Sheaves.Presheaf

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The probe: a presheaf on the one-point space with values in the poset category `ℕ`. -/
def constPresheafNatThree : TopCat.Presheaf ℕ (TopCat.of PUnit.{u + 1}) :=
  (Functor.const _).obj 3

/-- Its value on the whole space is the number `3`. -/
theorem constPresheafNatThree_obj_top :
    constPresheafNatThree.{u}.obj (Opposite.op ⊤) = 3 :=
  rfl

end AlgebraicGeometry
