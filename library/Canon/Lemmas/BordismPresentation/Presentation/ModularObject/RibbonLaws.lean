/-
The laws of a ribbon object by name.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Mathlib.Tactic.Tauto

/-!
# The laws of a ribbon object

The equations of `ModularObjectData.IsRibbon` by name, so that no proof depends on the order in
which they are conjoined.

* `BordismPresentation.pentagonLaw_of_isRibbon` and its companions: each law of a ribbon object.
* `BordismPresentation.isRibbon_of_laws`: the converse, given both hexagons.
-/

universe w v u₁

open CategoryTheory Bicategory

namespace BordismPresentation

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The pentagon law of a ribbon object. -/
theorem pentagonLaw_of_isRibbon (h : D.IsRibbon) :
    Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The triangle law of a ribbon object. -/
theorem triangleLaw_of_isRibbon (h : D.IsRibbon) :
    Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit D.rightUnit := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The hexagon law of a ribbon object. -/
theorem hexagonLaw_of_isRibbon (h : D.IsRibbon) :
    BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The second hexagon law of a ribbon object. -/
theorem hexagonLaw'_of_isRibbon (h : D.IsRibbon) :
    BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The balance law of a ribbon object. -/
theorem balanceLaw_of_isRibbon (h : D.IsRibbon) :
    BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The twist of a ribbon object is trivial on the unit. -/
theorem twistUnit_of_isRibbon (h : D.IsRibbon) : D.unit ◁ D.twist.hom = 𝟙 _ := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The Rigidity law of a ribbon object. -/
theorem rigidityLaw_of_isRibbon (h : D.IsRibbon) : D.RigidityLaw := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The Ribbon law of a ribbon object. -/
theorem ribbonLaw_of_isRibbon (h : D.IsRibbon) : D.RibbonLaw := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The Biadjoint law of a ribbon object. -/
theorem biadjointLaw_of_isRibbon (h : D.IsRibbon) : D.BiadjointLaw := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The Pivotality law of a ribbon object. -/
theorem pivotalityLaw_of_isRibbon (h : D.IsRibbon) : D.PivotalityLaw := by
  unfold ModularObjectData.IsRibbon at h; tauto

/-- The laws, with both hexagons, make a ribbon object. -/
theorem isRibbon_of_laws (hpent : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc)
    (htri : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit)
    (hhex : BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hhex' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hbal : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (hunit : D.unit ◁ D.twist.hom = 𝟙 _) (hrig : D.RigidityLaw) (hrib : D.RibbonLaw)
    (hbi : D.BiadjointLaw) (hpiv : D.PivotalityLaw) : D.IsRibbon := by
  unfold ModularObjectData.IsRibbon; tauto

end BordismPresentation
