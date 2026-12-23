/-
Data in the double delooping of `ℤ/4` without the Modularity or the Pivotality relations.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.DeloopData

/-!
# Modularity and Pivotality do not follow from the other relations

In the double delooping of `ℤ/4`, take data all of whose 2-cells have the value `0` except for the
daggers.  All the relations of a modular object hold, except that Pivotality and Modularity each
ask for an equation between the values of `ε†` and `μ†`.

* `CategoryTheory.Bicategory.DeloopFour.daggerData a b`: the data with the values `a`, `b`.
* `CategoryTheory.Bicategory.DeloopFour.pivotalityLaw_daggerData_iff`: Pivotality is `a + b = 0`.
* `CategoryTheory.Bicategory.DeloopFour.modularityLaw_daggerData_iff`: Modularity is `a = b`.
-/

namespace CategoryTheory.Bicategory.DeloopFour

/-- The data on the object of the double delooping of `ℤ/4` whose daggers `ε†` and `μ†` have the
values `a` and `b` and whose daggers `η†` and `ν†` have the opposite values; the other 2-cells have
the value `0`. -/
def daggerData (a b : ZMod 4) : ModularObjectData (symMonBicat 0 0 0) :=
  FurtherTheorems.CauchyTarget.deloopData 0 0 a b

/-- The data satisfy all the relations of a modular object other than Pivotality and Modularity. -/
theorem laws_daggerData (a b : ZMod 4) :
    letI N := symMonBicat 0 0 0
    letI D := daggerData a b
    Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc ∧
      Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit D.rightUnit ∧
      BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid ∧
      BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid ∧
      BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist ∧
      BalancedPseudomonoid.TwistUnitLaw D.unit D.twist ∧
      D.RigidityLaw ∧ D.RibbonLaw ∧ D.BiadjointLaw := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩ <;> revert a b
  · unfold ModularObjectData.RigidityLaw
    decide +kernel
  · unfold ModularObjectData.BiadjointLaw
    decide +kernel

/-- The data satisfy the Pivotality relations exactly when the values of `ε†` and `μ†` are
opposite. -/
theorem pivotalityLaw_daggerData_iff (a b : ZMod 4) :
    (daggerData a b).PivotalityLaw ↔ a + b = 0 := by
  revert a b
  unfold ModularObjectData.PivotalityLaw
  decide +kernel

/-- The data satisfy the Modularity relations exactly when the values of `ε†` and `μ†` are
equal. -/
theorem modularityLaw_daggerData_iff (a b : ZMod 4) : (daggerData a b).ModularityLaw ↔ a = b := by
  revert a b
  unfold ModularObjectData.ModularityLaw
  decide +kernel

/-- The data satisfy the relations of the ribbon presentation exactly when the values of `ε†` and
`μ†` are opposite. -/
theorem isRibbon_daggerData_iff (a b : ZMod 4) : (daggerData a b).IsRibbon ↔ a + b = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := laws_daggerData a b
  exact ⟨fun h => (pivotalityLaw_daggerData_iff a b).1 h.2.2.2.2.2.2.2.2.2, fun h =>
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, (pivotalityLaw_daggerData_iff a b).2 h⟩⟩

end CategoryTheory.Bicategory.DeloopFour
