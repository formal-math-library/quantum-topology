import Canon.CategoryTheory.Monoidal.Graphical.Pivotal

namespace PrintConvention

open CategoryTheory

#print AutonomousObjTerm
#print AutonomousObjTerm.windingLabels
#print leftDualTensorIso

/-- Selinger's `A**` (`rightDual` twice, Selinger's `A*` being `rightDual`) carries the winding
label `2`, as printed in the source. -/
theorem windingLabels_rightDual_rightDual (x : ℕ) :
    (AutonomousObjTerm.rightDual (.rightDual (.of x))).windingLabels = [(x, 2)] := by
  simp [AutonomousObjTerm.windingLabels]

/-- Selinger's `***B` (`leftDual` three times, Selinger's `*B` being `leftDual`) carries the
winding label `-3`, as printed in the source. -/
theorem windingLabels_leftDual_three (x : ℕ) :
    (AutonomousObjTerm.leftDual (.leftDual (.leftDual (.of x)))).windingLabels = [(x, -3)] := by
  simp [AutonomousObjTerm.windingLabels]

end PrintConvention
