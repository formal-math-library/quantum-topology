/-
The line as a sector of the trivial net.
-/
import Canon.ConformalNet.Defect
import Canon.ConformalNet.Sector
import Canon.ConformalNet.Trivial
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# The line as a sector

The complex line, with the numbers acting by multiplication on every interval, is a sector between
identity defects of the trivial net.

## Main definitions

* `ConformalNet.ZeroDefect.lineSector₀`: the line.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule

noncomputable section

namespace ConformalNet.ZeroDefect

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- Scalar actions commute. -/
theorem act_comm (x y : scalar.toStarSubalgebra) : act ℂ x * act ℂ y = act ℂ y * act ℂ x := by
  rw [← map_mul, ← map_mul, mul_comm' x y]

/-- The line as the vacuum sector of the trivial identity defect. -/
def lineSector₀ : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity
    Net.trivial) where
  space := ℂ
  white _ _ := act ℂ
  black _ _ := act ℂ
  upper _ _ := act ℂ
  lower _ _ := act ℂ
  white_normal _ _ := isNormalMap_act ℂ
  black_normal _ _ := isNormalMap_act ℂ
  upper_normal _ _ := isNormalMap_act ℂ
  lower_normal _ _ := isNormalMap_act ℂ
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ _ := rfl
  upper_black _ _ _ _ := rfl
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ x y := act_comm x y
  black_black_comm _ _ _ x y := act_comm x y
  white_black_comm _ _ x y := act_comm x y
  white_upper_comm _ _ _ x y := act_comm x y
  black_upper_comm _ _ _ x y := act_comm x y
  white_lower_comm _ _ _ x y := act_comm x y
  black_lower_comm _ _ _ x y := act_comm x y
  upper_lower_comm _ _ _ _ x y := act_comm x y

end ConformalNet.ZeroDefect
