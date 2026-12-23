import Canon.Algebra.Category.ModuleCat.Stable
import Canon.Algebra.Category.ModuleCat.Stable.Sanity
import Mathlib.Algebra.Field.Rat

namespace HT.Witnesses.Algebra.Category.ModuleCat.Stable

/-- The rational numbers form a quasi-Frobenius ring: a right `ℚ`-module is projective exactly
when it is injective (both always hold, `ℚ` being a field). -/
theorem rat : IsQuasiFrobeniusRing ℚ :=
  IsQuasiFrobeniusRing.of_divisionRing ℚ

end HT.Witnesses.Algebra.Category.ModuleCat.Stable

