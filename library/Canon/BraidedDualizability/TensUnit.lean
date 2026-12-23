/-
The unit object of the Morita 3-category of tensor categories.
-/
import Canon.PrTensor.Cells

/-!
# The unit object of Tens

* `BraidedDualizability.tensUnit k`: the tensor category `Vect` of all vector spaces over `k`,
  the unit object of the symmetric monoidal Morita 3-category `Tens`.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

/-- The unit object of `Tens`: the category `Vect` of all vector spaces over `k`, with the
tensor product over `k`. It is the tensor category underlying the braided tensor category
that is the unit object of `BrTens`.

See more: brochier-jordan-snyder-dualizability p.29 -/
def tensUnit (k : Type u) [Field k] : TensCat k :=
  (BrTensCat.vect k).toTensCat

end BraidedDualizability
