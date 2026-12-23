import Canon.AlgebraicTopology.Spectrum.Thom.Pin2
import Canon.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe w v u
open CategoryTheory Limits Pretriangulated MonoidalCategory

noncomputable section
namespace Quaternion

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {H : ℤ → D ⥤ AddCommGrpCat.{w}} {S : TopCat.{0} ⥤ D}

/-- The function `h0`: `h0(4 + 8k + m) = 8k + τ(m) + 1` for `k ≥ 0`, `0 ≤ m ≤ 7`, where
`τ(m) = 0, 1, 2` for `m ∈ {0, 1}, {2, 3, 4}, {5, 6, 7}` (Corollary 2.7); the first cell of
`X(4 + 8k + m)` above the lower-bound line `L(4 + 8k + m) ≥ 8k + τ(m)`. Indexed by `(k, m)`.
See more: hopkins-lin-shi-xu-10-8, Definition 3.2.
Catalogue: ht-def-the-function-h0-marking-the-lower-bound-cell-of-x-m. -/
def mahowaldLowerBoundCell (k : ℕ) (m : Fin 8) : ℤ :=
  8 * k + (if (m : ℕ) < 2 then 0 else if (m : ℕ) < 5 then 1 else 2) + 1

end Quaternion
