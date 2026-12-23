import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Sanity

universe w v u
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace Quaternion
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {H : ℤ → D ⥤ AddCommGrpCat.{w}}
  {S : TopCat.{0} ⥤ D}

/-- On the regime `n ≥ 1`, `cellShiftStep n` takes these values, read as the first bullet
`h(n, n - 1, l)` of the definition: at `n = 2`, `1 ↦ 0`
(`l + n ≡ 3`), `2 ↦ 1` (`l + n ≡ 0`), `0 ↦ 0` (otherwise), `∞ ↦ ∞`; at `n = 1`, `-1 ↦ -2`.
Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShiftStep_values :
    cellShiftStep 2 ((1 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) ∧
      cellShiftStep 2 ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) ∧
      cellShiftStep 2 ((0 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) ∧
      cellShiftStep 2 ⊤ = ⊤ ∧
      cellShiftStep 1 ((-1 : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by
  decide

/-- Off the regime: the step at `n = 0` would be `h(0, -1, l)`, which Definition 3.1 does not
define (`n - 1 = -1 < 0`); `cellShiftStep 0` returns the formula's
value there (`0 ↦ -1`, `1 ↦ 1`). `cellShift` never meets it (each step of `cellShift` is
`cellShiftStep (m + 1)`).
Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShiftStep_zero_offRegime :
    cellShiftStep 0 ((0 : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) ∧
      cellShiftStep 0 ((1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := by
  decide

/-- Off the regime `m > n`: for `m ≤ n`, `cellShift m n l = l` (at `m = n` the walk of no step;
for `m < n` a fallback value that Definition 3.1 does not define).
Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShift_offRegime (m n : ℕ) (l : WithTop ℤ) (h : m ≤ n) : cellShift m n l = l := by
  cases m with
  | zero => rfl
  | succ k => rw [cellShift.eq_2, if_neg (by omega)]

/-- On the regime, one step `h(n + 1, n, l)` is `cellShiftStep (n + 1) l`, the first bullet at the
index `n + 1 ≥ 1`. Each step of `cellShift` is
`cellShiftStep (m + 1)`, so it meets `cellShiftStep` only at indices `≥ 1`.
Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShift_succ_self (n : ℕ) (l : WithTop ℤ) :
    cellShift (n + 1) n l = cellShiftStep (n + 1) l := by
  rw [cellShift.eq_2, if_pos le_rfl, cellShift_offRegime n n _ le_rfl]

end Quaternion
end
