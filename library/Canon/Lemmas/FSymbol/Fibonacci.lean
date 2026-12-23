/-
The Fibonacci F- and R-symbols: fusion rules `τ ⊗ τ = 1 ⊕ τ` on the labels `Fin 2`
(`0` the unit, `1 = τ`), the F-symbols with the single non-trivial block
`F^{τττ}_τ = [[a, b], [b, -a]]` (`a = φ⁻¹`, `b² = a`), and the R-symbols `R^{ττ}_1`, `R^{ττ}_τ`.
The pentagon equation holds over any field with `b² = a`, `a² + a = 1`; the hexagon equation
holds for `a = z - z⁴ - 1`, `R^{ττ}_1 = z⁶`, `R^{ττ}_τ = z³` with `z` a primitive tenth root of
unity, and for the inverse R-symbols `z⁴`, `z⁷`.  All equations are checked label by label.
Over the complex numbers the parameters are the primitive tenth root of unity `ζ = e^{πi/5}`
and the positive square root of the inverse golden ratio `φ⁻¹ = ζ - ζ⁴ - 1`.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Canon.Lemmas.FSymbol.Basic
import Canon.Lemmas.FSymbol.Hexagon

namespace FSymbol.Fibonacci

/-- The Fibonacci fusion rules on `Fin 2`: `fusion s t u` says that `u` occurs in `s ⊗ t`,
where `0` is the unit and `1 ⊗ 1 = 0 ⊕ 1`. -/
def fusion (s t u : Fin 2) : Prop := (s = 1 ∧ t = 1) ∨ u = s + t

instance fusion.decidable (s t u : Fin 2) : Decidable (fusion s t u) := by
  unfold fusion; infer_instance

/-- The Fibonacci fusion rules are symmetric in the two factors. -/
theorem fusion_symm {s t u : Fin 2} (h : fusion s t u) : fusion t s u := by
  revert h; fin_cases s <;> fin_cases t <;> fin_cases u <;> decide

variable {k : Type*} [Field k]

/-- The Fibonacci F-symbols with parameters `a`, `b`: the block `F^{τττ}_τ` is
`[[a, b], [b, -a]]` (rows and columns indexed by the channels `0`, `1`), every other admissible
entry is `1`, and the entries at non-admissible labels are `0`. -/
def fSymbol (a b : k) (s t u v x y : Fin 2) : k :=
  if fusion s t x ∧ fusion x u v ∧ fusion t u y ∧ fusion s y v then
    if s = 1 ∧ t = 1 ∧ u = 1 ∧ v = 1 then
      if x = 0 ∧ y = 0 then a else if x = 1 ∧ y = 1 then -a else b
    else 1
  else 0

/-- The F-symbols of the inverse associator: every block of `fSymbol` is symmetric and is its
own inverse, so these are the same numbers with the two channels exchanged. -/
def fSymbolInv (a b : k) (s t u v y x : Fin 2) : k := fSymbol a b s t u v x y

/-- The Fibonacci R-symbols with parameters `r₁ = R^{ττ}_1` and `r₂ = R^{ττ}_τ`; the other
admissible entries are `1`. -/
def rSymbol (r₁ r₂ : k) (s t u : Fin 2) : k :=
  if fusion s t u then
    if s = 1 ∧ t = 1 then (if u = 0 then r₁ else r₂) else 1
  else 0

/-- The Fibonacci F-symbols vanish outside the admissible labels. -/
theorem supported (a b : k) : Supported fusion (fSymbol a b) := by
  intro s t u v x y h
  unfold fSymbol at h
  by_contra hn
  exact h (if_neg hn)

set_option maxHeartbeats 8000000 in
/-- The Fibonacci F-symbols satisfy the pentagon equation when `b² = a` and `a² + a = 1`. -/
theorem pentagon (a b : k) (hb : b * b = a) (ha : a * a + a = 1) :
    Pentagon (fSymbol a b) := by
  intro s t u w v x y q p
  fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases w <;> fin_cases v <;>
    fin_cases x <;> fin_cases y <;> fin_cases q <;> fin_cases p <;>
    simp [fSymbol, fusion, Fin.sum_univ_two] <;> grind

/-- Every block of Fibonacci F-symbols is inverted by its transpose. -/
theorem isInverse (a b : k) (hb : b * b = a) (ha : a * a + a = 1) :
    IsInverse fusion (fSymbol a b) (fSymbolInv a b) := by
  constructor
  · intro s t u v x x'
    fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;>
    fin_cases x <;> fin_cases x' <;>
    simp [fSymbol, fSymbolInv, fusion, Fin.sum_univ_two] <;> grind
  · intro s t u v y y'
    fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;>
    fin_cases y <;> fin_cases y' <;>
    simp [fSymbol, fSymbolInv, fusion, Fin.sum_univ_two] <;> grind

/-- The Fibonacci F-symbols are triangle-normalised with respect to the unit label `0`. -/
theorem normalized (a b : k) : Normalized fusion 0 (fSymbol a b) := by
  intro s t v h
  fin_cases s <;> fin_cases t <;> fin_cases v <;> simp [fSymbol, fusion] at h ⊢

/-- The first hexagon equation for the Fibonacci symbols at a primitive tenth root of unity `z`:
`a = z - z⁴ - 1`, `R^{ττ}_1 = z⁶`, `R^{ττ}_τ = z³`. -/
theorem hexagonForward (z b : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0)
    (hb : b * b = z - z ^ 4 - 1) :
    HexagonForward (fSymbol (z - z ^ 4 - 1) b) (rSymbol (z ^ 6) (z ^ 3)) := by
  intro s t u v x w
  fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;>
    fin_cases x <;> fin_cases w <;>
    simp [fSymbol, rSymbol, fusion, Fin.sum_univ_two] <;> grind

/-- The first hexagon equation for the Fibonacci symbols with the inverse R-symbols
`R^{ττ}_1 = z⁴`, `R^{ττ}_τ = z⁷`: the second hexagon identity of the braiding. -/
theorem hexagonForward_inv (z b : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0)
    (hb : b * b = z - z ^ 4 - 1) :
    HexagonForward (fSymbol (z - z ^ 4 - 1) b) (rSymbol (z ^ 4) (z ^ 7)) := by
  intro s t u v x w
  fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;>
    fin_cases x <;> fin_cases w <;>
    simp [fSymbol, rSymbol, fusion, Fin.sum_univ_two] <;> grind

/-- For a root `z` of the tenth cyclotomic polynomial, `a = z - z⁴ - 1` satisfies
`a² + a = 1`: it is the inverse golden ratio. -/
theorem invPhi_sq_add (z : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) :
    (z - z ^ 4 - 1) * (z - z ^ 4 - 1) + (z - z ^ 4 - 1) = 1 := by
  grind

/-- The R-symbols at `z⁶`, `z³` are inverted by those at `z⁴`, `z⁷`, for `z⁵ = -1`. -/
theorem isInverseBraiding (z : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) :
    IsInverseBraiding fusion (rSymbol (z ^ 6) (z ^ 3)) (rSymbol (z ^ 4) (z ^ 7)) := by
  intro s t u
  fin_cases s <;> fin_cases t <;> fin_cases u <;>
    simp [rSymbol, fusion] <;> grind

/-! ### The complex parameters -/

section Complex

open Complex

/-- The primitive tenth root of unity `e^{πi/5}`. -/
noncomputable def zeta : ℂ := exp (Real.pi * I / 5)

/-- `ζ⁵ = -1`. -/
theorem zeta_pow_five : zeta ^ 5 = -1 := by
  rw [zeta, ← exp_nat_mul]
  have : ((5 : ℕ) : ℂ) * (Real.pi * I / 5) = Real.pi * I := by push_cast; ring
  rw [this, exp_pi_mul_I]

/-- `ζ` has real part `cos (π / 5)` and imaginary part `sin (π / 5)`. -/
theorem zeta_eq : zeta = (Real.cos (Real.pi / 5) : ℂ) + (Real.sin (Real.pi / 5) : ℂ) * I := by
  rw [zeta]
  have : (Real.pi : ℂ) * I / 5 = ((Real.pi / 5 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- `ζ ≠ -1`. -/
theorem zeta_ne_neg_one : zeta ≠ -1 := by
  intro h
  have him := congrArg Complex.im h
  rw [zeta_eq] at him
  have hpos : 0 < Real.sin (Real.pi / 5) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have := Real.pi_pos; linarith
  have h2 : ((Real.cos (Real.pi / 5) : ℂ) + (Real.sin (Real.pi / 5) : ℂ) * I).im
      = Real.sin (Real.pi / 5) := by
    rw [add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [h2] at him
  simp at him
  linarith

/-- `ζ` is a root of the tenth cyclotomic polynomial. -/
theorem zeta_cyclotomic : zeta ^ 4 - zeta ^ 3 + zeta ^ 2 - zeta + 1 = 0 := by
  have h : (zeta + 1) * (zeta ^ 4 - zeta ^ 3 + zeta ^ 2 - zeta + 1) = 0 := by
    have := zeta_pow_five
    linear_combination this
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd (eq_neg_of_add_eq_zero_left h1) zeta_ne_neg_one
  · exact h1

/-- The inverse golden ratio as a real number: `ζ - ζ⁴ - 1 = 2 cos (π / 5) - 1`. -/
theorem zeta_invPhi : zeta - zeta ^ 4 - 1 = ((2 * Real.cos (Real.pi / 5) - 1 : ℝ) : ℂ) := by
  have h5 := zeta_pow_five
  have hne : zeta ≠ 0 := by
    intro h0; rw [h0] at h5; norm_num at h5
  have hinv : zeta ^ 4 = -zeta⁻¹ := by
    field_simp
    linear_combination h5
  have hconj : zeta⁻¹ = (Real.cos (Real.pi / 5) : ℂ) - (Real.sin (Real.pi / 5) : ℂ) * I := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hne, zeta_eq]
    have hcs : ((Real.cos (Real.pi / 5) : ℂ)) ^ 2 + ((Real.sin (Real.pi / 5) : ℂ)) ^ 2 = 1 := by
      rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.cos_sq_add_sin_sq, ofReal_one]
    linear_combination hcs - (Real.sin (Real.pi / 5) : ℂ) ^ 2 * I_sq
  rw [hinv, sub_neg_eq_add, hconj, zeta_eq]
  push_cast
  ring

/-- The inverse golden ratio `2 cos (π / 5) - 1` is positive. -/
theorem invPhi_pos : 0 < 2 * Real.cos (Real.pi / 5) - 1 := by
  rw [Real.cos_pi_div_five]
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The positive square root of the inverse golden ratio, as a complex number. -/
noncomputable def sqrtInvPhi : ℂ := ((Real.sqrt (2 * Real.cos (Real.pi / 5) - 1) : ℝ) : ℂ)

/-- `sqrtInvPhi² = ζ - ζ⁴ - 1`. -/
theorem sqrtInvPhi_mul_self : sqrtInvPhi * sqrtInvPhi = zeta - zeta ^ 4 - 1 := by
  rw [zeta_invPhi, sqrtInvPhi, ← ofReal_mul, Real.mul_self_sqrt invPhi_pos.le]

end Complex

end FSymbol.Fibonacci
