import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.VanishingLine
import Mathlib.Tactic.IntervalCases

namespace SteenrodAlgebra

/-- `P` takes the source's values at `k = 0` and `k = -1`: `P(0..3) = 0, 1, 2, 4` and
`P(-4..-1) = -8, -7, -6, -4`.
Catalogue: ht-not-vanishing-line-function-p-s. -/
theorem adamsBoundP_values :
    adamsBoundP 0 = 0 ∧ adamsBoundP 1 = 1 ∧ adamsBoundP 2 = 2 ∧ adamsBoundP 3 = 4 ∧
      adamsBoundP (-4) = -8 ∧ adamsBoundP (-3) = -7 ∧ adamsBoundP (-2) = -6 ∧
      adamsBoundP (-1) = -4 := by
  decide

/-- `P` is 4-periodic up to a shift by 8: `P(s + 4) = P(s) + 8` for every integer `s`.
Catalogue: ht-not-vanishing-line-function-p-s. -/
theorem adamsBoundP_add_four (s : ℤ) : adamsBoundP (s + 4) = adamsBoundP s + 8 := by
  unfold adamsBoundP
  have h : (s + 4) % 4 = s % 4 := by omega
  have h' : (s + 4) / 4 = s / 4 + 1 := by omega
  rw [h, h']
  split_ifs <;> omega

/-- The vanishing line has slope `1/2`: `2s - 2 ≤ P(s) ≤ 2s` for every integer `s`.
Catalogue: ht-not-vanishing-line-function-p-s. -/
theorem adamsBoundP_bounds (s : ℤ) : 2 * s - 2 ≤ adamsBoundP s ∧ adamsBoundP s ≤ 2 * s := by
  unfold adamsBoundP
  split_ifs <;> omega

/-- `F` and `G` are `+∞` exactly for `s ≤ -5`.
Catalogue: ht-not-bounding-functions-f-s-and-g-s. -/
theorem adamsBoundFG_eq_top_iff (s : ℤ) :
    (adamsBoundF s = ⊤ ↔ s ≤ -5) ∧ (adamsBoundG s = ⊤ ↔ s ≤ -5) := by
  unfold adamsBoundF adamsBoundG
  split_ifs <;> simp_all only [WithTop.coe_ne_top, false_iff, not_le, and_self]

/-- `F` and `G` take the source's values where they differ: `F(2) = 6`, `G(2) = 10`,
`F(4) = 18`, `G(4) = 23`, `F(5) = 21`, `G(5) = 25`; and `F(6) = G(6) = 33`, `F(-4) = -8`.
Catalogue: ht-not-bounding-functions-f-s-and-g-s. -/
theorem adamsBoundFG_values :
    adamsBoundF 2 = ((6 : ℤ) : WithTop ℤ) ∧ adamsBoundG 2 = ((10 : ℤ) : WithTop ℤ) ∧
      adamsBoundF 4 = ((18 : ℤ) : WithTop ℤ) ∧ adamsBoundG 4 = ((23 : ℤ) : WithTop ℤ) ∧
      adamsBoundF 5 = ((21 : ℤ) : WithTop ℤ) ∧ adamsBoundG 5 = ((25 : ℤ) : WithTop ℤ) ∧
      adamsBoundF 6 = ((33 : ℤ) : WithTop ℤ) ∧ adamsBoundG 6 = ((33 : ℤ) : WithTop ℤ) ∧
      adamsBoundF (-4) = ((-8 : ℤ) : WithTop ℤ) := by
  decide

/-- The isomorphism range lies in the surjectivity range: `F(s) ≤ G(s)` for every `s`.
Catalogue: ht-not-bounding-functions-f-s-and-g-s. -/
theorem adamsBoundF_le_G (s : ℤ) : adamsBoundF s ≤ adamsBoundG s := by
  unfold adamsBoundF adamsBoundG
  split_ifs with h₁ h₂
  · exact le_rfl
  · have : -4 ≤ s := by omega
    exact WithTop.coe_le_coe.mpr (by interval_cases s <;> decide)
  · exact le_rfl

/-- `H` and `I` take the source's values: `H(-4) = I(-4) = -8`, `H(-5) = -7`, `H(-3) = -8`,
`I(-3) = -7`, `H(1) = 1`, `I(1) = 7`, `H(6) = 25`, `I(6) = 33`, `H(7) = 33`, `I(7) = 38`.
Catalogue: ht-not-bounding-functions-h-s-and-i-s. -/
theorem adamsBoundHI_values :
    adamsBoundH (-4) = -8 ∧ adamsBoundI (-4) = -8 ∧ adamsBoundH (-5) = -7 ∧
      adamsBoundH (-3) = -8 ∧ adamsBoundI (-3) = -7 ∧ adamsBoundH 1 = 1 ∧ adamsBoundI 1 = 7 ∧
      adamsBoundH 6 = 25 ∧ adamsBoundI 6 = 33 ∧ adamsBoundH 7 = 33 ∧ adamsBoundI 7 = 38 := by
  decide

/-- The isomorphism range lies in the surjectivity range: `H(s) ≤ I(s)`, with `I(s) = H(s) + 5`
for `s ≥ 7`.
Catalogue: ht-not-bounding-functions-h-s-and-i-s. -/
theorem adamsBoundH_le_I (s : ℤ) :
    adamsBoundH s ≤ adamsBoundI s ∧ (7 ≤ s → adamsBoundI s = adamsBoundH s + 5) := by
  unfold adamsBoundH adamsBoundI
  split_ifs with h₁ h₂
  · omega
  · have : -3 ≤ s := by omega
    refine ⟨?_, fun h => by omega⟩
    interval_cases s <;> decide
  · omega

/-- `J` and `K` extend `H` and `I`: `J(s) = H(s)` and `K(s) = I(s)` for every `s ≥ -3`.
Catalogue: ht-not-bounding-functions-j-s-and-k-s. -/
theorem adamsBoundJK_eq_HI (s : ℤ) (hs : -3 ≤ s) :
    adamsBoundJ s = adamsBoundH s ∧ adamsBoundK s = adamsBoundI s := by
  rcases lt_or_ge s 7 with h | h
  · interval_cases s <;> decide
  · unfold adamsBoundJ adamsBoundK adamsBoundH adamsBoundI
    split_ifs <;> omega

/-- In negative filtration `J` and `K` are shifts of Adams' `P`: `K(s) = P(s)` and
`J(s) = P(s - 1)` for every `s < 0`.
Catalogue: ht-not-bounding-functions-j-s-and-k-s. -/
theorem adamsBoundJK_neg (s : ℤ) (hs : s < 0) :
    adamsBoundK s = adamsBoundP s ∧ adamsBoundJ s = adamsBoundP (s - 1) := by
  unfold adamsBoundJ adamsBoundK adamsBoundP
  rw [if_pos hs, if_pos hs]
  have h₁ : (s - 1) / 4 = (s + 3) / 4 - 1 := by omega
  have h₂ : (s - 1) % 4 = (s + 3) % 4 := by omega
  rw [h₁, h₂]
  rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with h | h | h | h <;>
  · split_ifs <;> omega

/-- `J(s) ≤ K(s)` for every `s`.
Catalogue: ht-not-bounding-functions-j-s-and-k-s. -/
theorem adamsBoundJ_le_K (s : ℤ) : adamsBoundJ s ≤ adamsBoundK s := by
  unfold adamsBoundJ adamsBoundK
  split_ifs with h₁ h₂ <;> first | omega | (interval_cases s <;> decide)

/-- In negative filtration `L` and `N` are shifts of Adams' `P`: `N(s) = P(s)` and
`L(s) = P(s - 1) - 1` for every `s < 0`.
Catalogue: ht-not-bounding-functions-l-s-m-s-and-n-s. -/
theorem adamsBoundLN_neg (s : ℤ) (hs : s < 0) :
    adamsBoundN s = adamsBoundP s ∧ adamsBoundL s = adamsBoundP (s - 1) - 1 := by
  unfold adamsBoundL adamsBoundN adamsBoundP
  rw [if_pos hs, if_pos hs]
  have h₁ : (s - 1) / 4 = (s + 3) / 4 - 1 := by omega
  have h₂ : (s - 1) % 4 = (s + 3) % 4 := by omega
  rw [h₁, h₂]
  rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with h | h | h | h <;>
  · split_ifs <;> omega

/-- `L`, `M`, `N` take the source's values: `L(0) = -5`, `M(0) = 0`, `N(0) = 1`, `L(1) = 0`,
`M(1) = 3`, `M(2) = 6`, `N(3) = 17`, `L(7) = 31`, `N(7) = 38`, `L(8) = M(8) = 37`, `N(8) = 43`,
`M(-1) = -7`.
Catalogue: ht-not-bounding-functions-l-s-m-s-and-n-s. -/
theorem adamsBoundLMN_values :
    adamsBoundL 0 = -5 ∧ adamsBoundM 0 = 0 ∧ adamsBoundN 0 = 1 ∧ adamsBoundL 1 = 0 ∧
      adamsBoundM 1 = 3 ∧ adamsBoundM 2 = 6 ∧ adamsBoundN 3 = 17 ∧ adamsBoundL 7 = 31 ∧
      adamsBoundN 7 = 38 ∧ adamsBoundL 8 = 37 ∧ adamsBoundM 8 = 37 ∧ adamsBoundN 8 = 43 ∧
      adamsBoundM (-1) = -7 := by
  decide

/-- `L(s) ≤ M(s) ≤ N(s)` for every `s`.
Catalogue: ht-not-bounding-functions-l-s-m-s-and-n-s. -/
theorem adamsBoundL_le_M_le_N (s : ℤ) :
    adamsBoundL s ≤ adamsBoundM s ∧ adamsBoundM s ≤ adamsBoundN s := by
  unfold adamsBoundM adamsBoundL adamsBoundN
  split_ifs <;> first | omega | (subst_vars; decide) | (interval_cases s <;> decide)

/-- `Q` has the source's tabulation: `Q(1..8) = 1, 4, 7, 10, 17, 22, 25, 32` and `Q(s) = 5s - 7`
for `s ≥ 9`.
Catalogue: ht-not-bounding-functions-q-s-and-r-s. -/
theorem adamsBoundQ_table :
    (adamsBoundQ 1 = 1 ∧ adamsBoundQ 2 = 4 ∧ adamsBoundQ 3 = 7 ∧ adamsBoundQ 4 = 10 ∧
      adamsBoundQ 5 = 17 ∧ adamsBoundQ 6 = 22 ∧ adamsBoundQ 7 = 25 ∧ adamsBoundQ 8 = 32) ∧
      ∀ s : ℤ, 9 ≤ s → adamsBoundQ s = 5 * s - 7 := by
  refine ⟨by decide, fun s hs => ?_⟩
  unfold adamsBoundQ adamsBoundM adamsBoundL
  split_ifs <;> omega

/-- `R` has the source's tabulation: `R(1..8) = 2, 8, 11, 18, 23, 26, 33, 39` and `R(s) = 5s - 1`
for `s ≥ 9`.
Catalogue: ht-not-bounding-functions-q-s-and-r-s. -/
theorem adamsBoundR_table :
    (adamsBoundR 1 = 2 ∧ adamsBoundR 2 = 8 ∧ adamsBoundR 3 = 11 ∧ adamsBoundR 4 = 18 ∧
      adamsBoundR 5 = 23 ∧ adamsBoundR 6 = 26 ∧ adamsBoundR 7 = 33 ∧ adamsBoundR 8 = 39) ∧
      ∀ s : ℤ, 9 ≤ s → adamsBoundR s = 5 * s - 1 := by
  refine ⟨by decide, fun s hs => ?_⟩
  unfold adamsBoundR adamsBoundN
  split_ifs <;> omega

/-- In negative filtration `Q` and `R` are Adams' `P` shifted: `R(s) = P(s - 1) + 1` and
`Q(s) = P(s - 2)` for every `s ≤ 0`.
Catalogue: ht-not-bounding-functions-q-s-and-r-s. -/
theorem adamsBoundQR_nonpos (s : ℤ) (hs : s ≤ 0) :
    adamsBoundR s = adamsBoundP (s - 1) + 1 ∧ adamsBoundQ s = adamsBoundP (s - 2) := by
  have h₁ := adamsBoundLN_neg (s - 1) (by omega)
  have h₂ : adamsBoundQ s = adamsBoundL (s - 1) + 1 := by
    unfold adamsBoundQ adamsBoundM
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨by unfold adamsBoundR; rw [h₁.1], ?_⟩
  rw [h₂, h₁.2, show s - 1 - 1 = s - 2 by omega]
  omega

end SteenrodAlgebra
