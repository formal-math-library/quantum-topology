import Canon.KZ.Monodromy
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.KZ.BasePoint
import Canon.Lemmas.KZ.IteratedIntegral
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lie.Casimir.Sanity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Tests for the monodromy representation of the Knizhnik–Zamolodchikov equations

* The half-turn path: its end points and the side on which the points pass.
* The coefficients of the equations along the half-turn, and the operator on two points.
* A solution of the Knizhnik–Zamolodchikov equations, followed along a path of configurations,
  is a horizontal section along the path.
* Horizontal sections: for `ħ = 0` they are the constant ones; on two points they are
  `exp (s ħ (t_12 + t_21) / 4) v`, coefficient by coefficient for formal `ℏ`.
* The monodromy representation is unique; for `ħ = 0` it is the permutation of the factors; the
  constant term of the formal one is the permutation of the factors.
* On at most one point the only condition is that the tensor is symmetric and invariant. The
  tensor `e₀ ⊗ e₁` of the abelian Lie algebra `ℂ²`, which is invariant and not symmetric, and the
  tensors `e ⊗ f` and `h ⊗ h` of `sl₂`, of which the second is symmetric and not invariant, have
  no monodromy representation.
* On two points the formal monodromy representation exists and sends the generator to
  `exchange ∘ exp (ℏ (t_12 + t_21) / 4)`.
* Examples on two points: the abelian Lie algebra `ℂ` acting by zero and by multiplication, and
  `sl₂` with the trace form acting on `ℂ²`, where the generator has the eigenvalue `exp (ħ / 4)`
  on the symmetric tensors and `-exp (-3 ħ / 4)` on the antisymmetric ones.
* On two points the formal monodromy representation is the expansion in powers of `ħ` of the
  monodromy representation.
* On two points the monodromy representation does not depend on the base point: the half-turn of
  any two distinct points gives the same horizontal sections.
* On any number of points the choices of base point and of loops are harmless: at every
  configuration of real points in increasing order, the half-turns give a representation that is
  conjugate to the monodromy representation by one operator, for a complex and for a formal
  parameter, and a deformation of the loop of a generator with fixed ends does not change its
  value.
* The abelian Lie algebra `ℂ` acting on the line by multiplication, on three points: the
  monodromy representation exists and sends both generators to the exchange times `exp (ħ / 2)`,
  the terms between the moving points and the fixed point cancelling each other.
* Three points: the coefficients between a moving and a fixed point, and the operator along the
  two half-turns; the system for the points `0`, `z`, `1` is the equation (8.113) of the source.
* Three points: on a linear form that is a common eigenvector of `t_01 + t_10`, `t_02` and `t_12`
  with the eigenvalues `a`, `b`, `c`, the monodromy of the generator `σ 0` acts by
  `exp (ħ (a / 4 + (c - b) log 2 / (2πi)))`, and likewise for `σ 1`; the coefficient of `ℏ` of
  the formal monodromy of `σ 0` is the exchange composed with
  `(t_01 + t_10) / 4 + (log 2 / (2πi)) (t_12 - t_02)`.
* Three points, formal: on such a linear form the coefficient of `ℏ ^ m` of the formal monodromy
  of a generator acts by `(a / 4 + (c - b) log 2 / (2πi)) ^ m / m!`.
* An example on three points: the abelian Lie algebra `ℂ` acting on `ℂ²` with the charges `1`
  and `-1`. The monodromy representation exists for every `ħ`, and it is the one whose generators
  multiply the tensors `e_p` by explicit exponentials and exchange two factors; for `ħ = πi` the
  generator `σ 0` sends `e₀ ⊗ e₁ ⊗ e₀` to `-(i / 2) e₁ ⊗ e₀ ⊗ e₀`, where the two-point formula
  would give the factor `-i`. The formal monodromy representation exists as well, its generators
  are the exchanges times the exponential series with the same exponents, and it is the
  expansion in powers of `ħ` of the monodromy representation.
-/

namespace KZ

namespace MonodromySanity

open scoped TensorProduct Nat

open PiTensorProduct IteratedIntegral

section Path

variable {n : ℕ}

/-- At time `0` the points are at `0, 1, …, n - 1`. -/
theorem halfTurn_zero (i : Fin (n - 1)) (k : Fin n) : halfTurn i 0 k = (k : ℕ) := by
  unfold halfTurn
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · rfl

/-- At time `1` the points `i` and `i + 1` have changed places, and the others have not moved. -/
theorem halfTurn_one (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1)
    (k : Fin n) : halfTurn i 1 k = ((Equiv.swap a b k : Fin n) : ℕ) := by
  have hab : a ≠ b := fun h => by rw [h] at ha; omega
  unfold halfTurn
  have hexp : Complex.exp (Real.pi * Complex.I * (1 : ℝ)) = -1 := by
    simp [Complex.exp_pi_mul_I]
  rw [hexp]
  split_ifs with h1 h2
  · obtain rfl : k = a := Fin.ext (h1.trans ha.symm)
    rw [Equiv.swap_apply_left, hb, Nat.cast_add, Nat.cast_one]
    ring
  · obtain rfl : k = b := Fin.ext (h2.trans hb.symm)
    rw [Equiv.swap_apply_right, ha]
    ring
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => h1 (h ▸ ha)
    · exact fun h => h2 (h ▸ hb)

/-- Half-way the point that started at `i` is below the real axis: the turn is
counterclockwise. -/
theorem halfTurn_half (i : Fin (n - 1)) (a : Fin n) (ha : (a : ℕ) = i) :
    halfTurn i (1 / 2) a = (i : ℕ) + (1 - Complex.I) / 2 := by
  unfold halfTurn
  rw [if_pos ha]
  have : Complex.exp (Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
    have h2 : (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_pi_div_two_mul_I]
  rw [this]

/-- On two points: the point `0` ends at `1` and the point `1` ends at `0`. -/
theorem halfTurn_two_end : halfTurn (n := 2) 0 1 0 = 1 ∧ halfTurn (n := 2) 0 1 1 = 0 := by
  constructor
  · have := halfTurn_one (n := 2) 0 0 1 rfl rfl 0
    simpa using this
  · have := halfTurn_one (n := 2) 0 0 1 rfl rfl 1
    simpa using this

end Path

section Coefficients

variable {n : ℕ}

/-- The velocity of the points of the half-turn. -/
theorem hasDerivAt_halfTurn (i : Fin (n - 1)) (k : Fin n) (s : ℝ) :
    HasDerivAt (fun u => halfTurn i u k)
      (if k.val = i.val then -(Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2
        else if k.val = i.val + 1 then
          Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s) / 2
        else 0) s := by
  unfold halfTurn
  split_ifs with h1 h2
  · convert hasDerivAt_circle (i.val : ℂ) (-1) 2 s using 1
    · funext u
      ring
    · ring
  · convert hasDerivAt_circle (i.val : ℂ) 1 2 s using 1
    · funext u
      ring
    · ring
  · exact hasDerivAt_const s _

/-- Along the half-turn the two moving points contribute the constant coefficient `1 / 4` to
the operators of the pair `(i, i + 1)` in either order: the form `d log (z_i - z_{i+1}) / 2πi`
gives `πi / 2πi = 1 / 2` in all over the half-turn, shared by the two orders. -/
theorem pathCoeff_halfTurn_pair (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) (s : ℝ) :
    pathCoeff (halfTurn i) (a, b) s = 1 / 4 ∧ pathCoeff (halfTurn i) (b, a) s = 1 / 4 := by
  have hab : a ≠ b := fun h => by rw [h] at ha; omega
  have hb' : (b : ℕ) ≠ i := by omega
  have he : Complex.exp (Real.pi * Complex.I * s) ≠ 0 := Complex.exp_ne_zero _
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hva : halfTurn i s a = (i.val : ℂ) + (1 - Complex.exp (Real.pi * Complex.I * s)) / 2 := by
    simp [halfTurn, ha]
  have hvb : halfTurn i s b = (i.val : ℂ) + (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 := by
    simp [halfTurn, hb]
  constructor
  · have hd := (hasDerivAt_halfTurn i a s).deriv
    rw [if_pos ha] at hd
    simp only [pathCoeff, if_neg hab]
    rw [hd, hva, hvb]
    generalize Complex.exp (Real.pi * Complex.I * s) = E at he
    have hden : (i.val : ℂ) + (1 - E) / 2 - ((i.val : ℂ) + (1 + E) / 2) = -E := by ring
    rw [hden]
    field_simp
    norm_num
  · have hd := (hasDerivAt_halfTurn i b s).deriv
    rw [if_neg hb', if_pos hb] at hd
    simp only [pathCoeff, if_neg hab.symm]
    rw [hd, hva, hvb]
    generalize Complex.exp (Real.pi * Complex.I * s) = E at he
    have hden : (i.val : ℂ) + (1 + E) / 2 - ((i.val : ℂ) + (1 - E) / 2) = E := by ring
    rw [hden]
    field_simp
    norm_num

/-- A point that does not move contributes nothing. -/
theorem pathCoeff_halfTurn_fixed (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) ≠ i)
    (ha' : (a : ℕ) ≠ i + 1) (s : ℝ) : pathCoeff (halfTurn i) (a, b) s = 0 := by
  have hd := (hasDerivAt_halfTurn i a s).deriv
  rw [if_neg ha, if_neg ha'] at hd
  unfold pathCoeff
  split_ifs
  · rfl
  · rw [hd, zero_div]

/-- Along the half-turn, the coefficient of the operator of the moving point that starts at `i`
and a fixed point `c`: with `e = exp (πi s)` it is `e / (2 (e + (2 c - 2 i - 1)))`. -/
theorem pathCoeff_halfTurn_left (i : Fin (n - 1)) (a c : Fin n) (ha : (a : ℕ) = i)
    (hc : (c : ℕ) ≠ i) (hc' : (c : ℕ) ≠ i + 1) (s : ℝ) :
    pathCoeff (halfTurn i) (a, c) s =
      Complex.exp (Real.pi * Complex.I * s) /
        (2 * (Complex.exp (Real.pi * Complex.I * s) +
          (2 * ((c : ℕ) : ℂ) - 2 * ((i : ℕ) : ℂ) - 1))) := by
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hd := (hasDerivAt_halfTurn i a s).deriv
  rw [if_pos ha] at hd
  have hva : halfTurn i s a = (i.val : ℂ) + (1 - Complex.exp (Real.pi * Complex.I * s)) / 2 := by
    simp [halfTurn, ha]
  have hvc : halfTurn i s c = (c.val : ℂ) := by
    simp [halfTurn, hc, hc']
  simp only [pathCoeff, if_neg hac]
  rw [hd, hva, hvc]
  generalize Complex.exp (Real.pi * Complex.I * s) = E
  by_cases hX : E + (2 * (c.val : ℂ) - 2 * (i.val : ℂ) - 1) = 0
  · have hX' : (i.val : ℂ) + (1 - E) / 2 - (c.val : ℂ) = 0 := by linear_combination (-1 / 2) * hX
    rw [hX, hX']
    simp
  · have hX' : (i.val : ℂ) + (1 - E) / 2 - (c.val : ℂ) ≠ 0 := fun h =>
      hX (by linear_combination (-2) * h)
    have h1 : E + (2 * (c.val : ℂ) - 2 * (i.val : ℂ) - 1) =
        -2 * ((i.val : ℂ) + (1 - E) / 2 - (c.val : ℂ)) := by ring
    rw [h1]
    generalize (i.val : ℂ) + (1 - E) / 2 - (c.val : ℂ) = X at hX'
    field_simp

/-- Along the half-turn, the coefficient of the operator of the moving point that starts at
`i + 1` and a fixed point `c`: with `e = exp (πi s)` it is `e / (2 (e - (2 c - 2 i - 1)))`. -/
theorem pathCoeff_halfTurn_right (i : Fin (n - 1)) (b c : Fin n) (hb : (b : ℕ) = i + 1)
    (hc : (c : ℕ) ≠ i) (hc' : (c : ℕ) ≠ i + 1) (s : ℝ) :
    pathCoeff (halfTurn i) (b, c) s =
      Complex.exp (Real.pi * Complex.I * s) /
        (2 * (Complex.exp (Real.pi * Complex.I * s) -
          (2 * ((c : ℕ) : ℂ) - 2 * ((i : ℕ) : ℂ) - 1))) := by
  have hbc : b ≠ c := fun h => hc' (h ▸ hb)
  have hb' : (b : ℕ) ≠ i := by omega
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hd := (hasDerivAt_halfTurn i b s).deriv
  rw [if_neg hb', if_pos hb] at hd
  have hvb : halfTurn i s b = (i.val : ℂ) + (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 := by
    simp [halfTurn, hb]
  have hvc : halfTurn i s c = (c.val : ℂ) := by
    simp [halfTurn, hc, hc']
  simp only [pathCoeff, if_neg hbc]
  rw [hd, hvb, hvc]
  generalize Complex.exp (Real.pi * Complex.I * s) = E
  by_cases hX : E - (2 * (c.val : ℂ) - 2 * (i.val : ℂ) - 1) = 0
  · have hX' : (i.val : ℂ) + (1 + E) / 2 - (c.val : ℂ) = 0 := by linear_combination (1 / 2) * hX
    rw [hX, hX']
    simp
  · have hX' : (i.val : ℂ) + (1 + E) / 2 - (c.val : ℂ) ≠ 0 := fun h =>
      hX (by linear_combination 2 * h)
    have h1 : E - (2 * (c.val : ℂ) - 2 * (i.val : ℂ) - 1) =
        2 * ((i.val : ℂ) + (1 + E) / 2 - (c.val : ℂ)) := by ring
    rw [h1]
    generalize (i.val : ℂ) + (1 + E) / 2 - (c.val : ℂ) = X at hX'
    field_simp

/-- On three points, at the start of the half-turn of the points `0` and `1`, the coefficients of
the operators between the moving points and the fixed point `2` are `1 / 8` for `t_02` and
`-1 / 4` for `t_12`: these are `γ_a' / (2πi (γ_a - γ_2))` with `γ_0' = -πi / 2`, `γ_1' = πi / 2`
and `γ_0 - γ_2 = -2`, `γ_1 - γ_2 = -1`. -/
theorem pathCoeff_halfTurn_three_fixed :
    pathCoeff (halfTurn (n := 3) 0) (0, 2) 0 = 1 / 8 ∧
      pathCoeff (halfTurn (n := 3) 0) (1, 2) 0 = -1 / 4 := by
  have h02 := pathCoeff_halfTurn_left (n := 3) 0 0 2 rfl (by decide) (by decide) 0
  have h12 := pathCoeff_halfTurn_right (n := 3) 0 1 2 rfl (by decide) (by decide) 0
  have e1 : (2 * (((2 : Fin 3) : ℕ) : ℂ) - 2 * (((0 : Fin (3 - 1)) : ℕ) : ℂ) - 1) = 3 := by
    norm_num
  rw [e1] at h02 h12
  rw [h02, h12]
  norm_num

/-- On two points every coefficient of the half-turn is the constant `1 / 4`. -/
theorem pathCoeff_halfTurn_two (p : Fin 2 × Fin 2) (s : ℝ) :
    pathCoeff (halfTurn (n := 2) 0) p s = if p.1 = p.2 then 0 else 1 / 4 := by
  obtain ⟨a, b⟩ := p
  have h := pathCoeff_halfTurn_pair (n := 2) 0 0 1 rfl rfl s
  fin_cases a <;> fin_cases b
  · simp [pathCoeff]
  · simpa using h.1
  · simpa using h.2
  · simp [pathCoeff]

end Coefficients

section Operators

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

theorem legOne_tprod (i : Fin n) (A : Module.End ℂ V) (f : Fin n → V) :
    legOne V i A (tprod ℂ f) = tprod ℂ (Function.update f i (A (f i))) :=
  mapMultilinear_update_tprod i A f

theorem leg_tmul (a b : 𝔤) (i j : Fin n) :
    leg V (a ⊗ₜ[ℂ] b) i j =
      legOne V i (LieModule.toEnd ℂ 𝔤 V a) * legOne V j (LieModule.toEnd ℂ 𝔤 V b) := by
  simp [leg]

/-- The operator `t_ij` of a pure tensor `t = a ⊗ b` lets `a` act on the factor `i` and `b` on
the factor `j` of a pure tensor. -/
theorem leg_tmul_tprod (a b : 𝔤) (i j : Fin n) (h : i ≠ j) (f : Fin n → V) :
    leg V (a ⊗ₜ[ℂ] b) i j (tprod ℂ f) =
      tprod ℂ (Function.update (Function.update f j ⁅b, f j⁆) i ⁅a, f i⁆) := by
  rw [leg_tmul, Module.End.mul_apply, legOne_tprod, legOne_tprod, Function.update_of_ne h]
  rfl

/-- The exchange of the factors `i` and `i + 1` on a pure tensor. -/
theorem swapLeg_tprod (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1)
    (f : Fin n → V) : swapLeg V i (tprod ℂ f) = tprod ℂ (f ∘ Equiv.swap a b) := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have ha' : a = ⟨i.val, Nat.lt_of_succ_lt hi⟩ := Fin.ext ha
  have hb' : b = ⟨i.val + 1, hi⟩ := Fin.ext hb
  subst ha' hb'
  simp only [swapLeg, LinearEquiv.coe_coe, reindex_tprod, Equiv.symm_swap]
  rfl

/-- On two points the exchange sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀`. -/
theorem swapLeg_two_apply :
    swapLeg (n := 2) (Fin 2 → ℂ) 0
        (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1]) =
      PiTensorProduct.tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1] := by
  rw [swapLeg_tprod (n := 2) 0 0 1 rfl rfl]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem leg_add (t t' : 𝔤 ⊗[ℂ] 𝔤) (i j : Fin n) :
    leg V (t + t') i j = leg V t i j + leg V t' i j := by
  simp [leg]

theorem leg_smul (c : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (i j : Fin n) :
    leg V (c • t) i j = c • leg V t i j := by
  simp [leg]

/-- On two factors, `(a ⊗ b)_12` sends `u ⊗ w` to `a u ⊗ b w`. -/
theorem leg_zero_one_tprod (a b : 𝔤) (u w : V) :
    leg (n := 2) V (a ⊗ₜ[ℂ] b) 0 1 (tprod ℂ ![u, w]) = tprod ℂ ![⁅a, u⁆, ⁅b, w⁆] := by
  rw [leg_tmul_tprod _ _ _ _ (by decide)]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- On two factors, `(a ⊗ b)_21` sends `u ⊗ w` to `b u ⊗ a w`. -/
theorem leg_one_zero_tprod (a b : 𝔤) (u w : V) :
    leg (n := 2) V (a ⊗ₜ[ℂ] b) 1 0 (tprod ℂ ![u, w]) = tprod ℂ ![⁅b, u⁆, ⁅a, w⁆] := by
  rw [leg_tmul_tprod _ _ _ _ (by decide)]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [LieRingModule 𝔤 V] in
/-- On two factors the exchange sends `u ⊗ w` to `w ⊗ u`. -/
theorem swapLeg_two_tprod (u w : V) :
    swapLeg (n := 2) V 0 (tprod ℂ ![u, w]) = tprod ℂ ![w, u] := by
  rw [swapLeg_tprod (n := 2) 0 0 1 rfl rfl]
  congr 1
  funext k
  fin_cases k <;> rfl

end Operators

section Horizontal

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- On two points the operator of the equations along the half-turn is constant:
`(t_12 + t_21) / 4`, which is `t_12 / 2` when the tensor `t` is symmetric. -/
theorem pathOperator_halfTurn_two (t : 𝔤 ⊗[ℂ] 𝔤) (s : ℝ) :
    pathOperator V t (halfTurn (n := 2) 0) s =
      (1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) := by
  simp [pathOperator, pathCoeff_halfTurn_two, Fintype.sum_prod_type, Fin.sum_univ_two, smul_add]

/-- For `ħ = 0` the horizontal sections are the constant ones. -/
theorem isHorizontal_zero_iff (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ)
    (G : ℝ → ⨂[ℂ]^n V) : IsHorizontal V 0 t γ G ↔ ∀ s, G s = G 0 := by
  constructor
  · intro h s
    refine eq_of_forall_dual_hasDerivAt_zero G (fun ξ u => ?_) s
    simpa using h ξ u
  · intro h ξ s
    have hG : (fun u => ξ (G u)) = fun _ => ξ (G 0) := funext fun u => by rw [h u]
    rw [hG]
    simpa using hasDerivAt_const s (ξ (G 0))

/-- The horizontal sections along a path form a vector space: sums. -/
theorem isHorizontal_add {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ}
    {G G' : ℝ → ⨂[ℂ]^n V} (h : IsHorizontal V ħ t γ G) (h' : IsHorizontal V ħ t γ G') :
    IsHorizontal V ħ t γ (fun s => G s + G' s) := by
  intro ξ s
  have key := (h ξ s).add (h' ξ s)
  simp only [map_add, smul_add]
  exact key

/-- The horizontal sections along a path form a vector space: multiples. -/
theorem isHorizontal_smul {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ}
    {G : ℝ → ⨂[ℂ]^n V} (h : IsHorizontal V ħ t γ G) (c : ℂ) :
    IsHorizontal V ħ t γ (fun s => c • G s) := by
  intro ξ s
  have key := (h ξ s).const_mul c
  simp only [map_smul, smul_eq_mul] at key ⊢
  rw [mul_left_comm]
  exact key

end Horizontal

section Equations

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- `F` is a solution of the Knizhnik–Zamolodchikov equations
`∂F/∂z_a = (ħ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F` on the configurations of `n` distinct
points: at every such configuration `z`, and after applying any linear functional, `F` has the
complex derivative whose partial derivative in `z_a` is the right-hand side. -/
def IsSolution (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (F : (Fin n → ℂ) → ⨂[ℂ]^n V) : Prop :=
  ∀ (ξ : Module.Dual ℂ (⨂[ℂ]^n V)) (z : Fin n → ℂ), Function.Injective z →
    HasFDerivAt (fun w => ξ (F w))
      (∑ a, ξ ((ħ / (2 * Real.pi * Complex.I)) • ∑ b, if a = b then 0 else
        (z a - z b)⁻¹ • leg V t a b (F z)) •
          (ContinuousLinearMap.proj a : (Fin n → ℂ) →L[ℂ] ℂ)) z

/-- A solution of the Knizhnik–Zamolodchikov equations, followed along a differentiable path of
configurations of distinct points, is a horizontal section along the path. -/
theorem isHorizontal_of_isSolution {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {F : (Fin n → ℂ) → ⨂[ℂ]^n V} (hF : IsSolution ħ t F) (γ : ℝ → Fin n → ℂ)
    (hγ : ∀ s, Function.Injective (γ s)) (hd : ∀ s, DifferentiableAt ℝ γ s) :
    IsHorizontal V ħ t γ fun s => F (γ s) := by
  intro ξ s
  have h1 := ((hF ξ (γ s) (hγ s)).restrictScalars ℝ).comp_hasDerivAt s (hd s).hasDerivAt
  have hderiv : ∀ a, deriv (fun u => γ u a) s = deriv γ s a := fun a =>
    ((hasDerivAt_pi.1 (hd s).hasDerivAt) a).deriv
  have hval : (ContinuousLinearMap.restrictScalars ℝ
      (∑ a, ξ ((ħ / (2 * Real.pi * Complex.I)) • ∑ b, if a = b then 0 else
        (γ s a - γ s b)⁻¹ • leg V t a b (F (γ s))) •
          (ContinuousLinearMap.proj a : (Fin n → ℂ) →L[ℂ] ℂ))) (deriv γ s) =
      ξ (ħ • pathOperator V t γ s (F (γ s))) := by
    simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, pathOperator, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, map_sum,
      Fintype.sum_prod_type, pathCoeff, hderiv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab, map_smul, smul_eq_mul]
      have hz : γ s a - γ s b ≠ 0 := sub_ne_zero.2 fun h => hab (hγ s h)
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
  rw [hval] at h1
  exact h1

/-- For `ħ = 0` the constant functions are solutions of the Knizhnik–Zamolodchikov
equations. -/
theorem isSolution_zero_const (t : 𝔤 ⊗[ℂ] 𝔤) (v : ⨂[ℂ]^n V) :
    IsSolution (n := n) (V := V) 0 t fun _ => v := by
  intro ξ z _
  have h0 : (∑ a : Fin n, (0 : ℂ) • (ContinuousLinearMap.proj a : (Fin n → ℂ) →L[ℂ] ℂ)) = 0 := by
    ext x
    simp
  simp only [zero_div, zero_smul, map_zero]
  rw [h0]
  exact hasFDerivAt_const (𝕜 := ℂ) (ξ v) z

end Equations

section Monodromy

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

/-- The monodromy representation is unique. -/
theorem isMonodromyRep_unique {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ ρ' : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ} (h : IsMonodromyRep V ħ t n ρ)
    (h' : IsMonodromyRep V ħ t n ρ') : ρ = ρ' := by
  refine Braid.BraidGroup.hom_ext fun i => Units.ext (LinearMap.ext fun v => ?_)
  obtain ⟨G, hG, rfl⟩ := (h.2 i).1 v
  rw [(h.2 i).2 G hG, (h'.2 i).2 G hG]

/-- For `ħ = 0` the monodromy representation is the permutation of the tensor factors: the
generator `σ i` exchanges the factors `i` and `i + 1`. -/
theorem isMonodromyRep_zero_iff (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ) :
    IsMonodromyRep V 0 t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      ∀ i, (ρ (Braid.BraidGroup.σ i)).val = swapLeg V i := by
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i => LinearMap.ext fun v => ?_⟩
    obtain ⟨G, hG, rfl⟩ := (h i).1 v
    rw [(h i).2 G hG, (isHorizontal_zero_iff t _ G).1 hG 1]
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i => ⟨fun v => ⟨fun _ => v, ?_, rfl⟩, fun G hG => ?_⟩⟩
    · exact (isHorizontal_zero_iff t _ _).2 fun _ => rfl
    · rw [h i, (isHorizontal_zero_iff t _ G).1 hG 1]

/-- For `ħ = 0` on two points the monodromy of the generator exchanges the two factors of a pure
tensor: it sends `u ⊗ w` to `w ⊗ u`. -/
theorem isMonodromyRep_zero_two_tprod {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 V))ˣ} (h : IsMonodromyRep V 0 t 2 ρ)
    (u w : V) : (ρ (Braid.BraidGroup.σ 0)).val (tprod ℂ ![u, w]) = tprod ℂ ![w, u] := by
  rw [((isMonodromyRep_zero_iff t ρ).1 h).2 0, swapLeg_two_tprod]

/-- On at most one point the braid group has no generator, and the only condition left is that
the tensor is symmetric and invariant. -/
theorem isMonodromyRep_iff_of_le_one (hn : n ≤ 1) (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ) :
    IsMonodromyRep V ħ t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t :=
  ⟨fun h => h.1, fun h => ⟨h, fun i => absurd i.isLt (by omega)⟩⟩

end Monodromy

section Formal

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The constant term of a formal horizontal section does not depend on the time. -/
theorem isFormalHorizontal_zero_eq {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ}
    {G : ℕ → ℝ → ⨂[ℂ]^n V} (h : IsFormalHorizontal V t γ G) (s : ℝ) : G 0 s = G 0 0 :=
  eq_of_forall_dual_hasDerivAt_zero (G 0) (fun ξ u => (h ξ u).1) s

/-- The formal monodromy representation is unique. -/
theorem isFormalMonodromyRep_unique {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ ρ' : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (h : IsFormalMonodromyRep V t n ρ) (h' : IsFormalMonodromyRep V t n ρ') : ρ = ρ' := by
  refine Braid.BraidGroup.hom_ext fun i => Units.ext (PowerSeries.ext fun m =>
    LinearMap.ext fun v => ?_)
  obtain ⟨G, hG, rfl, hG0⟩ := (h.2 i).1 v
  rw [(h.2 i).2 G hG hG0 m, (h'.2 i).2 G hG hG0 m]

/-- The constant term of the formal monodromy of the generator `σ i` is the exchange of the
tensor factors `i` and `i + 1`. -/
theorem isFormalMonodromyRep_coeff_zero {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (h : IsFormalMonodromyRep V t n ρ) (i : Fin (n - 1)) :
    PowerSeries.coeff 0 (ρ (Braid.BraidGroup.σ i)).val = swapLeg V i := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨G, hG, rfl, hG0⟩ := (h.2 i).1 v
  rw [(h.2 i).2 G hG hG0 0, isFormalHorizontal_zero_eq hG 1]

/-- On at most one point the braid group has no generator, and the only condition left is that
the tensor is symmetric and invariant. -/
theorem isFormalMonodromyRep_iff_of_le_one (hn : n ≤ 1) (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ) :
    IsFormalMonodromyRep V t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t :=
  ⟨fun h => h.1, fun h => ⟨h, fun i => absurd i.isLt (by omega)⟩⟩

omit [FiniteDimensional ℂ V] in
/-- On two points, a formal horizontal section along the half-turn whose initial value `v` has
no higher terms is `exp (s ℏ (t_12 + t_21) / 4) v`: its coefficient of `ℏ ^ m` at time `s` is
`s ^ m / m!` times the `m`-th power of `(t_12 + t_21) / 4` applied to `v`. -/
theorem isFormalHorizontal_two_eq {t : 𝔤 ⊗[ℂ] 𝔤} {G : ℕ → ℝ → ⨂[ℂ]^2 V}
    (h : IsFormalHorizontal V t (halfTurn (n := 2) 0) G) (h0 : ∀ m, G (m + 1) 0 = 0) (m : ℕ)
    (s : ℝ) :
    G m s = ((s : ℂ) ^ m / (m ! : ℂ)) •
      (((1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) : Module.End ℂ (⨂[ℂ]^2 V)) ^ m) (G 0 0) := by
  induction m generalizing s with
  | zero => simp [isFormalHorizontal_zero_eq h s]
  | succ m ih =>
    refine eq_of_forall_dual_apply_eq fun ξ => ?_
    set A : Module.End ℂ (⨂[ℂ]^2 V) := (1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) with hA
    refine eq_of_hasDerivAt_of_eq_zero (fun u => ξ (G (m + 1) u))
      (fun u => ξ ((((u : ℝ) : ℂ) ^ (m + 1) / ((m + 1)! : ℂ)) • (A ^ (m + 1)) (G 0 0)))
      (fun u => ((u : ℂ) ^ m / (m ! : ℂ)) * ξ ((A ^ (m + 1)) (G 0 0))) (fun u => ?_)
      (fun u => ?_) ?_ s
    · have key := (h ξ u).2 m
      rw [pathOperator_halfTurn_two, ← hA, ih u] at key
      convert key using 1
      rw [map_smul, map_smul, smul_eq_mul, pow_succ', Module.End.mul_apply]
    · simp only [map_smul, smul_eq_mul]
      exact (hasDerivAt_pow_div_factorial m u).mul_const _
    · simp [h0 m]

omit [FiniteDimensional ℂ V] in
/-- On two points, the exponential series is a formal horizontal section along the half-turn
through any given vector. -/
theorem isFormalHorizontal_two (t : 𝔤 ⊗[ℂ] 𝔤) (v : ⨂[ℂ]^2 V) :
    IsFormalHorizontal V t (halfTurn (n := 2) 0) (fun m s => ((s : ℂ) ^ m / (m ! : ℂ)) •
      (((1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) : Module.End ℂ (⨂[ℂ]^2 V)) ^ m) v) := by
  intro ξ s
  set A : Module.End ℂ (⨂[ℂ]^2 V) := (1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) with hA
  refine ⟨?_, fun m => ?_⟩
  · simpa using hasDerivAt_const s (ξ v)
  · have hpow : (A ^ (m + 1)) v = A ((A ^ m) v) := by rw [pow_succ', Module.End.mul_apply]
    simp only [map_smul, smul_eq_mul, pathOperator_halfTurn_two]
    rw [← hA, ← hpow]
    exact (hasDerivAt_pow_div_factorial m s).mul_const _

omit [FiniteDimensional ℂ V] in
/-- The exchange of two neighbouring factors is an involution. -/
theorem swapLeg_mul_self (i : Fin (n - 1)) : swapLeg V i * swapLeg V i = 1 := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, Module.End.one_apply]
  rw [swapLeg_tprod i ⟨i.val, Nat.lt_of_succ_lt hi⟩ ⟨i.val + 1, hi⟩ rfl rfl,
    swapLeg_tprod i ⟨i.val, Nat.lt_of_succ_lt hi⟩ ⟨i.val + 1, hi⟩ rfl rfl]
  congr 1
  funext k
  simp

/-- On two points, for every symmetric invariant tensor `t`: a representation of the
braid group is the formal monodromy representation exactly when it sends the generator to the
exchange of the two factors times the exponential series of `ℏ (t_12 + t_21) / 4`, which is
`ℏ t_12 / 2`. -/
theorem isFormalMonodromyRep_two_iff (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 V)))ˣ) :
    IsFormalMonodromyRep V t 2 ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      ∀ m, PowerSeries.coeff m (ρ (Braid.BraidGroup.σ 0)).val =
        swapLeg V 0 * ((m ! : ℂ)⁻¹ • ((1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0)) ^ m) := by
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun m => LinearMap.ext fun v => ?_⟩
    obtain ⟨G, hG, rfl, hG0⟩ := (h 0).1 v
    rw [(h 0).2 G hG hG0 m, isFormalHorizontal_two_eq hG hG0 m 1]
    simp
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    refine ⟨fun v => ⟨_, isFormalHorizontal_two t v, by simp, fun m => by simp⟩,
      fun G hG hG0 m => ?_⟩
    rw [h m, isFormalHorizontal_two_eq hG hG0 m 1]
    simp

/-- On two points the formal monodromy representation exists. -/
theorem exists_isFormalMonodromyRep_two (t : 𝔤 ⊗[ℂ] 𝔤)
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 V)))ˣ,
      IsFormalMonodromyRep V t 2 ρ := by
  set P : PowerSeries (Module.End ℂ (⨂[ℂ]^2 V)) := PowerSeries.mk fun m =>
    swapLeg V 0 * ((m ! : ℂ)⁻¹ • ((1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0)) ^ m) with hP
  have hu : IsUnit P := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    refine ⟨⟨swapLeg V 0, swapLeg V 0, swapLeg_mul_self 0, swapLeg_mul_self 0⟩, ?_⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, PowerSeries.coeff_mk]
    simp
  refine ⟨Braid.BraidGroup.lift (fun _ => hu.unit) (fun i j h => ?_) (fun i j h => ?_), ?_⟩
  · have := j.isLt
    omega
  · have := j.isLt
    omega
  · rw [isFormalMonodromyRep_two_iff]
    refine ⟨ht, fun m => ?_⟩
    rw [Braid.BraidGroup.lift_σ, IsUnit.unit_spec, hP, PowerSeries.coeff_mk]

end Formal

section TwoPoints

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The exchange of two neighbouring factors, applied twice, is the identity. -/
theorem swapLeg_swapLeg {n : ℕ} (i : Fin (n - 1)) (x : ⨂[ℂ]^n V) :
    swapLeg V i (swapLeg V i x) = x := by
  have h := congrArg (fun f : Module.End ℂ (⨂[ℂ]^n V) => f x) (swapLeg_mul_self (V := V) i)
  simpa using h

private theorem add_apply_swap {W : Type*} [AddCommGroup W] [Module ℂ W] (P : Module.End ℂ W)
    (hP : ∀ x, P (P x) = x) (ħ a b : ℂ) (x : W) :
    ħ • ((1 / 4 : ℂ) • (a • P x + b • x)) + P (ħ • ((1 / 4 : ℂ) • (a • P x + b • x))) =
      (ħ * (a + b) / 4) • (x + P x) := by
  simp only [map_smul, map_add, hP]
  module

private theorem sub_apply_swap {W : Type*} [AddCommGroup W] [Module ℂ W] (P : Module.End ℂ W)
    (hP : ∀ x, P (P x) = x) (ħ a b : ℂ) (x : W) :
    ħ • ((1 / 4 : ℂ) • (a • P x + b • x)) - P (ħ • ((1 / 4 : ℂ) • (a • P x + b • x))) =
      (ħ * (b - a) / 4) • (x - P x) := by
  simp only [map_smul, map_add, hP]
  module

omit [FiniteDimensional ℂ V] in
/-- On two points, when the operator `t_12 + t_21` is `a` times the exchange of the factors plus
`b`: a horizontal section along the half-turn is `exp (s ħ (a + b) / 4)` on its symmetric part
and `exp (s ħ (b - a) / 4)` on its antisymmetric part. -/
theorem isHorizontal_two_eq {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ}
    (hT : leg V t 0 1 + leg V t 1 0 =
      a • swapLeg (n := 2) V 0 + b • 1)
    {G : ℝ → ⨂[ℂ]^2 V} (h : IsHorizontal V ħ t (halfTurn (n := 2) 0) G) (s : ℝ) :
    G s = (1 / 2 : ℂ) • (Complex.exp (ħ * (a + b) / 4 * s) • (G 0 + swapLeg V 0 (G 0)) +
      Complex.exp (ħ * (b - a) / 4 * s) • (G 0 - swapLeg V 0 (G 0))) := by
  have hP : ∀ x : ⨂[ℂ]^2 V, swapLeg (n := 2) V 0 (swapLeg V 0 x) = x := swapLeg_swapLeg 0
  have hA : ∀ (u : ℝ) (x : ⨂[ℂ]^2 V), ħ • pathOperator V t (halfTurn (n := 2) 0) u x =
      ħ • ((1 / 4 : ℂ) • (a • swapLeg V 0 x + b • x)) := fun u x => by
    rw [pathOperator_halfTurn_two, hT]
    simp
  refine eq_of_forall_dual_apply_eq fun ξ => ?_
  have hplus := eq_exp_mul_of_hasDerivAt (fun u => ξ (G u + swapLeg V 0 (G u)))
    (ħ * (a + b) / 4) (fun u => by
      have h1 := h (ξ ∘ₗ (1 + swapLeg V 0)) u
      simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply] at h1
      rw [hA, add_apply_swap _ hP, map_smul, smul_eq_mul] at h1
      exact h1) s
  have hminus := eq_exp_mul_of_hasDerivAt (fun u => ξ (G u - swapLeg V 0 (G u)))
    (ħ * (b - a) / 4) (fun u => by
      have h1 := h (ξ ∘ₗ (1 - swapLeg V 0)) u
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply] at h1
      rw [hA, sub_apply_swap _ hP, map_smul, smul_eq_mul] at h1
      exact h1) s
  simp only [map_add, map_sub] at hplus hminus
  simp only [map_smul, map_add, map_sub, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * hplus + (1 / 2 : ℂ) * hminus

omit [FiniteDimensional ℂ V] in
/-- On two points, when the operator `t_12 + t_21` is `a` times the exchange of the factors plus
`b`: through every vector there is a horizontal section along the half-turn. -/
theorem isHorizontal_two_exp {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ}
    (hT : leg V t 0 1 + leg V t 1 0 =
      a • swapLeg (n := 2) V 0 + b • 1) (v : ⨂[ℂ]^2 V) :
    IsHorizontal V ħ t (halfTurn (n := 2) 0) (fun s =>
      (1 / 2 : ℂ) • (Complex.exp (ħ * (a + b) / 4 * s) • (v + swapLeg V 0 v) +
        Complex.exp (ħ * (b - a) / 4 * s) • (v - swapLeg V 0 v))) := by
  have hP : ∀ x : ⨂[ℂ]^2 V, swapLeg (n := 2) V 0 (swapLeg V 0 x) = x := swapLeg_swapLeg 0
  have he : ∀ (c : ℂ) (u : ℝ), HasDerivAt (fun u : ℝ => Complex.exp (c * u))
      (Complex.exp (c * u) * c) u := fun c u => by
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul c
    exact h1.cexp
  intro ξ s
  rw [pathOperator_halfTurn_two, hT]
  have hval : ħ • ((1 / 4 : ℂ) • (a • swapLeg (n := 2) V 0 + b • 1))
      ((1 / 2 : ℂ) • (Complex.exp (ħ * (a + b) / 4 * s) • (v + swapLeg V 0 v) +
        Complex.exp (ħ * (b - a) / 4 * s) • (v - swapLeg V 0 v))) =
      (1 / 2 : ℂ) • ((Complex.exp (ħ * (a + b) / 4 * s) * (ħ * (a + b) / 4)) •
          (v + swapLeg V 0 v) +
        (Complex.exp (ħ * (b - a) / 4 * s) * (ħ * (b - a) / 4)) • (v - swapLeg V 0 v)) := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, map_smul, map_add,
      map_sub, hP]
    module
  rw [hval]
  simp only [map_smul, map_add, smul_eq_mul]
  exact (((he _ s).mul_const _).add ((he _ s).mul_const _)).const_mul _

/-- On two points, when the operator `t_12 + t_21` is `a` times the exchange of the factors plus
`b`: a representation is the monodromy representation exactly when it sends the generator to the
operator with the eigenvalue `exp (ħ (a + b) / 4)` on the symmetric tensors and
`-exp (ħ (b - a) / 4)` on the antisymmetric ones. -/
theorem isMonodromyRep_two_iff {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ}
    (hT : leg V t 0 1 + leg V t 1 0 =
      a • swapLeg (n := 2) V 0 + b • 1)
    (ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 V))ˣ) :
    IsMonodromyRep V ħ t 2 ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      (ρ (Braid.BraidGroup.σ 0)).val =
        ((Complex.exp (ħ * (a + b) / 4) + Complex.exp (ħ * (b - a) / 4)) / 2) • swapLeg V 0 +
          ((Complex.exp (ħ * (a + b) / 4) - Complex.exp (ħ * (b - a) / 4)) / 2) • 1 := by
  have hP : ∀ x : ⨂[ℂ]^2 V, swapLeg (n := 2) V 0 (swapLeg V 0 x) = x := swapLeg_swapLeg 0
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, LinearMap.ext fun v => ?_⟩
    obtain ⟨G, hG, rfl⟩ := (h 0).1 v
    rw [(h 0).2 G hG, isHorizontal_two_eq hT hG 1]
    simp only [Complex.ofReal_one, mul_one, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, map_smul, map_add, map_sub, hP]
    module
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    refine ⟨fun v => ⟨_, isHorizontal_two_exp hT v, ?_⟩, fun G hG => ?_⟩
    · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      module
    · rw [h, isHorizontal_two_eq hT hG 1]
      simp only [Complex.ofReal_one, mul_one, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.one_apply, map_smul, map_add, map_sub, hP]
      module

private theorem swap_unit_mul {W : Type*} [AddCommGroup W] [Module ℂ W] (P : Module.End ℂ W)
    (hP : P * P = 1) (e f : ℂ) (he : e ≠ 0) (hf : f ≠ 0) :
    (((e + f) / 2) • P + ((e - f) / 2) • (1 : Module.End ℂ W)) *
      (((e⁻¹ + f⁻¹) / 2) • P + ((e⁻¹ - f⁻¹) / 2) • (1 : Module.End ℂ W)) = 1 := by
  have h1 : (e + f) / 2 * ((e⁻¹ + f⁻¹) / 2) + (e - f) / 2 * ((e⁻¹ - f⁻¹) / 2) = 1 := by
    field_simp
    ring
  have h2 : (e + f) / 2 * ((e⁻¹ - f⁻¹) / 2) + (e - f) / 2 * ((e⁻¹ + f⁻¹) / 2) = 0 := by
    field_simp
    ring
  have h3 : (((e + f) / 2) • P + ((e - f) / 2) • (1 : Module.End ℂ W)) *
      (((e⁻¹ + f⁻¹) / 2) • P + ((e⁻¹ - f⁻¹) / 2) • (1 : Module.End ℂ W)) =
      ((e + f) / 2 * ((e⁻¹ + f⁻¹) / 2) + (e - f) / 2 * ((e⁻¹ - f⁻¹) / 2)) • (1 : Module.End ℂ W) +
        ((e + f) / 2 * ((e⁻¹ - f⁻¹) / 2) + (e - f) / 2 * ((e⁻¹ + f⁻¹) / 2)) • P := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, hP]
    module
  rw [h3, h1, h2, one_smul, zero_smul, add_zero]

/-- On two points, when the operator `t_12 + t_21` is `a` times the exchange of the factors plus
`b`, the monodromy representation exists. -/
theorem exists_isMonodromyRep_two (ħ : ℂ) {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ}
    (hT : leg V t 0 1 + leg V t 1 0 =
      a • swapLeg (n := 2) V 0 + b • 1)
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 V))ˣ, IsMonodromyRep V ħ t 2 ρ := by
  have he := Complex.exp_ne_zero (ħ * (a + b) / 4)
  have hf := Complex.exp_ne_zero (ħ * (b - a) / 4)
  have hinv := swap_unit_mul (swapLeg (n := 2) V 0) (swapLeg_mul_self 0) _ _ (inv_ne_zero he)
    (inv_ne_zero hf)
  rw [inv_inv, inv_inv] at hinv
  refine ⟨Braid.BraidGroup.lift (fun _ => ⟨_, _, swap_unit_mul (swapLeg (n := 2) V 0)
    (swapLeg_mul_self 0) _ _ he hf, hinv⟩) (fun i j h => ?_) (fun i j h => ?_), ?_⟩
  · have := j.isLt
    omega
  · have := j.isLt
    omega
  · rw [isMonodromyRep_two_iff hT]
    exact ⟨ht, by rw [Braid.BraidGroup.lift_σ]⟩

end TwoPoints

section BasePoint

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- Two distinct points `a`, `b` that change places by a counterclockwise half-turn about their
midpoint: the coefficients of the equations along this path are `1 / 4` for both orders of the
pair, whatever the two points are. -/
theorem pathCoeff_turn {a b : ℂ} (hab : a ≠ b) (p : Fin 2 × Fin 2) (s : ℝ) :
    pathCoeff (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
      (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) p s =
      if p.1 = p.2 then 0 else 1 / 4 := by
  have hE : HasDerivAt (fun u : ℝ => Complex.exp (Real.pi * Complex.I * u))
      (Complex.exp (Real.pi * Complex.I * s) * (Real.pi * Complex.I)) s := by
    have h1 : HasDerivAt (fun u : ℝ => Real.pi * Complex.I * (u : ℂ)) (Real.pi * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Real.pi * Complex.I)
    exact h1.cexp
  have hd0 := ((hE.const_mul ((b - a) / 2)).const_sub ((a + b) / 2)).deriv
  have hd1 := ((hE.const_mul ((b - a) / 2)).const_add ((a + b) / 2)).deriv
  have he : Complex.exp (Real.pi * Complex.I * s) ≠ 0 := Complex.exp_ne_zero _
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  obtain ⟨x, y⟩ := p
  fin_cases x <;> fin_cases y
  · simp [pathCoeff]
  · simp only [pathCoeff, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      if_neg (show (0 : Fin 2) ≠ 1 by decide)]
    rw [hd0]
    generalize Complex.exp (Real.pi * Complex.I * s) = E at he
    have hden : (a + b) / 2 - (b - a) / 2 * E - ((a + b) / 2 + (b - a) / 2 * E) =
        -((b - a) * E) := by
      ring
    rw [hden]
    field_simp
    norm_num
  · simp only [pathCoeff, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    rw [hd1]
    generalize Complex.exp (Real.pi * Complex.I * s) = E at he
    have hden : (a + b) / 2 + (b - a) / 2 * E - ((a + b) / 2 - (b - a) / 2 * E) =
        (b - a) * E := by
      ring
    rw [hden]
    field_simp
    norm_num
  · simp [pathCoeff]

/-- Along the half-turn of any two distinct points the horizontal sections are those along the
half-turn of the points `0` and `1`. -/
theorem isHorizontal_turn_iff {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ} (hab : a ≠ b)
    (G : ℝ → ⨂[ℂ]^2 V) :
    IsHorizontal V ħ t
        (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
          (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) G ↔
      IsHorizontal V ħ t (halfTurn (n := 2) 0) G := by
  have hop : ∀ s : ℝ, pathOperator V t
      (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
        (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) s =
      pathOperator V t (halfTurn (n := 2) 0) s := fun s => by
    simp only [pathOperator, pathCoeff_turn hab, pathCoeff_halfTurn_two]
  simp only [IsHorizontal, hop]

/-- **Independence of the base point, on two points.** The monodromy representation on two
points is given in the same way by the transport along the counterclockwise half-turn of any two
distinct points `a`, `b` about their midpoint, read through the exchange of the two factors: the
base point `(0, 1)` of the definition may be replaced by any other one. -/
theorem isMonodromyRep_two_iff_basePoint {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    [FiniteDimensional ℂ V] {a b : ℂ} (hab : a ≠ b)
    (ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 V))ˣ) :
    IsMonodromyRep V ħ t 2 ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      (∀ v, ∃ G, IsHorizontal V ħ t
        (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
          (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) G ∧ G 0 = v) ∧
      ∀ G, IsHorizontal V ħ t
        (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
          (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) G →
        (ρ (Braid.BraidGroup.σ 0)).val (G 0) = swapLeg V 0 (G 1) := by
  simp only [isHorizontal_turn_iff hab]
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨ht, h 0⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    exact h

end BasePoint

section AnyBasePoint

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

/-- In a configuration of real points `x 0 < … < x (n - 1)` the neighbours `i` and `i + 1` turn
counterclockwise about their midpoint, by the angle `π s` at time `s`. -/
theorem turnAt_apply (x : Fin n → ℝ) (i : Fin (n - 1)) (s : ℝ) (k : Fin n) :
    turnAt x i s k =
      let p := x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
      let q := x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      if k.val = i.val then (p + q) / 2 - (q - p) / 2 * Complex.exp (Real.pi * Complex.I * s)
      else if k.val = i.val + 1 then
        (p + q) / 2 + (q - p) / 2 * Complex.exp (Real.pi * Complex.I * s)
      else x k :=
  rfl

/-- **Independence of the base point, formal `ℏ`, any number of points.** At any real base point
`x 0 < … < x (n - 1)`, with the loops in which two neighbours turn counterclockwise about their
midpoint, every vector is the initial value of a formal horizontal section, and the monodromy is
`Q ρ Q⁻¹` for one invertible power series `Q` with constant term `1`. -/
theorem isFormalMonodromyRep_basePoint {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (h : IsFormalMonodromyRep V t n ρ) (x : Fin n → ℝ) (hx : StrictMono x) :
    ∃ Q : (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ, PowerSeries.coeff 0 Q.val = 1 ∧
      ∀ i : Fin (n - 1),
        (∀ v, ∃ G, IsFormalHorizontal V t (turnAt x i) G ∧ G 0 0 = v ∧ ∀ m, G (m + 1) 0 = 0) ∧
          ∀ G, IsFormalHorizontal V t (turnAt x i) G → (∀ m, G (m + 1) 0 = 0) → ∀ m,
            PowerSeries.coeff m (Q * ρ (Braid.BraidGroup.σ i) * Q⁻¹).val (G 0 0) =
              swapLeg V i (G m 1) :=
  exists_conj_turnAt h hx

/-- **Independence of the base point, complex `ħ`, any number of points.** The monodromy at any
real base point `x 0 < … < x (n - 1)` is `Q ρ Q⁻¹` for one invertible operator `Q`. -/
theorem isMonodromyRep_basePoint {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ}
    (h : IsMonodromyRep V ħ t n ρ) (x : Fin n → ℝ) (hx : StrictMono x) :
    ∃ Q : (Module.End ℂ (⨂[ℂ]^n V))ˣ, ∀ i : Fin (n - 1),
      (∀ v, ∃ G, IsHorizontal V ħ t (turnAt x i) G ∧ G 0 = v) ∧
        ∀ G, IsHorizontal V ħ t (turnAt x i) G →
          (Q * ρ (Braid.BraidGroup.σ i) * Q⁻¹).val (G 0) = swapLeg V i (G 1) :=
  exists_conj_turnAt_complex h hx

omit [FiniteDimensional ℂ V] in
private theorem isFormalHorizontal_constPath {t : 𝔤 ⊗[ℂ] 𝔤} (c : Fin n → ℂ)
    (w : ℕ → ⨂[ℂ]^n V) : IsFormalHorizontal V t (fun _ => c) fun m _ => w m := by
  intro ξ s
  have hz : pathOperator V t (fun _ => c) s = 0 := by simp [pathOperator, pathCoeff]
  exact ⟨hasDerivAt_const _ _, fun m => by simpa [hz] using hasDerivAt_const s (ξ (w (m + 1)))⟩

/-- **Independence of the loop.** The formal monodromy of a generator is given in the same way by
every deformation of its half-turn through loops of configurations of distinct points with the
same ends: the equations are flat. -/
theorem isFormalMonodromyRep_deformedLoop {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (h : IsFormalMonodromyRep V t n ρ) (i : Fin (n - 1)) (H : ℝ × ℝ → Fin n → ℂ)
    (hH : ∀ a, ContDiff ℝ 2 fun p => H p a) (hinj : ∀ p, Function.Injective (H p))
    (h0 : ∀ s, H (0, s) = halfTurn i s) (hstart : ∀ u, H (u, 0) = H (0, 0))
    (hend : ∀ u, H (u, 1) = H (0, 1)) (G : ℕ → ℝ → ⨂[ℂ]^n V)
    (hG : IsFormalHorizontal V t (fun s => H (1, s)) G) (hG0 : ∀ m, G (m + 1) 0 = 0) (m : ℕ) :
    PowerSeries.coeff m (ρ (Braid.BraidGroup.σ i)).val (G 0 0) = swapLeg V i (G m 1) := by
  obtain ⟨W, hW, hW0, hWs⟩ := exists_squareSection h.1 (H := H) ⟨hH, hinj⟩ (G 0 0)
  have hside : ∀ e, (∀ u, H (u, e) = H (0, e)) → ∀ k, W k (1, e) = W k (0, e) := fun e he k => by
    have h1 := hW.horizontal_fst h.1 ⟨hH, hinj⟩ e
    simp only [he] at h1
    exact formalHorizontal_ext h1 (G' := fun k _ => W k (0, e))
      (isFormalHorizontal_constPath _ _) (fun _ => rfl) k 1
  have hs : ∀ k, G k 1 = W k (1, 1) := fun k =>
    formalHorizontal_ext hG (hW.horizontal_snd h.1 ⟨hH, hinj⟩ 1) (fun l => by
      cases l with
      | zero => exact ((hside 0 hstart 0).trans hW0).symm
      | succ l => exact (hG0 l).trans ((hside 0 hstart _).trans (hWs l)).symm) k 1
  have hhalf : IsFormalHorizontal V t (halfTurn i) fun k s => W k (0, s) := by
    have h1 := hW.horizontal_snd h.1 ⟨hH, hinj⟩ 0
    simp only [h0] at h1
    exact h1
  rw [hs, hside 1 hend, show G 0 0 = W 0 (0, 0) from hW0.symm]
  exact (h.2 i).2 _ hhalf hWs m

end AnyBasePoint

section Link

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

private theorem pow_apply_of_apply_eq_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ W) (y : W) (c : ℂ) (h : A y = c • y) (m : ℕ) : (A ^ m) y = c ^ m • y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

private theorem hasSum_exp_mul (c d : ℂ) :
    HasSum (fun m : ℕ => (c ^ m / (m ! : ℂ)) * d) (Complex.exp c * d) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) c
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h.mul_right d

/-- On two points, when the operator `t_12 + t_21` is `a` times the exchange of the factors plus
`b`: the formal monodromy representation is the expansion in powers of `ħ` of the monodromy
representation. For every vector `x` and every linear form `ξ`, the series
`∑ ħ ^ m ξ (ρ_m x)`, in which `ρ_m` is the coefficient of `ℏ ^ m` of the formal monodromy of the
generator, converges to `ξ (ρ x)`, where `ρ` is the monodromy of the generator for the complex
number `ħ`. -/
theorem hasSum_formal_monodromy_two {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ}
    (hT : leg V t 0 1 + leg V t 1 0 =
      a • swapLeg (n := 2) V 0 + b • 1)
    (ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 V))ˣ) (hρ : IsMonodromyRep V ħ t 2 ρ)
    (ρf : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 V)))ˣ)
    (hρf : IsFormalMonodromyRep V t 2 ρf) (ξ : Module.Dual ℂ (⨂[ℂ]^2 V)) (x : ⨂[ℂ]^2 V) :
    HasSum (fun m : ℕ => ħ ^ m * ξ (PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 0)).val x))
      (ξ ((ρ (Braid.BraidGroup.σ 0)).val x)) := by
  have hP : ∀ y : ⨂[ℂ]^2 V, swapLeg (n := 2) V 0 (swapLeg V 0 y) = y := swapLeg_swapLeg 0
  have hc := ((isFormalMonodromyRep_two_iff t ρf).1 hρf).2
  have hn := ((isMonodromyRep_two_iff hT ρ).1 hρ).2
  set P := swapLeg (n := 2) V 0 with hPdef
  -- the symmetric and the antisymmetric parts
  have hplus : ∀ m : ℕ, PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 0)).val (x + P x) =
      (((a + b) / 4) ^ m / (m ! : ℂ)) • (x + P x) := by
    intro m
    have h1 : ((1 / 4 : ℂ) • (a • P + b • (1 : Module.End ℂ (⨂[ℂ]^2 V)))) (x + P x) =
        ((a + b) / 4) • (x + P x) := by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, map_add, hP]
      module
    rw [hc m, hT, Module.End.mul_apply, LinearMap.smul_apply,
      pow_apply_of_apply_eq_smul _ _ _ h1, map_smul, map_smul, map_add, hP]
    module
  have hminus : ∀ m : ℕ, PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 0)).val (x - P x) =
      -((((b - a) / 4) ^ m / (m ! : ℂ)) • (x - P x)) := by
    intro m
    have h1 : ((1 / 4 : ℂ) • (a • P + b • (1 : Module.End ℂ (⨂[ℂ]^2 V)))) (x - P x) =
        ((b - a) / 4) • (x - P x) := by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, map_sub, hP]
      module
    rw [hc m, hT, Module.End.mul_apply, LinearMap.smul_apply,
      pow_apply_of_apply_eq_smul _ _ _ h1, map_smul, map_smul, map_sub, hP]
    module
  have hx : x = (1 / 2 : ℂ) • ((x + P x) + (x - P x)) := by module
  have hterm : ∀ m : ℕ, ħ ^ m * ξ (PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 0)).val x) =
      (1 / 2 : ℂ) * (((ħ * (a + b) / 4) ^ m / (m ! : ℂ)) * ξ (x + P x) -
        ((ħ * (b - a) / 4) ^ m / (m ! : ℂ)) * ξ (x - P x)) := by
    intro m
    conv_lhs => rw [hx]
    rw [map_smul, map_add, hplus, hminus]
    simp only [map_smul, map_add, map_neg, smul_eq_mul]
    rw [mul_div_assoc ħ, mul_pow, mul_div_assoc ħ, mul_pow]
    ring
  have hsum : HasSum (fun m : ℕ => (1 / 2 : ℂ) * (((ħ * (a + b) / 4) ^ m / (m ! : ℂ)) *
      ξ (x + P x) - ((ħ * (b - a) / 4) ^ m / (m ! : ℂ)) * ξ (x - P x)))
      ((1 / 2 : ℂ) * (Complex.exp (ħ * (a + b) / 4) * ξ (x + P x) -
        Complex.exp (ħ * (b - a) / 4) * ξ (x - P x))) :=
    ((hasSum_exp_mul _ _).sub (hasSum_exp_mul _ _)).mul_left _
  have hval : ξ ((ρ (Braid.BraidGroup.σ 0)).val x) =
      (1 / 2 : ℂ) * (Complex.exp (ħ * (a + b) / 4) * ξ (x + P x) -
        Complex.exp (ħ * (b - a) / 4) * ξ (x - P x)) := by
    rw [hn]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_sub,
      map_smul, smul_eq_mul]
    ring
  rw [hval, funext hterm]
  exact hsum

end Link

section ThreePoints

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- On three points, along the half-turn of the points `0` and `1` the operator of the equations
is `(t_01 + t_10) / 4` plus the terms between the two moving points and the fixed point `2`:
with `e = exp (πi s)` they are `e / (2 (e + 3)) t_02` and `e / (2 (e - 3)) t_12`. -/
theorem pathOperator_halfTurn_three (t : 𝔤 ⊗[ℂ] 𝔤) (s : ℝ) :
    pathOperator V t (halfTurn (n := 3) 0) s =
      (1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) +
        (Complex.exp (Real.pi * Complex.I * s) /
          (2 * (Complex.exp (Real.pi * Complex.I * s) + 3))) •
            leg V t 0 2 +
        (Complex.exp (Real.pi * Complex.I * s) /
          (2 * (Complex.exp (Real.pi * Complex.I * s) - 3))) •
            leg V t 1 2 := by
  have h01 := pathCoeff_halfTurn_pair (n := 3) 0 0 1 rfl rfl s
  have h20 := pathCoeff_halfTurn_fixed (n := 3) 0 2 0 (by decide) (by decide) s
  have h21 := pathCoeff_halfTurn_fixed (n := 3) 0 2 1 (by decide) (by decide) s
  have h02 := pathCoeff_halfTurn_left (n := 3) 0 0 2 rfl (by decide) (by decide) s
  have h12 := pathCoeff_halfTurn_right (n := 3) 0 1 2 rfl (by decide) (by decide) s
  have e1 : (2 * (((2 : Fin 3) : ℕ) : ℂ) - 2 * (((0 : Fin (3 - 1)) : ℕ) : ℂ) - 1) = 3 := by
    norm_num
  rw [e1] at h02 h12
  have h00 : ∀ a : Fin 3, pathCoeff (halfTurn (n := 3) 0) (a, a) s = 0 := fun a => by
    simp [pathCoeff]
  simp only [pathOperator, Fintype.sum_prod_type, Fin.sum_univ_three, h00, h01.1, h01.2, h20, h21,
    h02, h12, zero_smul, add_zero, zero_add, smul_add]
  abel

/-- On three points, along the half-turn of the points `1` and `2` the operator of the equations
is `(t_12 + t_21) / 4` plus the terms between the two moving points and the fixed point `0`:
with `e = exp (πi s)` they are `e / (2 (e + 3)) t_20` and `e / (2 (e - 3)) t_10`. -/
theorem pathOperator_halfTurn_three_one (t : 𝔤 ⊗[ℂ] 𝔤) (s : ℝ) :
    pathOperator V t (halfTurn (n := 3) 1) s =
      (1 / 4 : ℂ) • (leg V t 1 2 + leg V t 2 1) +
        (Complex.exp (Real.pi * Complex.I * s) /
          (2 * (Complex.exp (Real.pi * Complex.I * s) + 3))) •
            leg V t 2 0 +
        (Complex.exp (Real.pi * Complex.I * s) /
          (2 * (Complex.exp (Real.pi * Complex.I * s) - 3))) •
            leg V t 1 0 := by
  have h12 := pathCoeff_halfTurn_pair (n := 3) 1 1 2 rfl rfl s
  have h00 := pathCoeff_halfTurn_fixed (n := 3) 1 0 0 (by decide) (by decide) s
  have h01 := pathCoeff_halfTurn_fixed (n := 3) 1 0 1 (by decide) (by decide) s
  have h02 := pathCoeff_halfTurn_fixed (n := 3) 1 0 2 (by decide) (by decide) s
  have h10 := pathCoeff_halfTurn_left (n := 3) 1 1 0 rfl (by decide) (by decide) s
  have h20 := pathCoeff_halfTurn_right (n := 3) 1 2 0 rfl (by decide) (by decide) s
  have e1 : (2 * (((0 : Fin 3) : ℕ) : ℂ) - 2 * (((1 : Fin (3 - 1)) : ℕ) : ℂ) - 1) = -3 := by
    norm_num
  rw [e1] at h10 h20
  rw [← sub_eq_add_neg] at h10
  rw [sub_neg_eq_add] at h20
  have hd : ∀ a : Fin 3, pathCoeff (halfTurn (n := 3) 1) (a, a) s = 0 := fun a => by
    simp [pathCoeff]
  simp only [pathOperator, Fintype.sum_prod_type, Fin.sum_univ_three, hd, h12.1, h12.2, h01, h02,
    h10, h20, zero_smul, add_zero, zero_add, smul_add]
  abel

/-- Three points `0`, `z`, `1` of which only the middle one moves, as in the equation (8.113) of
the source: along such a path the operator of the equations is
`z' / (2πi) · (t_10 / z + t_12 / (z - 1))`, where `t_10` and `t_12` are the source's `t_12` and
`t_23` (factors are numbered from `0`). -/
theorem pathOperator_three_middle (t : 𝔤 ⊗[ℂ] 𝔤) (z : ℝ → ℂ) (s : ℝ) :
    pathOperator V t (fun u => ![0, z u, 1]) s =
      (deriv z s / (2 * Real.pi * Complex.I)) •
        ((z s)⁻¹ • leg V t 1 0 +
          (z s - 1)⁻¹ • leg V t 1 2) := by
  have e0 : deriv z s / (2 * Real.pi * Complex.I * (z s - 0)) =
      deriv z s / (2 * Real.pi * Complex.I) * (z s)⁻¹ := by
    rw [sub_zero, div_mul_eq_div_div, div_eq_mul_inv]
  have e1 : deriv z s / (2 * Real.pi * Complex.I * (z s - 1)) =
      deriv z s / (2 * Real.pi * Complex.I) * (z s - 1)⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  simp only [pathOperator, pathCoeff, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero, zero_add,
    if_true, e0, e1, smul_add, smul_smul]
  simp

/-- The equation (8.113) of the source, `dF/dz = ℏ / (2πi) · (t_12 / z + t_23 / (z - 1)) F`, is
the system on three points `0`, `z`, `1`: a function is a horizontal section along the segment
in which the middle point `z = s` runs over the real numbers exactly when it solves this
equation at every time `s`. -/
theorem isHorizontal_three_middle_iff (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤)
    (G : ℝ → ⨂[ℂ]^3 V) :
    IsHorizontal V ħ t (fun u : ℝ => ![0, (u : ℂ), 1]) G ↔
      ∀ (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (s : ℝ), HasDerivAt (fun u => ξ (G u))
        (ξ ((ħ / (2 * Real.pi * Complex.I)) •
          ((s : ℂ)⁻¹ • leg V t 1 0 (G s) +
            ((s : ℂ) - 1)⁻¹ • leg V t 1 2 (G s)))) s := by
  have hd : ∀ s : ℝ, deriv (fun u : ℝ => (u : ℂ)) s = 1 := fun s =>
    ((hasDerivAt_id s).ofReal_comp).deriv
  have key : ∀ s : ℝ, ħ • pathOperator V t (fun u : ℝ => ![0, (u : ℂ), 1]) s (G s) =
      (ħ / (2 * Real.pi * Complex.I)) •
          ((s : ℂ)⁻¹ • leg V t 1 0 (G s) +
            ((s : ℂ) - 1)⁻¹ • leg V t 1 2 (G s)) := fun s => by
    rw [pathOperator_three_middle, hd]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_smul]
    congr 1
    ring
  constructor
  · intro h ξ s
    have h1 := h ξ s
    rwa [key] at h1
  · intro h ξ s
    rw [key]
    exact h ξ s

/-- The real part of `exp (πi s)` is at most `1` in absolute value. -/
theorem abs_re_exp_le (s : ℝ) : |(Complex.exp (Real.pi * Complex.I * s)).re| ≤ 1 := by
  have h2 : (Real.pi : ℂ) * Complex.I * (s : ℂ) = ((Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2]
  have h1 := Complex.abs_re_le_norm (Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I))
  rwa [Complex.norm_exp_ofReal_mul_I] at h1

/-- The derivative of `log (3 + exp (πi s))`. -/
theorem hasDerivAt_log_three_add (s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.log (3 + Complex.exp (Real.pi * Complex.I * u)))
      (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s) /
        (3 + Complex.exp (Real.pi * Complex.I * s))) s := by
  have h := hasDerivAt_circle 2 1 1 s
  have hf : (fun u : ℝ => (2 : ℂ) + (1 + 1 * Complex.exp (Real.pi * Complex.I * u)) / 1) =
      fun u : ℝ => 3 + Complex.exp (Real.pi * Complex.I * u) := by
    funext u
    ring
  rw [hf] at h
  have hmem : 3 + Complex.exp (Real.pi * Complex.I * s) ∈ Complex.slitPlane := by
    refine Or.inl ?_
    have h1 := abs_le.1 (abs_re_exp_le s)
    rw [Complex.add_re]
    norm_num
    linarith [h1.1]
  have h2 := h.clog_real hmem
  convert h2 using 1
  ring

/-- The derivative of `log (3 - exp (πi s))`. -/
theorem hasDerivAt_log_three_sub (s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.log (3 - Complex.exp (Real.pi * Complex.I * u)))
      (-(Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) /
        (3 - Complex.exp (Real.pi * Complex.I * s))) s := by
  have h := hasDerivAt_circle 2 (-1) 1 s
  have hf : (fun u : ℝ => (2 : ℂ) + (1 + -1 * Complex.exp (Real.pi * Complex.I * u)) / 1) =
      fun u : ℝ => 3 - Complex.exp (Real.pi * Complex.I * u) := by
    funext u
    ring
  rw [hf] at h
  have hmem : 3 - Complex.exp (Real.pi * Complex.I * s) ∈ Complex.slitPlane := by
    refine Or.inl ?_
    have h1 := abs_le.1 (abs_re_exp_le s)
    rw [Complex.sub_re]
    norm_num
    linarith [h1.2]
  have h2 := h.clog_real hmem
  convert h2 using 1
  ring

/-- The values of the two logarithms at the ends of the half-turn: `log 4` and `log 2`, in the
two orders. -/
theorem log_three_add_sub_ends :
    Complex.log (3 + Complex.exp (Real.pi * Complex.I * (1 : ℝ))) -
        Complex.log (3 + Complex.exp (Real.pi * Complex.I * (0 : ℝ))) = -(Real.log 2 : ℂ) ∧
      Complex.log (3 - Complex.exp (Real.pi * Complex.I * (1 : ℝ))) -
        Complex.log (3 - Complex.exp (Real.pi * Complex.I * (0 : ℝ))) = (Real.log 2 : ℂ) := by
  have h1 : Complex.exp (Real.pi * Complex.I * ((1 : ℝ) : ℂ)) = -1 := by
    simp [Complex.exp_pi_mul_I]
  have h0 : Complex.exp (Real.pi * Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have h2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h4 : Complex.log 4 = 2 * (Real.log 2 : ℂ) := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← h,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [h1, h0]
  norm_num
  rw [h2, h4]
  constructor <;> ring

/-- The integral from `0` to `u` of `a / 4 + b e / (2 (e + 3)) + c e / (2 (e - 3))`, where
`e = exp (πi s)`: without the factor `ħ`, the exponent of a horizontal section along a half-turn
on three points on a common eigenvector of the three operators. -/
noncomputable def phase (a b c : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) * (a / 4) +
    (Complex.log (3 + Complex.exp (Real.pi * Complex.I * u)) - Complex.log 4) /
      (2 * Real.pi * Complex.I) * b +
    (Complex.log (3 - Complex.exp (Real.pi * Complex.I * u)) - Complex.log 2) /
      (2 * Real.pi * Complex.I) * c

theorem phase_zero (a b c : ℂ) : phase a b c 0 = 0 := by
  have h4 : (3 : ℂ) + 1 = 4 := by norm_num
  have h2 : (3 : ℂ) - 1 = 2 := by norm_num
  simp [phase, h4, h2]

theorem phase_one (a b c : ℂ) :
    phase a b c 1 = a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b) := by
  have h2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h4 : Complex.log 4 = 2 * (Real.log 2 : ℂ) := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← h,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have e1 : (3 : ℂ) + -1 = 2 := by norm_num
  have e2 : (3 : ℂ) - -1 = 4 := by norm_num
  simp only [phase, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I, e1, e2, h2, h4]
  ring

theorem hasDerivAt_phase (a b c : ℂ) (u : ℝ) :
    HasDerivAt (phase a b c) (a / 4 +
      b * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) + 3))) +
      c * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) - 3)))) u := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have d1 := hid.mul_const (a / 4)
  have d2 := (((hasDerivAt_log_three_add u).sub_const (Complex.log 4)).div_const
    (2 * Real.pi * Complex.I)).mul_const b
  have d3 := (((hasDerivAt_log_three_sub u).sub_const (Complex.log 2)).div_const
    (2 * Real.pi * Complex.I)).mul_const c
  refine ((d1.add d2).add d3).congr_deriv ?_
  have hp : 3 + Complex.exp (Real.pi * Complex.I * u) ≠ 0 := by
    intro h0
    have h1 := abs_le.1 (abs_re_exp_le u)
    have h2 := congrArg Complex.re h0
    rw [Complex.add_re] at h2
    norm_num at h2
    linarith [h1.1]
  have hm : 3 - Complex.exp (Real.pi * Complex.I * u) ≠ 0 := by
    intro h0
    have h1 := abs_le.1 (abs_re_exp_le u)
    have h2 := congrArg Complex.re h0
    rw [Complex.sub_re] at h2
    norm_num at h2
    linarith [h1.2]
  have hp' : Complex.exp (Real.pi * Complex.I * u) + 3 ≠ 0 := by rwa [add_comm]
  have hm' : Complex.exp (Real.pi * Complex.I * u) - 3 ≠ 0 := fun h0 =>
    hm (by linear_combination -h0)
  field_simp
  ring

/-- A complex function `f` on the line with
`f' = ħ (a / 4 + b e / (2 (e + 3)) + c e / (2 (e - 3))) f`, where `e = exp (πi s)`, is
`exp (ħ phase)` times its value at `0`. -/
theorem eq_exp_phase_mul_of_hasDerivAt (f : ℝ → ℂ) (ħ a b c : ℂ)
    (h : ∀ u : ℝ, HasDerivAt f (ħ * (a / 4 +
      b * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) + 3))) +
      c * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) - 3)))) * f u) u) (s : ℝ) :
    f s = Complex.exp (ħ * phase a b c s) * f 0 := by
  have hg : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-(ħ * phase a b c u)) * f u) 0 u :=
    fun u => by
      have h1 := ((((hasDerivAt_phase a b c u).const_mul ħ).neg).cexp).mul (h u)
      refine h1.congr_deriv ?_
      ring
  have hconst := eq_of_hasDerivAt_of_eq_zero
    (fun u : ℝ => Complex.exp (-(ħ * phase a b c u)) * f u)
    (fun _ => Complex.exp (-(ħ * phase a b c 0)) * f 0) (fun _ => 0) hg
    (fun u => hasDerivAt_const u _) rfl s
  simp only [phase_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add]
  simp

/-- For such a function the value at `1` is `exp (ħ (a / 4 + (c - b) log 2 / (2πi)))` times the
value at `0`. -/
theorem eq_exp_mul_of_hasDerivAt_three (f : ℝ → ℂ) (ħ a b c : ℂ)
    (h : ∀ u : ℝ, HasDerivAt f (ħ * (a / 4 +
      b * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) + 3))) +
      c * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) - 3)))) * f u) u) :
    f 1 = Complex.exp (ħ * (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b))) *
      f 0 := by
  rw [eq_exp_phase_mul_of_hasDerivAt f ħ a b c h 1, phase_one]

/-- **Three points.** On three points, along the half-turn of the points `0` and `1` with the
point `2` fixed: a linear form `ξ` with `ξ ∘ (t_01 + t_10) = a ξ`, `ξ ∘ t_02 = b ξ` and
`ξ ∘ t_12 = c ξ` takes on the end value of a horizontal section `exp (ħ (a / 4 + κ (c - b)))`
times its value on the initial value, where `κ = log 2 / (2πi)`. The operators between the
moving points and the fixed point enter through `κ`: the point `0` ends twice as near to the
point `2` as it starts, and the point `1` twice as far. -/
theorem isHorizontal_three_eigen {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {G : ℝ → ⨂[ℂ]^3 V}
    (h : IsHorizontal V ħ t (halfTurn (n := 3) 0) G) (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 0 1 + leg V t 1 0) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 0 2 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 2 = c • ξ) :
    ξ (G 1) = Complex.exp (ħ * (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b))) *
      ξ (G 0) := by
  have key := eq_exp_mul_of_hasDerivAt_three (fun u => ξ (G u)) ħ a b c (fun u => ?_)
  · simpa using key
  · refine (h ξ u).congr_deriv ?_
    have ha' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G u)) ha
    have hb' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G u)) hb
    have hc' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G u)) hc
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      smul_eq_mul] at ha' hb' hc'
    rw [pathOperator_halfTurn_three]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
    rw [ha', hb', hc']
    ring

/-- The same along the half-turn of the points `1` and `2` with the point `0` fixed: a linear
form `ξ` with `ξ ∘ (t_12 + t_21) = a ξ`, `ξ ∘ t_20 = b ξ` and `ξ ∘ t_10 = c ξ` takes on the end
value of a horizontal section `exp (ħ (a / 4 + κ (c - b)))` times its value on the initial
value, where `κ = log 2 / (2πi)`. -/
theorem isHorizontal_three_eigen_one {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {G : ℝ → ⨂[ℂ]^3 V}
    (h : IsHorizontal V ħ t (halfTurn (n := 3) 1) G) (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 1 2 + leg V t 2 1) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 2 0 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 0 = c • ξ) :
    ξ (G 1) = Complex.exp (ħ * (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b))) *
      ξ (G 0) := by
  have key := eq_exp_mul_of_hasDerivAt_three (fun u => ξ (G u)) ħ a b c (fun u => ?_)
  · simpa using key
  · refine (h ξ u).congr_deriv ?_
    have ha' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G u)) ha
    have hb' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G u)) hb
    have hc' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G u)) hc
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      smul_eq_mul] at ha' hb' hc'
    rw [pathOperator_halfTurn_three_one]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
    rw [ha', hb', hc']
    ring

/-- The derivative of `Φ ^ (m + 1) / (m + 1)!` is `Φ ^ m / m!` times the derivative of `Φ`. -/
theorem hasDerivAt_pow_succ_div_factorial {Φ : ℝ → ℂ} {Φ' : ℂ} {u : ℝ} (h : HasDerivAt Φ Φ' u)
    (m : ℕ) : HasDerivAt (fun u : ℝ => Φ u ^ (m + 1) / ((m + 1)! : ℂ))
      (Φ u ^ m / (m ! : ℂ) * Φ') u := by
  have h2 := (h.pow (m + 1)).div_const ((m + 1)! : ℂ)
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hf : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  refine h2.congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- A family of complex functions on the line with `f_0' = 0`, `f_{m+1}(0) = 0` and
`f_{m+1}' = (a / 4 + b e / (2 (e + 3)) + c e / (2 (e - 3))) f_m`, where `e = exp (πi s)`:
`f_m` is `phase ^ m / m!` times the value of `f_0`. -/
theorem eq_phase_pow_mul_of_hasDerivAt (f : ℕ → ℝ → ℂ) (a b c : ℂ)
    (h0 : ∀ u : ℝ, HasDerivAt (f 0) 0 u)
    (h : ∀ (m : ℕ) (u : ℝ), HasDerivAt (f (m + 1)) ((a / 4 +
      b * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) + 3))) +
      c * (Complex.exp (Real.pi * Complex.I * u) /
        (2 * (Complex.exp (Real.pi * Complex.I * u) - 3)))) * f m u) u)
    (hinit : ∀ m, f (m + 1) 0 = 0) (m : ℕ) (s : ℝ) :
    f m s = phase a b c s ^ m / (m ! : ℂ) * f 0 0 := by
  induction m generalizing s with
  | zero =>
    have h1 := eq_of_hasDerivAt_of_eq_zero (f 0) (fun _ => f 0 0) (fun _ => 0) h0
      (fun u => hasDerivAt_const u _) rfl s
    simpa using h1
  | succ m ih =>
    refine eq_of_hasDerivAt_of_eq_zero (f (m + 1))
      (fun u => phase a b c u ^ (m + 1) / ((m + 1)! : ℂ) * f 0 0) _ (fun u => h m u)
      (fun u => ?_) ?_ s
    · have h1 := (hasDerivAt_pow_succ_div_factorial (hasDerivAt_phase a b c u) m).mul_const (f 0 0)
      refine h1.congr_deriv ?_
      rw [ih u]
      ring
    · simp [hinit m, phase_zero]

/-- **Three points, formal.** On three points, along the half-turn of the points `0` and `1`
with the point `2` fixed: a linear form `ξ` with `ξ ∘ (t_01 + t_10) = a ξ`, `ξ ∘ t_02 = b ξ` and
`ξ ∘ t_12 = c ξ` takes on the end value of the coefficient of `ℏ ^ m` of a formal horizontal
section, whose initial value has no higher terms, `(a / 4 + κ (c - b)) ^ m / m!` times its value
on the initial value, where `κ = log 2 / (2πi)`. -/
theorem isFormalHorizontal_three_eigen {t : 𝔤 ⊗[ℂ] 𝔤} {G : ℕ → ℝ → ⨂[ℂ]^3 V}
    (h : IsFormalHorizontal V t (halfTurn (n := 3) 0) G) (h0 : ∀ m, G (m + 1) 0 = 0)
    (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 0 1 + leg V t 1 0) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 0 2 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 2 = c • ξ) (m : ℕ) :
    ξ (G m 1) = (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b)) ^ m / (m ! : ℂ) *
      ξ (G 0 0) := by
  have key := eq_phase_pow_mul_of_hasDerivAt (fun m u => ξ (G m u)) a b c (fun u => (h ξ u).1)
    (fun m u => ?_) (fun m => by simp [h0 m]) m 1
  · rw [phase_one] at key
    exact key
  · refine ((h ξ u).2 m).congr_deriv ?_
    have ha' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G m u)) ha
    have hb' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G m u)) hb
    have hc' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G m u)) hc
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      smul_eq_mul] at ha' hb' hc'
    rw [pathOperator_halfTurn_three]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
    rw [ha', hb', hc']
    ring

/-- The same along the half-turn of the points `1` and `2` with the point `0` fixed, for a
linear form `ξ` with `ξ ∘ (t_12 + t_21) = a ξ`, `ξ ∘ t_20 = b ξ` and `ξ ∘ t_10 = c ξ`. -/
theorem isFormalHorizontal_three_eigen_one {t : 𝔤 ⊗[ℂ] 𝔤}
    {G : ℕ → ℝ → ⨂[ℂ]^3 V}
    (h : IsFormalHorizontal V t (halfTurn (n := 3) 1) G) (h0 : ∀ m, G (m + 1) 0 = 0)
    (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 1 2 + leg V t 2 1) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 2 0 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 0 = c • ξ) (m : ℕ) :
    ξ (G m 1) = (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b)) ^ m / (m ! : ℂ) *
      ξ (G 0 0) := by
  have key := eq_phase_pow_mul_of_hasDerivAt (fun m u => ξ (G m u)) a b c (fun u => (h ξ u).1)
    (fun m u => ?_) (fun m => by simp [h0 m]) m 1
  · rw [phase_one] at key
    exact key
  · refine ((h ξ u).2 m).congr_deriv ?_
    have ha' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G m u)) ha
    have hb' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G m u)) hb
    have hc' := congrArg (fun g : Module.Dual ℂ (⨂[ℂ]^3 V) => g (G m u)) hc
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      smul_eq_mul] at ha' hb' hc'
    rw [pathOperator_halfTurn_three_one]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
    rw [ha', hb', hc']
    ring

variable [FiniteDimensional ℂ V]

/-- **Three points, first order.** On three points, for every Lie algebra and every module: the
coefficient of `ℏ` of the formal monodromy of the generator `σ 0`, the half-turn of the points
`0` and `1` with the point `2` fixed, is the exchange of the factors `0` and `1` composed with
`(t_01 + t_10) / 4 + (log 2 / 2πi) (t_12 - t_02)`. The terms between the moving points and the
fixed point enter through `log 2`: the point `0` ends twice as near to the point `2` as it
starts, and the point `1` twice as far. -/
theorem isFormalMonodromyRep_three_coeff_one {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 V)))ˣ}
    (h : IsFormalMonodromyRep V t 3 ρ) :
    PowerSeries.coeff 1 (ρ (Braid.BraidGroup.σ 0)).val =
      swapLeg V 0 * ((1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) +
        ((Real.log 2 : ℂ) / (2 * Real.pi * Complex.I)) •
          (leg V t 1 2 - leg V t 0 2)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  refine LinearMap.ext fun v => ?_
  obtain ⟨G, hG, rfl, hG0⟩ := (h.2 0).1 v
  rw [(h.2 0).2 G hG hG0 1, Module.End.mul_apply]
  congr 1
  refine eq_of_forall_dual_apply_eq fun ξ => ?_
  set w := G 0 0 with hw
  have key := eq_of_hasDerivAt_of_eq_zero (fun u => ξ (G 1 u))
    (fun u : ℝ => (u : ℂ) * ξ (((1 / 4 : ℂ) • (leg V t 0 1 +
          leg V t 1 0) : Module.End ℂ (⨂[ℂ]^3 V)) w) +
      ((Complex.log (3 + Complex.exp (Real.pi * Complex.I * u)) -
          Complex.log (3 + Complex.exp (Real.pi * Complex.I * (0 : ℝ)))) /
        (2 * Real.pi * Complex.I)) * ξ (leg V t 0 2 w) +
      ((Complex.log (3 - Complex.exp (Real.pi * Complex.I * u)) -
          Complex.log (3 - Complex.exp (Real.pi * Complex.I * (0 : ℝ)))) /
        (2 * Real.pi * Complex.I)) * ξ (leg V t 1 2 w))
    (fun u => ξ (pathOperator V t (halfTurn (n := 3) 0) u w)) (fun u => ?_) (fun u => ?_) ?_ 1
  · rw [key, log_three_add_sub_ends.1, log_three_add_sub_ends.2]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul,
      map_sub, smul_eq_mul, Complex.ofReal_one]
    ring
  · have h1 := (hG ξ u).2 0
    rwa [isFormalHorizontal_zero_eq hG u] at h1
  · have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have d1 := hid.mul_const (ξ (((1 / 4 : ℂ) • (leg V t 0 1 +
      leg V t 1 0) : Module.End ℂ (⨂[ℂ]^3 V)) w))
    have d2 := (((hasDerivAt_log_three_add u).sub_const
      (Complex.log (3 + Complex.exp (Real.pi * Complex.I * (0 : ℝ))))).div_const
        (2 * Real.pi * Complex.I)).mul_const (ξ (leg V t 0 2 w))
    have d3 := (((hasDerivAt_log_three_sub u).sub_const
      (Complex.log (3 - Complex.exp (Real.pi * Complex.I * (0 : ℝ))))).div_const
        (2 * Real.pi * Complex.I)).mul_const (ξ (leg V t 1 2 w))
    refine ((d1.add d2).add d3).congr_deriv ?_
    rw [pathOperator_halfTurn_three]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
    have hp : 3 + Complex.exp (Real.pi * Complex.I * u) ≠ 0 := by
      intro h0
      have h1 := abs_le.1 (abs_re_exp_le u)
      have h2 := congrArg Complex.re h0
      rw [Complex.add_re] at h2
      norm_num at h2
      linarith [h1.1]
    have hm : 3 - Complex.exp (Real.pi * Complex.I * u) ≠ 0 := by
      intro h0
      have h1 := abs_le.1 (abs_re_exp_le u)
      have h2 := congrArg Complex.re h0
      rw [Complex.sub_re] at h2
      norm_num at h2
      linarith [h1.2]
    have hp' : Complex.exp (Real.pi * Complex.I * u) + 3 ≠ 0 := by rwa [add_comm]
    have hm' : Complex.exp (Real.pi * Complex.I * u) - 3 ≠ 0 := fun h0 =>
      hm (by linear_combination -h0)
    field_simp
    ring
  · simp [hG0 0]

/-- **Three points, the monodromy.** For the monodromy representation on three points and a
linear form `ξ` with `ξ ∘ (t_01 + t_10) = a ξ`, `ξ ∘ t_02 = b ξ` and `ξ ∘ t_12 = c ξ`: the
monodromy of the generator `σ 0`, read back through the exchange of the factors `0` and `1`,
multiplies `ξ` by `exp (ħ (a / 4 + κ (c - b)))`, where `κ = log 2 / (2πi)`. For `b = c` this is
the value `exp (ħ a / 4)` on two points; the operators `t_02` and `t_12` between the moving
points and the fixed point change it as soon as `b ≠ c`. -/
theorem isMonodromyRep_three_eigen {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 V))ˣ} (h : IsMonodromyRep V ħ t 3 ρ)
    (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 0 1 + leg V t 1 0) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 0 2 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 2 = c • ξ) (v : ⨂[ℂ]^3 V) :
    ξ (swapLeg V 0 ((ρ (Braid.BraidGroup.σ 0)).val v)) =
      Complex.exp (ħ * (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b))) * ξ v := by
  obtain ⟨G, hG, rfl⟩ := (h.2 0).1 v
  rw [(h.2 0).2 G hG, swapLeg_swapLeg, isHorizontal_three_eigen hG ξ a b c ha hb hc]

/-- The same for the generator `σ 1`, the half-turn of the points `1` and `2` with the point `0`
fixed: for a linear form `ξ` with `ξ ∘ (t_12 + t_21) = a ξ`, `ξ ∘ t_20 = b ξ` and
`ξ ∘ t_10 = c ξ`, the monodromy of `σ 1`, read back through the exchange of the factors `1` and
`2`, multiplies `ξ` by `exp (ħ (a / 4 + κ (c - b)))`. -/
theorem isMonodromyRep_three_eigen_one {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 V))ˣ} (h : IsMonodromyRep V ħ t 3 ρ)
    (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 1 2 + leg V t 2 1) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 2 0 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 0 = c • ξ) (v : ⨂[ℂ]^3 V) :
    ξ (swapLeg V 1 ((ρ (Braid.BraidGroup.σ 1)).val v)) =
      Complex.exp (ħ * (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b))) * ξ v := by
  obtain ⟨G, hG, rfl⟩ := (h.2 1).1 v
  rw [(h.2 1).2 G hG, swapLeg_swapLeg, isHorizontal_three_eigen_one hG ξ a b c ha hb hc]

/-- **Three points, the formal monodromy.** For the formal monodromy representation on three
points and a linear form `ξ` with `ξ ∘ (t_01 + t_10) = a ξ`, `ξ ∘ t_02 = b ξ` and
`ξ ∘ t_12 = c ξ`: the coefficient of `ℏ ^ m` of the monodromy of the generator `σ 0`, read back
through the exchange of the factors `0` and `1`, multiplies `ξ` by
`(a / 4 + κ (c - b)) ^ m / m!`, where `κ = log 2 / (2πi)`: the monodromy acts on `ξ` by the
series `exp (ℏ (a / 4 + κ (c - b)))`. -/
theorem isFormalMonodromyRep_three_eigen {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 V)))ˣ}
    (h : IsFormalMonodromyRep V t 3 ρ) (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 0 1 + leg V t 1 0) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 0 2 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 2 = c • ξ) (m : ℕ) (v : ⨂[ℂ]^3 V) :
    ξ (swapLeg V 0 (PowerSeries.coeff m (ρ (Braid.BraidGroup.σ 0)).val v)) =
      (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b)) ^ m / (m ! : ℂ) * ξ v := by
  obtain ⟨G, hG, rfl, hG0⟩ := (h.2 0).1 v
  rw [(h.2 0).2 G hG hG0 m, swapLeg_swapLeg,
    isFormalHorizontal_three_eigen hG hG0 ξ a b c ha hb hc m]

/-- The same for the generator `σ 1`, for a linear form `ξ` with `ξ ∘ (t_12 + t_21) = a ξ`,
`ξ ∘ t_20 = b ξ` and `ξ ∘ t_10 = c ξ`. -/
theorem isFormalMonodromyRep_three_eigen_one {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 V)))ˣ}
    (h : IsFormalMonodromyRep V t 3 ρ) (ξ : Module.Dual ℂ (⨂[ℂ]^3 V)) (a b c : ℂ)
    (ha : ξ ∘ₗ (leg V t 1 2 + leg V t 2 1) =
      a • ξ)
    (hb : ξ ∘ₗ leg V t 2 0 = b • ξ)
    (hc : ξ ∘ₗ leg V t 1 0 = c • ξ) (m : ℕ) (v : ⨂[ℂ]^3 V) :
    ξ (swapLeg V 1 (PowerSeries.coeff m (ρ (Braid.BraidGroup.σ 1)).val v)) =
      (a / 4 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * (c - b)) ^ m / (m ! : ℂ) * ξ v := by
  obtain ⟨G, hG, rfl, hG0⟩ := (h.2 1).1 v
  rw [(h.2 1).2 G hG hG0 m, swapLeg_swapLeg,
    isFormalHorizontal_three_eigen_one hG hG0 ξ a b c ha hb hc m]

end ThreePoints

section Line

attribute [local instance] LieRing.ofAssociativeRing

/-- On the abelian Lie algebra `ℂ` the tensor `1 ⊗ 1` is symmetric and invariant. -/
theorem isSymmInvariantTensor_one_tmul_one :
    LieAlgebra.IsSymmInvariantTensor ℂ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  refine ⟨TensorProduct.comm_tmul ℂ ℂ ℂ 1 1, fun x => ?_⟩
  rw [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, mul_comm, sub_self,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`, acting on `ℂ` by zero, on two points: the
formal monodromy representation exists. -/
theorem exists_isFormalMonodromyRep_line :
    ∃ ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 ℂ)))ˣ,
      IsFormalMonodromyRep ℂ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ :=
  exists_isFormalMonodromyRep_two _ isSymmInvariantTensor_one_tmul_one

/-- The abelian Lie algebra `ℂ` acting on `ℂ` by zero, on two points, for `ħ = 0`: the
monodromy representation exists and its generator is the exchange of the two factors. -/
theorem exists_isMonodromyRep_line_zero :
    ∃ ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 ℂ))ˣ,
      IsMonodromyRep ℂ 0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ ∧
        (ρ (Braid.BraidGroup.σ 0)).val = swapLeg ℂ 0 := by
  refine ⟨Braid.BraidGroup.lift
    (fun _ => ⟨swapLeg ℂ 0, swapLeg ℂ 0, swapLeg_mul_self 0, swapLeg_mul_self 0⟩)
    (fun i j h => ?_) (fun i j h => ?_), ?_, ?_⟩
  · have := j.isLt
    omega
  · have := j.isLt
    omega
  · rw [isMonodromyRep_zero_iff]
    refine ⟨isSymmInvariantTensor_one_tmul_one, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    rw [Braid.BraidGroup.lift_σ]
  · rw [Braid.BraidGroup.lift_σ]

end Line

section Plane

attribute [local instance] LieRing.ofAssociativeRing

/-- In the abelian Lie algebra `ℂ²` every tensor is invariant, and the tensor `e₀ ⊗ e₁` is not
symmetric. So the equations written with it have no monodromy representation, on any number of
points and for any `ħ`; here `ℂ²` acts on itself by zero. -/
theorem not_isMonodromyRep_plane_tmul (ħ : ℂ) (n : ℕ)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n (Fin 2 → ℂ)))ˣ) :
    ¬ IsMonodromyRep (𝔤 := Fin 2 → ℂ) (Fin 2 → ℂ) ħ
      ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) n ρ := by
  rintro ⟨⟨h, -⟩, -⟩
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))) h
  simp at h2

/-- Likewise the formal equations written with the tensor `e₀ ⊗ e₁` of the abelian Lie algebra
`ℂ²`, which is invariant and not symmetric, have no formal monodromy representation. -/
theorem not_isFormalMonodromyRep_plane_tmul (n : ℕ)
    (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n (Fin 2 → ℂ))))ˣ) :
    ¬ IsFormalMonodromyRep (𝔤 := Fin 2 → ℂ) (Fin 2 → ℂ)
      ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) n ρ := by
  rintro ⟨⟨h, -⟩, -⟩
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))) h
  simp at h2

end Plane

section Scalars

attribute [local instance] LieRing.ofAssociativeRing LieRingModule.ofAssociativeModule
  LieModule.ofAssociativeModule

/-- The tensor `1 ⊗ 1` is the Casimir tensor of the form `x y` on the line. -/
theorem casimirTensor_mul :
    LieAlgebra.casimirTensor (LinearMap.mul ℂ ℂ) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
  have h := LieAlgebra.casimirTensor_lineForm ℂ 1
  simpa [LieAlgebra.lineForm] using h

/-- For the abelian Lie algebra `ℂ` acting on the line by multiplication, the tensor `1 ⊗ 1`
acts on any two factors of a tensor power as the identity. -/
theorem leg_one_tmul_one {n : ℕ} (a b : Fin n) :
    leg (n := n) (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) a b = 1 := by
  rw [leg_tmul]
  have h1 : LieModule.toEnd ℂ ℂ (Fin 1 → ℂ) 1 = 1 := by
    ext v
    simp [lie_eq_smul]
  have h2 : ∀ c : Fin n, legOne (n := n) (Fin 1 → ℂ) c 1 = 1 := by
    intro c
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.one_apply]
    rw [legOne_tprod, Module.End.one_apply, Function.update_eq_self]
  rw [h1, h2, h2, one_mul]

/-- The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`, acting on the line by multiplication, on
two points: the formal monodromy representation exists. -/
theorem exists_isFormalMonodromyRep_scalars :
    ∃ ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))))ˣ,
      IsFormalMonodromyRep (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ :=
  exists_isFormalMonodromyRep_two _ isSymmInvariantTensor_one_tmul_one

/-- In this case the formal monodromy of the generator is the exchange of the two factors times
`exp (ℏ / 2)`: the coefficient of `ℏ ^ m` is the exchange times `(1 / 2) ^ m / m!`. -/
theorem isFormalMonodromyRep_scalars_coeff
    (ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))))ˣ)
    (h : IsFormalMonodromyRep (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ) (m : ℕ) :
    PowerSeries.coeff m (ρ (Braid.BraidGroup.σ 0)).val =
      ((1 / 2 : ℂ) ^ m / (m ! : ℂ)) • swapLeg (Fin 1 → ℂ) 0 := by
  rw [((isFormalMonodromyRep_two_iff _ ρ).1 h).2 m, leg_one_tmul_one, leg_one_tmul_one]
  have h2 : ((1 / 4 : ℂ) • ((1 : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))) + 1)) =
      (1 / 2 : ℂ) • (1 : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))) := by
    rw [← two_smul ℂ (1 : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))), smul_smul]
    norm_num
  rw [h2, smul_pow, one_pow, smul_smul, mul_smul_comm, mul_one]
  congr 1
  ring

/-- In this case the monodromy representation exists for every complex `ħ`, and it sends the
generator to the exchange of the two factors times `exp (ħ / 2)`. -/
theorem isMonodromyRep_scalars (ħ : ℂ) :
    (∃ ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)))ˣ,
      IsMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ) ∧
    ∀ ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)))ˣ,
      IsMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ →
        (ρ (Braid.BraidGroup.σ 0)).val = Complex.exp (ħ / 2) • swapLeg (Fin 1 → ℂ) 0 := by
  have hT : leg (n := 2) (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 0 1 +
      leg (n := 2) (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 0 =
      (0 : ℂ) • swapLeg (n := 2) (Fin 1 → ℂ) 0 + (2 : ℂ) • 1 := by
    rw [leg_one_tmul_one, leg_one_tmul_one, zero_smul, zero_add, two_smul]
  refine ⟨exists_isMonodromyRep_two ħ hT isSymmInvariantTensor_one_tmul_one,
    fun ρ h => ?_⟩
  rw [((isMonodromyRep_two_iff hT ρ).1 h).2]
  have h1 : ħ * (0 + 2) / 4 = ħ / 2 := by ring
  have h2 : ħ * (2 - 0) / 4 = ħ / 2 := by ring
  rw [h1, h2, sub_self, zero_div, zero_smul, add_zero, add_self_div_two]

/-- On a tensor power of the line every exchange of two factors is the identity. -/
theorem swapLeg_scalars {n : ℕ} (i : Fin (n - 1)) : swapLeg (n := n) (Fin 1 → ℂ) i = 1 := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have key : ∀ g : Fin n → Fin 1 → ℂ,
      tprod ℂ g = (∏ k, g k 0) • tprod ℂ fun _ : Fin n => fun _ : Fin 1 => (1 : ℂ) := by
    intro g
    have hg : g = fun k => g k 0 • fun _ : Fin 1 => (1 : ℂ) := by
      funext k j
      rw [Subsingleton.elim j 0]
      simp
    conv_lhs => rw [hg]
    exact (PiTensorProduct.tprod ℂ).map_smul_univ _ _
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.one_apply]
  rw [swapLeg_tprod i ⟨i.val, Nat.lt_of_succ_lt hi⟩ ⟨i.val + 1, hi⟩ rfl rfl, key f, key (f ∘ _)]
  congr 1
  exact Equiv.prod_comp (Equiv.swap _ _) fun k => f k 0

/-- In this case, on three points the operator of the equations along either half-turn is the
scalar `1 / 2 + e / (2 (e + 3)) + e / (2 (e - 3))` with `e = exp (πi s)`. -/
theorem pathOperator_scalars_three (i : Fin (3 - 1)) (s : ℝ) :
    pathOperator (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) i) s =
      ((2 : ℂ) / 4 +
        1 * (Complex.exp (Real.pi * Complex.I * s) /
          (2 * (Complex.exp (Real.pi * Complex.I * s) + 3))) +
        1 * (Complex.exp (Real.pi * Complex.I * s) /
          (2 * (Complex.exp (Real.pi * Complex.I * s) - 3)))) • 1 := by
  have h : i = 0 ∨ i = 1 := by
    have := i.isLt
    rcases Nat.lt_or_ge i.val 1 with h | h
    · exact Or.inl (Fin.ext (by change i.val = 0; omega))
    · exact Or.inr (Fin.ext (by change i.val = 1; omega))
  rcases h with rfl | rfl
  · rw [pathOperator_halfTurn_three]
    simp only [leg_one_tmul_one]
    module
  · rw [pathOperator_halfTurn_three_one]
    simp only [leg_one_tmul_one]
    module

/-- In this case the horizontal sections along either half-turn on three points are the
multiples `exp (ħ Φ(s)) v` of their initial value, where `Φ` is the primitive of the scalar. -/
theorem isHorizontal_scalars_three (ħ : ℂ) (i : Fin (3 - 1)) (v : ⨂[ℂ]^3 (Fin 1 → ℂ)) :
    IsHorizontal (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) i)
      fun s => Complex.exp (ħ * phase 2 1 1 s) • v := by
  intro ξ s
  rw [pathOperator_scalars_three]
  have h1 := (((hasDerivAt_phase 2 1 1 s).const_mul ħ).cexp).mul_const (ξ v)
  simp only [map_smul, smul_eq_mul, LinearMap.smul_apply, Module.End.one_apply]
  refine h1.congr_deriv ?_
  ring

/-- In this case every horizontal section along either half-turn on three points ends at
`exp (ħ / 2)` times its initial value: the terms between the moving points and the fixed point
cancel, since the two operators are equal, the point that moves towards the fixed point ends
twice as near to it and the other one twice as far. -/
theorem isHorizontal_scalars_three_end {ħ : ℂ} {i : Fin (3 - 1)} {G : ℝ → ⨂[ℂ]^3 (Fin 1 → ℂ)}
    (h : IsHorizontal (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) i) G) :
    G 1 = Complex.exp (ħ / 2) • G 0 := by
  refine eq_of_forall_dual_apply_eq fun ξ => ?_
  have key := eq_exp_mul_of_hasDerivAt_three (fun u => ξ (G u)) ħ 2 1 1 fun u => ?_
  · rw [key, map_smul, smul_eq_mul]
    congr 2
    ring
  · refine (h ξ u).congr_deriv ?_
    rw [pathOperator_scalars_three]
    simp only [map_smul, smul_eq_mul, LinearMap.smul_apply, Module.End.one_apply]
    ring

/-- **Three points, the scalar case.** The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`, acting
on the line by multiplication, on three points: the monodromy representation exists for every
complex `ħ`, and it sends both generators to the exchange of the two factors times
`exp (ħ / 2)`, as on two points. All the operators `t_ab` are the identity here, and the terms
between the two moving points and the fixed point cancel only because both are present. -/
theorem isMonodromyRep_scalars_three (ħ : ℂ) :
    (∃ ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 1 → ℂ)))ˣ,
      IsMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ) ∧
    ∀ ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 1 → ℂ)))ˣ,
      IsMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ →
        ∀ i, (ρ (Braid.BraidGroup.σ i)).val = Complex.exp (ħ / 2) • swapLeg (Fin 1 → ℂ) i := by
  constructor
  · refine ⟨Braid.BraidGroup.lift
      (fun _ => Units.map (algebraMap ℂ (Module.End ℂ (⨂[ℂ]^3 (Fin 1 → ℂ)))).toMonoidHom
        (Units.mk0 (Complex.exp (ħ / 2)) (Complex.exp_ne_zero _)))
      (fun i j _ => rfl) (fun i j _ => rfl), isSymmInvariantTensor_one_tmul_one,
      fun i => ⟨fun v => ⟨_, isHorizontal_scalars_three ħ i v, ?_⟩, fun G hG => ?_⟩⟩
    · simp [phase_zero]
    · rw [Braid.BraidGroup.lift_σ, swapLeg_scalars, isHorizontal_scalars_three_end hG]
      simp [Algebra.algebraMap_eq_smul_one]
  · intro ρ h i
    refine LinearMap.ext fun v => ?_
    obtain ⟨G, hG, rfl⟩ := (h.2 i).1 v
    rw [(h.2 i).2 G hG, isHorizontal_scalars_three_end hG, map_smul, LinearMap.smul_apply]

end Scalars

section Charges

attribute [local instance] LieRing.ofAssociativeRing

/-- The charges `1` and `-1` of the two coordinates of `ℂ²`. -/
def charge : Fin 2 → ℂ := ![1, -1]

/-- The abelian Lie algebra `ℂ` acts on `ℂ²` with the charges `1` and `-1`: the element `x`
multiplies the first coordinate by `x` and the second by `-x`. -/
local instance chargeLieRingModule : LieRingModule ℂ (Fin 2 → ℂ) where
  bracket x v := fun k => x * (charge k * v k)
  add_lie x y v := by
    funext k
    exact add_mul x y _
  lie_add x v w := by
    funext k
    change x * (charge k * (v k + w k)) = x * (charge k * v k) + x * (charge k * w k)
    ring
  leibniz_lie x y v := by
    funext k
    change x * (charge k * (y * (charge k * v k))) =
      ⁅x, y⁆ * (charge k * v k) + y * (charge k * (x * (charge k * v k)))
    rw [Ring.lie_def]
    ring

/-- The action with the charges `1` and `-1` is linear over `ℂ`. -/
local instance chargeLieModule : LieModule ℂ ℂ (Fin 2 → ℂ) where
  smul_lie t x v := by
    funext k
    change (t • x) * (charge k * v k) = t • (x * (charge k * v k))
    rw [smul_eq_mul, smul_eq_mul, mul_assoc]
  lie_smul t x v := by
    funext k
    change x * (charge k * (t • v k)) = t • (x * (charge k * v k))
    rw [smul_eq_mul, smul_eq_mul]
    ring

theorem charge_lie_apply (x : ℂ) (v : Fin 2 → ℂ) (k : Fin 2) :
    ⁅x, v⁆ k = x * (charge k * v k) := rfl

/-- The element `1` multiplies the basis vector `e_q` by its charge. -/
theorem toEnd_charge_single (q : Fin 2) :
    LieModule.toEnd ℂ ℂ (Fin 2 → ℂ) 1 (Pi.single q 1) =
      charge q • (Pi.single q 1 : Fin 2 → ℂ) := by
  funext k
  rw [LieModule.toEnd_apply_apply, charge_lie_apply, one_mul, Pi.smul_apply, smul_eq_mul]
  by_cases h : k = q
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The basis of `(ℂ²)^{⊗n}` of the tensors `e_p = e_{p 0} ⊗ ⋯ ⊗ e_{p (n - 1)}`. -/
noncomputable def tensorBasis (n : ℕ) : Module.Basis (Fin n → Fin 2) ℂ (⨂[ℂ]^n (Fin 2 → ℂ)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin 2)

theorem tensorBasis_apply (n : ℕ) (p : Fin n → Fin 2) :
    tensorBasis n p = tprod ℂ fun i => (Pi.single (p i) 1 : Fin 2 → ℂ) := by
  simp [tensorBasis]

/-- For the action of `ℂ` on `ℂ²` with the charges `1` and `-1` and the tensor `1 ⊗ 1`: the operator
`t_ab` multiplies the tensor `e_p` by the product of the charges of its factors `a` and `b`. -/
theorem leg_charge_tensorBasis {n : ℕ} (a b : Fin n) (p : Fin n → Fin 2) :
    leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) a b (tensorBasis n p) =
      (charge (p a) * charge (p b)) • tensorBasis n p := by
  rw [tensorBasis_apply, leg_tmul, Module.End.mul_apply, legOne_tprod,
    toEnd_charge_single, MultilinearMap.map_update_smul, Function.update_eq_self, map_smul,
    legOne_tprod, toEnd_charge_single, MultilinearMap.map_update_smul, Function.update_eq_self,
    smul_smul, mul_comm]

/-- The exponent, without the factor `ħ`, of the monodromy on the tensor `e_p` along the
half-turn of two factors with the third factor `fixed`: `χ_near χ_far / 2` from the two moving
points, whose charges are `χ_near` for the one that starts nearer to the fixed point and `χ_far`
for the other, plus `κ (χ_near - χ_far) χ_fixed` from the fixed point, with
`κ = log 2 / (2πi)`. -/
noncomputable def chargeExponent (near far fixed : Fin 3) (p : Fin 3 → Fin 2) : ℂ :=
  charge (p near) * charge (p far) / 2 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) *
    ((charge (p near) - charge (p far)) * charge (p fixed))

/-- A linear form of a basis composed with an operator that is diagonal in the basis. -/
private theorem coord_comp_of_apply_eq_smul {J M : Type*} [AddCommGroup M] [Module ℂ M]
    (𝔟 : Module.Basis J ℂ M) (T : Module.End ℂ M) (τ : J → ℂ) (hT : ∀ q, T (𝔟 q) = τ q • 𝔟 q)
    (p : J) : 𝔟.coord p ∘ₗ T = τ p • 𝔟.coord p := by
  classical
  refine 𝔟.ext fun q => ?_
  rw [LinearMap.comp_apply, hT q, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

/-- A sum of exponentials on the vectors of a basis on which the operator of the equations is
diagonal, with the primitives of its eigenvalues in the exponents, is a horizontal section. -/
private theorem isHorizontal_sum_exp {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
    {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ} {J : Type*} [Fintype J]
    (𝔟 : Module.Basis J ℂ (⨂[ℂ]^n V)) (ħ : ℂ) (Φ Φ' : J → ℝ → ℂ)
    (hΦ : ∀ q u, HasDerivAt (Φ q) (Φ' q u) u)
    (hP : ∀ q u, pathOperator V t γ u (𝔟 q) = Φ' q u • 𝔟 q) (v : ⨂[ℂ]^n V) :
    IsHorizontal V ħ t γ fun u => ∑ q, (Complex.exp (ħ * Φ q u) * 𝔟.coord q v) • 𝔟 q := by
  intro ξ u
  simp only [map_sum, map_smul, smul_eq_mul, hP, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun q _ => ?_
  have h1 := ((((hΦ q u).const_mul ħ).cexp).mul_const (𝔟.coord q v)).mul_const (ξ (𝔟 q))
  refine h1.congr_deriv ?_
  ring

/-- The operator of the equations along the half-turn of the points `0` and `1` is diagonal on
the tensors `e_q`. -/
theorem pathOperator_charges_zero (q : Fin 3 → Fin 2) (u : ℝ) :
    pathOperator (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 0) u (tensorBasis 3 q) =
      (2 * (charge (q 0) * charge (q 1)) / 4 +
        charge (q 0) * charge (q 2) * (Complex.exp (Real.pi * Complex.I * u) /
          (2 * (Complex.exp (Real.pi * Complex.I * u) + 3))) +
        charge (q 1) * charge (q 2) * (Complex.exp (Real.pi * Complex.I * u) /
          (2 * (Complex.exp (Real.pi * Complex.I * u) - 3)))) • tensorBasis 3 q := by
  rw [pathOperator_halfTurn_three]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, leg_charge_tensorBasis, smul_smul,
    ← add_smul]
  congr 1
  ring

/-- The operator of the equations along the half-turn of the points `1` and `2` is diagonal on
the tensors `e_q`. -/
theorem pathOperator_charges_one (q : Fin 3 → Fin 2) (u : ℝ) :
    pathOperator (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 1) u (tensorBasis 3 q) =
      (2 * (charge (q 1) * charge (q 2)) / 4 +
        charge (q 2) * charge (q 0) * (Complex.exp (Real.pi * Complex.I * u) /
          (2 * (Complex.exp (Real.pi * Complex.I * u) + 3))) +
        charge (q 1) * charge (q 0) * (Complex.exp (Real.pi * Complex.I * u) /
          (2 * (Complex.exp (Real.pi * Complex.I * u) - 3)))) • tensorBasis 3 q := by
  rw [pathOperator_halfTurn_three_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, leg_charge_tensorBasis, smul_smul,
    ← add_smul]
  congr 1
  ring

/-- Along the half-turn of the points `0` and `1`, the coordinate of the end value of a
horizontal section on `e_q` is `exp (ħ (χ_0 χ_1 / 2 + κ (χ_1 - χ_0) χ_2))` times that of the
initial value, where `χ_a` is the charge of the factor `a` of `e_q` and `κ = log 2 / (2πi)`: the
exponent of `e_q` for this half-turn. -/
theorem isHorizontal_charges_zero {ħ : ℂ} {G : ℝ → ⨂[ℂ]^3 (Fin 2 → ℂ)}
    (h : IsHorizontal (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 0) G)
    (q : Fin 3 → Fin 2) :
    (tensorBasis 3).coord q (G 1) =
      Complex.exp (ħ * chargeExponent 1 0 2 q) * (tensorBasis 3).coord q (G 0) := by
  have ha := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 0 1 +
      leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 0)
    (fun q => 2 * (charge (q 0) * charge (q 1))) (fun q => by
      rw [LinearMap.add_apply, leg_charge_tensorBasis, leg_charge_tensorBasis, ← add_smul]
      congr 1
      ring) q
  have hb := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 0 2)
    (fun q => charge (q 0) * charge (q 2)) (fun q => leg_charge_tensorBasis 0 2 q) q
  have hc := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 2)
    (fun q => charge (q 1) * charge (q 2)) (fun q => leg_charge_tensorBasis 1 2 q) q
  rw [isHorizontal_three_eigen h _ _ _ _ ha hb hc]
  congr 2
  unfold chargeExponent
  ring

/-- Along the half-turn of the points `1` and `2`, the coordinate of the end value of a
horizontal section on `e_q` is `exp (ħ (χ_1 χ_2 / 2 + κ (χ_1 - χ_2) χ_0))` times that of the
initial value. -/
theorem isHorizontal_charges_one {ħ : ℂ} {G : ℝ → ⨂[ℂ]^3 (Fin 2 → ℂ)}
    (h : IsHorizontal (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 1) G)
    (q : Fin 3 → Fin 2) :
    (tensorBasis 3).coord q (G 1) =
      Complex.exp (ħ * chargeExponent 1 2 0 q) * (tensorBasis 3).coord q (G 0) := by
  have ha := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 2 +
      leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 1)
    (fun q => 2 * (charge (q 1) * charge (q 2))) (fun q => by
      rw [LinearMap.add_apply, leg_charge_tensorBasis, leg_charge_tensorBasis, ← add_smul]
      congr 1
      ring) q
  have hb := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 0)
    (fun q => charge (q 2) * charge (q 0)) (fun q => leg_charge_tensorBasis 2 0 q) q
  have hc := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 0)
    (fun q => charge (q 1) * charge (q 0)) (fun q => leg_charge_tensorBasis 1 0 q) q
  rw [isHorizontal_three_eigen_one h _ _ _ _ ha hb hc]
  congr 2
  unfold chargeExponent
  ring

/-- Through every vector there is a horizontal section along the half-turn of the points `0` and
`1`. -/
theorem exists_isHorizontal_charges_zero (ħ : ℂ) (v : ⨂[ℂ]^3 (Fin 2 → ℂ)) :
    ∃ G, IsHorizontal (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 0) G ∧ G 0 = v := by
  refine ⟨_, isHorizontal_sum_exp (tensorBasis 3) ħ
    (fun q => phase (2 * (charge (q 0) * charge (q 1))) (charge (q 0) * charge (q 2))
      (charge (q 1) * charge (q 2))) _ (fun q u => hasDerivAt_phase _ _ _ u)
    (fun q u => pathOperator_charges_zero q u) v, ?_⟩
  simp only [phase_zero, mul_zero, Complex.exp_zero, one_mul]
  exact (tensorBasis 3).sum_repr v

/-- Through every vector there is a horizontal section along the half-turn of the points `1` and
`2`. -/
theorem exists_isHorizontal_charges_one (ħ : ℂ) (v : ⨂[ℂ]^3 (Fin 2 → ℂ)) :
    ∃ G, IsHorizontal (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 1) G ∧ G 0 = v := by
  refine ⟨_, isHorizontal_sum_exp (tensorBasis 3) ħ
    (fun q => phase (2 * (charge (q 1) * charge (q 2))) (charge (q 2) * charge (q 0))
      (charge (q 1) * charge (q 0))) _ (fun q u => hasDerivAt_phase _ _ _ u)
    (fun q u => pathOperator_charges_one q u) v, ?_⟩
  simp only [phase_zero, mul_zero, Complex.exp_zero, one_mul]
  exact (tensorBasis 3).sum_repr v

theorem swapLeg_tensorBasis_zero (p : Fin 3 → Fin 2) :
    swapLeg (n := 3) (Fin 2 → ℂ) 0 (tensorBasis 3 p) = tensorBasis 3 (p ∘ Equiv.swap 0 1) := by
  rw [tensorBasis_apply, tensorBasis_apply, swapLeg_tprod (n := 3) 0 0 1 rfl rfl]
  rfl

theorem swapLeg_tensorBasis_one (p : Fin 3 → Fin 2) :
    swapLeg (n := 3) (Fin 2 → ℂ) 1 (tensorBasis 3 p) = tensorBasis 3 (p ∘ Equiv.swap 1 2) := by
  rw [tensorBasis_apply, tensorBasis_apply, swapLeg_tprod (n := 3) 1 1 2 rfl rfl]
  rfl

/-- **Three points, two charges.** The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`, acting on
`ℂ²` with the charges `1` and `-1`, on three points: a representation of the braid group is the
monodromy representation exactly when its generators act on the tensors
`e_p = e_{p 0} ⊗ e_{p 1} ⊗ e_{p 2}`, with the charges `χ_a` of their factors, by
`σ 0 e_p = exp (ħ (χ_0 χ_1 / 2 + κ (χ_1 - χ_0) χ_2))` times `e_p` with the factors `0` and `1`
exchanged, and `σ 1 e_p = exp (ħ (χ_1 χ_2 / 2 + κ (χ_1 - χ_2) χ_0))` times `e_p` with the factors
`1` and `2` exchanged, where `κ = log 2 / (2πi)`. The terms with `κ` come from the operators
between a moving point and the fixed point. -/
theorem isMonodromyRep_charges_iff (ħ : ℂ)
    (ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))ˣ) :
    IsMonodromyRep (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ ↔
      ∀ p : Fin 3 → Fin 2,
        (ρ (Braid.BraidGroup.σ 0)).val (tensorBasis 3 p) =
            Complex.exp (ħ * chargeExponent 1 0 2 p) • tensorBasis 3 (p ∘ Equiv.swap 0 1) ∧
          (ρ (Braid.BraidGroup.σ 1)).val (tensorBasis 3 p) =
            Complex.exp (ħ * chargeExponent 1 2 0 p) • tensorBasis 3 (p ∘ Equiv.swap 1 2) := by
  classical
  constructor
  · intro h p
    constructor
    · obtain ⟨G, hG, hG0⟩ := (h.2 0).1 (tensorBasis 3 p)
      have h1 := (h.2 0).2 G hG
      rw [hG0] at h1
      have h2 : G 1 = Complex.exp (ħ * chargeExponent 1 0 2 p) • tensorBasis 3 p := by
        refine (tensorBasis 3).ext_elem fun q => ?_
        have h3 := isHorizontal_charges_zero hG q
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply, hG0,
          Module.Basis.repr_self] at h3
        rw [h3, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul]
        split_ifs with hpq
        · subst hpq
          rfl
        · simp
      rw [h1, h2, map_smul, swapLeg_tensorBasis_zero]
    · obtain ⟨G, hG, hG0⟩ := (h.2 1).1 (tensorBasis 3 p)
      have h1 := (h.2 1).2 G hG
      rw [hG0] at h1
      have h2 : G 1 = Complex.exp (ħ * chargeExponent 1 2 0 p) • tensorBasis 3 p := by
        refine (tensorBasis 3).ext_elem fun q => ?_
        have h3 := isHorizontal_charges_one hG q
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply, hG0,
          Module.Basis.repr_self] at h3
        rw [h3, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul]
        split_ifs with hpq
        · subst hpq
          rfl
        · simp
      rw [h1, h2, map_smul, swapLeg_tensorBasis_one]
  · intro hval
    refine ⟨isSymmInvariantTensor_one_tmul_one, fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by
      have := i.isLt
      rcases i with ⟨_ | _ | i, hi⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi with rfl | rfl
    · refine ⟨fun v => exists_isHorizontal_charges_zero ħ v, fun G hG => ?_⟩
      have e0 := ((tensorBasis 3).sum_repr (G 0)).symm
      have e1 := ((tensorBasis 3).sum_repr (G 1)).symm
      conv_lhs => rw [e0]
      conv_rhs => rw [e1]
      simp only [map_sum, map_smul, (hval _).1, swapLeg_tensorBasis_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h3 := isHorizontal_charges_zero hG q
      simp only [Module.Basis.coord_apply] at h3
      rw [h3, smul_smul, mul_comm]
    · refine ⟨fun v => exists_isHorizontal_charges_one ħ v, fun G hG => ?_⟩
      have e0 := ((tensorBasis 3).sum_repr (G 0)).symm
      have e1 := ((tensorBasis 3).sum_repr (G 1)).symm
      conv_lhs => rw [e0]
      conv_rhs => rw [e1]
      simp only [map_sum, map_smul, (hval _).2, swapLeg_tensorBasis_one]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h3 := isHorizontal_charges_one hG q
      simp only [Module.Basis.coord_apply] at h3
      rw [h3, smul_smul, mul_comm]

/-- The operator on `(ℂ²)^{⊗3}` that sends the tensor `e_p` to `exp (w p)` times the tensor
`e_{p ∘ π}`, for a permutation `π` of the three factors. -/
private noncomputable def weightedPerm (w : (Fin 3 → Fin 2) → ℂ) (π : Equiv.Perm (Fin 3)) :
    Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)) :=
  (tensorBasis 3).constr ℂ fun p => Complex.exp (w p) • tensorBasis 3 (p ∘ π)

private theorem weightedPerm_apply (w : (Fin 3 → Fin 2) → ℂ) (π : Equiv.Perm (Fin 3))
    (p : Fin 3 → Fin 2) :
    weightedPerm w π (tensorBasis 3 p) = Complex.exp (w p) • tensorBasis 3 (p ∘ π) :=
  Module.Basis.constr_basis _ _ _ _

private theorem weightedPerm_mul (w w' : (Fin 3 → Fin 2) → ℂ) (π π' : Equiv.Perm (Fin 3)) :
    weightedPerm w π * weightedPerm w' π' =
      weightedPerm (fun p => w' p + w (p ∘ π')) (π' * π) := by
  refine (tensorBasis 3).ext fun p => ?_
  rw [Module.End.mul_apply, weightedPerm_apply, map_smul, weightedPerm_apply, weightedPerm_apply,
    smul_smul, ← Complex.exp_add]
  rfl

private theorem weightedPerm_zero_one : weightedPerm 0 1 = 1 := by
  refine (tensorBasis 3).ext fun p => ?_
  rw [weightedPerm_apply]
  simp

/-- For an involution `π` the operator `e_p ↦ exp (w p) e_{p ∘ π}` is invertible. -/
private noncomputable def weightedPermUnit (w : (Fin 3 → Fin 2) → ℂ) (π : Equiv.Perm (Fin 3))
    (hπ : π * π = 1) : (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))ˣ where
  val := weightedPerm w π
  inv := weightedPerm (fun p => -w (p ∘ π)) π
  val_inv := by
    rw [weightedPerm_mul, hπ, ← weightedPerm_zero_one]
    congr 1
    funext p
    simp
  inv_val := by
    have h : ∀ x, π (π x) = x := fun x => by
      have h1 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ x) hπ
      simpa using h1
    rw [weightedPerm_mul, hπ, ← weightedPerm_zero_one]
    congr 1
    funext p
    have h2 : (p ∘ π) ∘ π = p := by
      funext x
      simp [h]
    simp [h2]

/-- In this case the monodromy representation on three points exists, for every complex `ħ`. -/
theorem exists_isMonodromyRep_charges (ħ : ℂ) :
    ∃ ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))ˣ,
      IsMonodromyRep (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ := by
  set w₀ : (Fin 3 → Fin 2) → ℂ := fun p => ħ * chargeExponent 1 0 2 p with hw₀
  set w₁ : (Fin 3 → Fin 2) → ℂ := fun p => ħ * chargeExponent 1 2 0 p with hw₁
  have hs₀ : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
  have hs₁ : (Equiv.swap (1 : Fin 3) 2) * Equiv.swap 1 2 = 1 := Equiv.swap_mul_self 1 2
  refine ⟨Braid.BraidGroup.lift (fun i : Fin (3 - 1) => if i.val = 0 then
    weightedPermUnit w₀ (Equiv.swap 0 1) hs₀ else weightedPermUnit w₁ (Equiv.swap 1 2) hs₁)
    (fun i j h => ?_) (fun i j h => ?_), ?_⟩
  · have := j.isLt
    omega
  · have hi : i.val = 0 := by
      have := j.isLt
      omega
    have hj : j.val ≠ 0 := by omega
    rw [if_pos hi, if_neg hj]
    refine Units.ext ?_
    change weightedPerm w₀ (Equiv.swap 0 1) * weightedPerm w₁ (Equiv.swap 1 2) *
        weightedPerm w₀ (Equiv.swap 0 1) =
      weightedPerm w₁ (Equiv.swap 1 2) * weightedPerm w₀ (Equiv.swap 0 1) *
        weightedPerm w₁ (Equiv.swap 1 2)
    rw [weightedPerm_mul, weightedPerm_mul, weightedPerm_mul, weightedPerm_mul]
    have hperm : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) =
        Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) := by decide
    rw [hperm]
    congr 1
    funext p
    have e01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
    have e01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
    have e01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
    have e12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
    have e12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
    have e12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl
    simp only [hw₀, hw₁, chargeExponent, Function.comp_apply, e01_0, e01_1, e01_2, e12_0, e12_1,
      e12_2]
    ring
  · rw [isMonodromyRep_charges_iff]
    intro p
    rw [Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ]
    exact ⟨weightedPerm_apply w₀ _ p, weightedPerm_apply w₁ _ p⟩

/-- In this case, for `ħ = πi`, the monodromy of the generator `σ 0` sends `e₀ ⊗ e₁ ⊗ e₀` to
`-(i / 2) e₁ ⊗ e₀ ⊗ e₀`. On two points the factor is `exp (-πi / 2) = -i`; the factor `1 / 2`
comes from the operators between the moving points and the fixed third point, whose distance to
the first point is halved and to the second point is doubled. -/
theorem isMonodromyRep_charges_apply
    (ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))ˣ)
    (h : IsMonodromyRep (Fin 2 → ℂ) (Real.pi * Complex.I) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ) :
    (ρ (Braid.BraidGroup.σ 0)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1]) =
      (-(Complex.I / 2)) •
        tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1] := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have key := ((isMonodromyRep_charges_iff _ ρ).1 h ![0, 1, 0]).1
  have e1 : tensorBasis 3 ![0, 1, 0] =
      tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1] := by
    rw [tensorBasis_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have e2 : tensorBasis 3 (![0, 1, 0] ∘ Equiv.swap (0 : Fin 3) 1) =
      tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1] := by
    rw [tensorBasis_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : (Real.pi : ℂ) * Complex.I * chargeExponent 1 0 2 ![0, 1, 0] =
      -((Real.pi / 2 : ℝ) * Complex.I) + -((Real.log 2 : ℝ) : ℂ) := by
    simp only [chargeExponent, charge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    push_cast
    field_simp
    ring
  have e4 : Complex.exp (-((Real.pi / 2 : ℝ) * Complex.I) + -((Real.log 2 : ℝ) : ℂ)) =
      -(Complex.I / 2) := by
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_neg, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    rw [zero_add, one_mul, Complex.inv_I]
    ring
  rw [e1, e2, e3, e4] at key
  exact key

/-- In this case, for `ħ = πi`, a representation whose generator `σ 0` acts on `e₀ ⊗ e₁ ⊗ e₀` as
on two points, by the exchange of the two factors times `exp (-πi / 2) = -i`, is not the
monodromy representation on three points. -/
theorem not_isMonodromyRep_charges_of_apply
    (ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))ˣ)
    (hρ : (ρ (Braid.BraidGroup.σ 0)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1]) =
      (-Complex.I) • tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1]) :
    ¬ IsMonodromyRep (Fin 2 → ℂ) (Real.pi * Complex.I) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ := by
  intro h
  have h1 := isMonodromyRep_charges_apply ρ h
  rw [hρ] at h1
  have h2 := congrArg (coordProd 3 ![1, 0, 0]) h1
  rw [map_smul, map_smul, coordProd_tprod] at h2
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.single_eq_same, mul_one, smul_eq_mul, neg_inj] at h2
  exact Complex.I_ne_zero (by linear_combination 2 * h2)

/-- A sum over the vectors of a basis on which the operator of the equations is diagonal, with
the powers of the primitives of its eigenvalues over factorials as coefficients, is a formal
horizontal section. -/
private theorem isFormalHorizontal_sum_pow {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
    {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ} {J : Type*} [Fintype J]
    (𝔟 : Module.Basis J ℂ (⨂[ℂ]^n V)) (Φ Φ' : J → ℝ → ℂ)
    (hΦ : ∀ q u, HasDerivAt (Φ q) (Φ' q u) u)
    (hP : ∀ q u, pathOperator V t γ u (𝔟 q) = Φ' q u • 𝔟 q) (v : ⨂[ℂ]^n V) :
    IsFormalHorizontal V t γ fun m u =>
      ∑ q, (Φ q u ^ m / (m ! : ℂ) * 𝔟.coord q v) • 𝔟 q := by
  intro ξ u
  refine ⟨?_, fun m => ?_⟩
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact hasDerivAt_const u _
  · simp only [map_sum, map_smul, smul_eq_mul, hP]
    refine HasDerivAt.fun_sum fun q _ => ?_
    have h1 := ((hasDerivAt_pow_succ_div_factorial (hΦ q u) m).mul_const
      (𝔟.coord q v)).mul_const (ξ (𝔟 q))
    refine h1.congr_deriv ?_
    ring

/-- Along the half-turn of the points `0` and `1`, the coordinate on `e_q` of the end value of
the coefficient of `ℏ ^ m` of a formal horizontal section is
`θ ^ m / m!` times that of the initial value, with the exponent `θ` of `e_q` for this
half-turn. -/
theorem isFormalHorizontal_charges_zero {G : ℕ → ℝ → ⨂[ℂ]^3 (Fin 2 → ℂ)}
    (h : IsFormalHorizontal (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 0) G)
    (h0 : ∀ m, G (m + 1) 0 = 0) (q : Fin 3 → Fin 2) (m : ℕ) :
    (tensorBasis 3).coord q (G m 1) =
      chargeExponent 1 0 2 q ^ m / (m ! : ℂ) * (tensorBasis 3).coord q (G 0 0) := by
  have ha := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 0 1 +
      leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 0)
    (fun q => 2 * (charge (q 0) * charge (q 1))) (fun q => by
      rw [LinearMap.add_apply, leg_charge_tensorBasis, leg_charge_tensorBasis, ← add_smul]
      congr 1
      ring) q
  have hb := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 0 2)
    (fun q => charge (q 0) * charge (q 2)) (fun q => leg_charge_tensorBasis 0 2 q) q
  have hc := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 2)
    (fun q => charge (q 1) * charge (q 2)) (fun q => leg_charge_tensorBasis 1 2 q) q
  rw [isFormalHorizontal_three_eigen h h0 _ _ _ _ ha hb hc m]
  congr 3
  unfold chargeExponent
  ring

/-- Along the half-turn of the points `1` and `2`, the coordinate on `e_q` of the end value of
the coefficient of `ℏ ^ m` of a formal horizontal section is
`θ ^ m / m!` times that of the initial value, with the exponent `θ` of `e_q` for this
half-turn. -/
theorem isFormalHorizontal_charges_one {G : ℕ → ℝ → ⨂[ℂ]^3 (Fin 2 → ℂ)}
    (h : IsFormalHorizontal (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 1) G)
    (h0 : ∀ m, G (m + 1) 0 = 0) (q : Fin 3 → Fin 2) (m : ℕ) :
    (tensorBasis 3).coord q (G m 1) =
      chargeExponent 1 2 0 q ^ m / (m ! : ℂ) * (tensorBasis 3).coord q (G 0 0) := by
  have ha := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 2 +
      leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 1)
    (fun q => 2 * (charge (q 1) * charge (q 2))) (fun q => by
      rw [LinearMap.add_apply, leg_charge_tensorBasis, leg_charge_tensorBasis, ← add_smul]
      congr 1
      ring) q
  have hb := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 0)
    (fun q => charge (q 2) * charge (q 0)) (fun q => leg_charge_tensorBasis 2 0 q) q
  have hc := coord_comp_of_apply_eq_smul (tensorBasis 3)
    (leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 1 0)
    (fun q => charge (q 1) * charge (q 0)) (fun q => leg_charge_tensorBasis 1 0 q) q
  rw [isFormalHorizontal_three_eigen_one h h0 _ _ _ _ ha hb hc m]
  congr 3
  unfold chargeExponent
  ring

/-- Through every vector there is a formal horizontal section along the half-turn of the points
`0` and `1` whose initial value has no higher terms. -/
theorem exists_isFormalHorizontal_charges_zero (v : ⨂[ℂ]^3 (Fin 2 → ℂ)) :
    ∃ G, IsFormalHorizontal (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 0) G ∧
      G 0 0 = v ∧ ∀ m, G (m + 1) 0 = 0 := by
  refine ⟨_, isFormalHorizontal_sum_pow (tensorBasis 3)
    (fun q => phase (2 * (charge (q 0) * charge (q 1))) (charge (q 0) * charge (q 2))
      (charge (q 1) * charge (q 2))) _ (fun q u => hasDerivAt_phase _ _ _ u)
    (fun q u => pathOperator_charges_zero q u) v, ?_, fun m => ?_⟩
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact (tensorBasis 3).sum_repr v
  · simp [phase_zero]

/-- Through every vector there is a formal horizontal section along the half-turn of the points
`1` and `2` whose initial value has no higher terms. -/
theorem exists_isFormalHorizontal_charges_one (v : ⨂[ℂ]^3 (Fin 2 → ℂ)) :
    ∃ G, IsFormalHorizontal (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (halfTurn (n := 3) 1) G ∧
      G 0 0 = v ∧ ∀ m, G (m + 1) 0 = 0 := by
  refine ⟨_, isFormalHorizontal_sum_pow (tensorBasis 3)
    (fun q => phase (2 * (charge (q 1) * charge (q 2))) (charge (q 2) * charge (q 0))
      (charge (q 1) * charge (q 0))) _ (fun q u => hasDerivAt_phase _ _ _ u)
    (fun q u => pathOperator_charges_one q u) v, ?_, fun m => ?_⟩
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact (tensorBasis 3).sum_repr v
  · simp [phase_zero]

/-- **Three points, two charges, formal.** The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`,
acting on `ℂ²` with the charges `1` and `-1`, on three points: a representation of the braid
group is the formal monodromy representation exactly when the coefficients of `ℏ ^ m` of its
generators act on the tensors `e_p` by `θ ^ m / m!` times `e_p` with two factors exchanged, where
`θ` is the exponent of the tensor for the half-turn: the generators are the exchanges times the
series `exp (ℏ θ)`. -/
theorem isFormalMonodromyRep_charges_iff
    (ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))))ˣ) :
    IsFormalMonodromyRep (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ ↔
      ∀ (m : ℕ) (p : Fin 3 → Fin 2),
        PowerSeries.coeff m (ρ (Braid.BraidGroup.σ 0)).val (tensorBasis 3 p) =
            (chargeExponent 1 0 2 p ^ m / (m ! : ℂ)) • tensorBasis 3 (p ∘ Equiv.swap 0 1) ∧
          PowerSeries.coeff m (ρ (Braid.BraidGroup.σ 1)).val (tensorBasis 3 p) =
            (chargeExponent 1 2 0 p ^ m / (m ! : ℂ)) • tensorBasis 3 (p ∘ Equiv.swap 1 2) := by
  classical
  constructor
  · intro h m p
    constructor
    · obtain ⟨G, hG, hGv, hG0⟩ := (h.2 0).1 (tensorBasis 3 p)
      have h1 := (h.2 0).2 G hG hG0 m
      rw [hGv] at h1
      have h2 : G m 1 = (chargeExponent 1 0 2 p ^ m / (m ! : ℂ)) • tensorBasis 3 p := by
        refine (tensorBasis 3).ext_elem fun q => ?_
        have h3 := isFormalHorizontal_charges_zero hG hG0 q m
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply, hGv,
          Module.Basis.repr_self] at h3
        rw [h3, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul]
        split_ifs with hpq
        · subst hpq
          rfl
        · simp
      rw [h1, h2, map_smul, swapLeg_tensorBasis_zero]
    · obtain ⟨G, hG, hGv, hG0⟩ := (h.2 1).1 (tensorBasis 3 p)
      have h1 := (h.2 1).2 G hG hG0 m
      rw [hGv] at h1
      have h2 : G m 1 = (chargeExponent 1 2 0 p ^ m / (m ! : ℂ)) • tensorBasis 3 p := by
        refine (tensorBasis 3).ext_elem fun q => ?_
        have h3 := isFormalHorizontal_charges_one hG hG0 q m
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply, hGv,
          Module.Basis.repr_self] at h3
        rw [h3, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul]
        split_ifs with hpq
        · subst hpq
          rfl
        · simp
      rw [h1, h2, map_smul, swapLeg_tensorBasis_one]
  · intro hval
    refine ⟨isSymmInvariantTensor_one_tmul_one, fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by
      have := i.isLt
      rcases i with ⟨_ | _ | i, hi⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi with rfl | rfl
    · refine ⟨fun v => exists_isFormalHorizontal_charges_zero v, fun G hG hG0 m => ?_⟩
      have e0 := ((tensorBasis 3).sum_repr (G 0 0)).symm
      have e1 := ((tensorBasis 3).sum_repr (G m 1)).symm
      conv_lhs => rw [e0]
      conv_rhs => rw [e1]
      simp only [map_sum, map_smul, (hval _ _).1, swapLeg_tensorBasis_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h3 := isFormalHorizontal_charges_zero hG hG0 q m
      simp only [Module.Basis.coord_apply] at h3
      rw [h3, smul_smul, mul_comm]
    · refine ⟨fun v => exists_isFormalHorizontal_charges_one v, fun G hG hG0 m => ?_⟩
      have e0 := ((tensorBasis 3).sum_repr (G 0 0)).symm
      have e1 := ((tensorBasis 3).sum_repr (G m 1)).symm
      conv_lhs => rw [e0]
      conv_rhs => rw [e1]
      simp only [map_sum, map_smul, (hval _ _).2, swapLeg_tensorBasis_one]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h3 := isFormalHorizontal_charges_one hG hG0 q m
      simp only [Module.Basis.coord_apply] at h3
      rw [h3, smul_smul, mul_comm]

/-- The binomial formula with factorials: the coefficients of `exp (x ℏ) exp (y ℏ)`. -/
private theorem sum_antidiagonal_pow_div_factorial (x y : ℂ) (m : ℕ) :
    ∑ ij ∈ Finset.antidiagonal m, x ^ ij.1 / (ij.1 ! : ℂ) * (y ^ ij.2 / (ij.2 ! : ℂ)) =
      (x + y) ^ m / (m ! : ℂ) := by
  have h := congrArg (PowerSeries.coeff m) (PowerSeries.exp_mul_exp_eq_exp_add (A := ℂ) x y)
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀,
    map_one, map_natCast] at h
  rw [div_eq_mul_one_div ((x + y) ^ m), ← h]
  refine Finset.sum_congr rfl fun ij _ => ?_
  ring

/-- The power series whose coefficient of `ℏ ^ m` sends the tensor `e_p` to `w p ^ m / m!` times
the tensor `e_{p ∘ π}`: the operator `e_p ↦ exp (ℏ w p) e_{p ∘ π}`. -/
private noncomputable def formalWeightedPerm (w : (Fin 3 → Fin 2) → ℂ)
    (π : Equiv.Perm (Fin 3)) : PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))) :=
  PowerSeries.mk fun m =>
    (tensorBasis 3).constr ℂ fun p => (w p ^ m / (m ! : ℂ)) • tensorBasis 3 (p ∘ π)

private theorem coeff_formalWeightedPerm_apply (w : (Fin 3 → Fin 2) → ℂ)
    (π : Equiv.Perm (Fin 3)) (m : ℕ) (p : Fin 3 → Fin 2) :
    PowerSeries.coeff m (formalWeightedPerm w π) (tensorBasis 3 p) =
      (w p ^ m / (m ! : ℂ)) • tensorBasis 3 (p ∘ π) := by
  rw [formalWeightedPerm, PowerSeries.coeff_mk, Module.Basis.constr_basis]

private theorem formalWeightedPerm_mul (w w' : (Fin 3 → Fin 2) → ℂ)
    (π π' : Equiv.Perm (Fin 3)) :
    formalWeightedPerm w π * formalWeightedPerm w' π' =
      formalWeightedPerm (fun p => w' p + w (p ∘ π')) (π' * π) := by
  refine PowerSeries.ext fun m => (tensorBasis 3).ext fun p => ?_
  rw [PowerSeries.coeff_mul, LinearMap.sum_apply, coeff_formalWeightedPerm_apply,
    add_comm (w' p), ← sum_antidiagonal_pow_div_factorial, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Module.End.mul_apply, coeff_formalWeightedPerm_apply, map_smul,
    coeff_formalWeightedPerm_apply, smul_smul, mul_comm]
  rfl

private theorem formalWeightedPerm_zero_one : formalWeightedPerm 0 1 = 1 := by
  refine PowerSeries.ext fun m => (tensorBasis 3).ext fun p => ?_
  rw [coeff_formalWeightedPerm_apply, PowerSeries.coeff_one]
  rcases m with _ | m
  · simp
  · simp

/-- For an involution `π` the series `e_p ↦ exp (ℏ w p) e_{p ∘ π}` is invertible. -/
private noncomputable def formalWeightedPermUnit (w : (Fin 3 → Fin 2) → ℂ)
    (π : Equiv.Perm (Fin 3)) (hπ : π * π = 1) :
    (PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))))ˣ where
  val := formalWeightedPerm w π
  inv := formalWeightedPerm (fun p => -w (p ∘ π)) π
  val_inv := by
    rw [formalWeightedPerm_mul, hπ, ← formalWeightedPerm_zero_one]
    congr 1
    funext p
    simp
  inv_val := by
    have h : ∀ x, π (π x) = x := fun x => by
      have h1 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ x) hπ
      simpa using h1
    rw [formalWeightedPerm_mul, hπ, ← formalWeightedPerm_zero_one]
    congr 1
    funext p
    have h2 : (p ∘ π) ∘ π = p := by
      funext x
      simp [h]
    simp [h2]

/-- In this case the formal monodromy representation on three points exists. -/
theorem exists_isFormalMonodromyRep_charges :
    ∃ ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))))ˣ,
      IsFormalMonodromyRep (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ := by
  have hs₀ : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
  have hs₁ : (Equiv.swap (1 : Fin 3) 2) * Equiv.swap 1 2 = 1 := Equiv.swap_mul_self 1 2
  refine ⟨Braid.BraidGroup.lift (fun i : Fin (3 - 1) => if i.val = 0 then
    formalWeightedPermUnit (chargeExponent 1 0 2) (Equiv.swap 0 1) hs₀ else
      formalWeightedPermUnit (chargeExponent 1 2 0) (Equiv.swap 1 2) hs₁)
    (fun i j h => ?_) (fun i j h => ?_), ?_⟩
  · have := j.isLt
    omega
  · have hi : i.val = 0 := by
      have := j.isLt
      omega
    have hj : j.val ≠ 0 := by omega
    rw [if_pos hi, if_neg hj]
    refine Units.ext ?_
    change formalWeightedPerm (chargeExponent 1 0 2) (Equiv.swap 0 1) *
        formalWeightedPerm (chargeExponent 1 2 0) (Equiv.swap 1 2) *
        formalWeightedPerm (chargeExponent 1 0 2) (Equiv.swap 0 1) =
      formalWeightedPerm (chargeExponent 1 2 0) (Equiv.swap 1 2) *
        formalWeightedPerm (chargeExponent 1 0 2) (Equiv.swap 0 1) *
        formalWeightedPerm (chargeExponent 1 2 0) (Equiv.swap 1 2)
    rw [formalWeightedPerm_mul, formalWeightedPerm_mul, formalWeightedPerm_mul,
      formalWeightedPerm_mul]
    have hperm : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) =
        Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) := by decide
    rw [hperm]
    congr 1
    funext p
    have e01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
    have e01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
    have e01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
    have e12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
    have e12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
    have e12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl
    simp only [chargeExponent, Function.comp_apply, e01_0, e01_1, e01_2, e12_0, e12_1, e12_2]
    ring
  · rw [isFormalMonodromyRep_charges_iff]
    intro m p
    rw [Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ]
    exact ⟨coeff_formalWeightedPerm_apply _ _ m p, coeff_formalWeightedPerm_apply _ _ m p⟩

/-- In this case the coefficient of `ℏ` of the formal monodromy of the generator `σ 0` sends
`e₀ ⊗ e₁ ⊗ e₀` to `-(1 / 2 + log 2 / (πi)) e₁ ⊗ e₀ ⊗ e₀`. On two points the factor is `-1 / 2`;
the term with `log 2` comes from the operators between the moving points and the fixed third
point. -/
theorem isFormalMonodromyRep_charges_apply
    (ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))))ˣ)
    (h : IsFormalMonodromyRep (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ) :
    PowerSeries.coeff 1 (ρ (Braid.BraidGroup.σ 0)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1]) =
      (-(1 / 2 + (Real.log 2 : ℂ) / (Real.pi * Complex.I))) •
        tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1] := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have key := ((isFormalMonodromyRep_charges_iff ρ).1 h 1 ![0, 1, 0]).1
  have e1 : tensorBasis 3 ![0, 1, 0] =
      tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1] := by
    rw [tensorBasis_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have e2 : tensorBasis 3 (![0, 1, 0] ∘ Equiv.swap (0 : Fin 3) 1) =
      tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1] := by
    rw [tensorBasis_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : chargeExponent 1 0 2 ![0, 1, 0] ^ 1 / ((1 ! : ℕ) : ℂ) =
      -(1 / 2 + (Real.log 2 : ℂ) / (Real.pi * Complex.I)) := by
    simp only [chargeExponent, charge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    field_simp
    ring
  rw [e1, e2, e3] at key
  exact key

/-- In this case a representation whose generator `σ 0` has on `e₀ ⊗ e₁ ⊗ e₀` the coefficient of
`ℏ` of two points, the exchange of the two factors times `-1 / 2`, is not the formal monodromy
representation on three points. -/
theorem not_isFormalMonodromyRep_charges_of_apply
    (ρ : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))))ˣ)
    (hρ : PowerSeries.coeff 1 (ρ (Braid.BraidGroup.σ 0)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1]) =
      (-(1 / 2 : ℂ)) • tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1]) :
    ¬ IsFormalMonodromyRep (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ := by
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 := isFormalMonodromyRep_charges_apply ρ h
  rw [hρ] at h1
  have h2 := congrArg (coordProd 3 ![1, 0, 0]) h1
  rw [map_smul, map_smul, coordProd_tprod] at h2
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.single_eq_same, mul_one, smul_eq_mul, neg_inj] at h2
  have h3 : (Real.log 2 : ℂ) / (Real.pi * Complex.I) = 0 := by linear_combination -h2
  have h4 : (Real.log 2 : ℂ) = 0 := by
    rcases div_eq_zero_iff.1 h3 with h5 | h5
    · exact h5
    · exact absurd h5 (mul_ne_zero hpi hI)
  have h5 : Real.log 2 = 0 := by exact_mod_cast h4
  have h6 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [h5] at h6
  exact lt_irrefl _ h6

/-- A series of operators that multiply the vectors of a basis by `θ ^ m / m!` and send them to
given vectors sums, after the substitution of a complex number for `ℏ`, to the operator that
multiplies by the exponentials. -/
private theorem hasSum_of_apply_basis {J M : Type*} [Fintype J] [AddCommGroup M] [Module ℂ M]
    (𝔟 : Module.Basis J ℂ M) (T : Module.End ℂ M) (Tm : ℕ → Module.End ℂ M) (ħ : ℂ) (θ : J → ℂ)
    (y : J → M) (hT : ∀ p, T (𝔟 p) = Complex.exp (ħ * θ p) • y p)
    (hTm : ∀ m p, Tm m (𝔟 p) = (θ p ^ m / (m ! : ℂ)) • y p) (ξ : Module.Dual ℂ M) (x : M) :
    HasSum (fun m : ℕ => ħ ^ m * ξ (Tm m x)) (ξ (T x)) := by
  have hx := (𝔟.sum_repr x).symm
  have hterm : ∀ m : ℕ, ħ ^ m * ξ (Tm m x) =
      ∑ p, (ħ * θ p) ^ m / (m ! : ℂ) * (𝔟.repr x p * ξ (y p)) := fun m => by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hTm, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_pow]
    ring
  have hval : ξ (T x) = ∑ p, Complex.exp (ħ * θ p) * (𝔟.repr x p * ξ (y p)) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hT, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hval, funext hterm]
  exact hasSum_sum fun p _ => hasSum_exp_mul _ _

/-- In this case, on three points, the formal monodromy representation is the expansion in
powers of `ħ` of the monodromy representation: for every generator, every vector `x` and every
linear form `ξ`, the series `∑ ħ ^ m ξ (ρ_m x)`, in which `ρ_m` is the coefficient of `ℏ ^ m` of
the formal monodromy of the generator, converges to `ξ (ρ x)`, where `ρ` is the monodromy of the
generator for the complex number `ħ`. -/
theorem hasSum_formal_monodromy_charges {ħ : ℂ}
    (ρ : Braid.BraidGroup 3 →* (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))ˣ)
    (hρ : IsMonodromyRep (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ)
    (ρf : Braid.BraidGroup 3 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))))ˣ)
    (hρf : IsFormalMonodromyRep (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρf) (i : Fin (3 - 1))
    (ξ : Module.Dual ℂ (⨂[ℂ]^3 (Fin 2 → ℂ))) (x : ⨂[ℂ]^3 (Fin 2 → ℂ)) :
    HasSum (fun m : ℕ => ħ ^ m * ξ (PowerSeries.coeff m (ρf (Braid.BraidGroup.σ i)).val x))
      (ξ ((ρ (Braid.BraidGroup.σ i)).val x)) := by
  have hn := (isMonodromyRep_charges_iff ħ ρ).1 hρ
  have hf := (isFormalMonodromyRep_charges_iff ρf).1 hρf
  have hi : i = 0 ∨ i = 1 := by
    have := i.isLt
    rcases i with ⟨_ | _ | i, hi⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  rcases hi with rfl | rfl
  · exact hasSum_of_apply_basis (tensorBasis 3) _
      (fun m => PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 0)).val) ħ (chargeExponent 1 0 2)
      (fun p => tensorBasis 3 (p ∘ Equiv.swap 0 1)) (fun p => (hn p).1) (fun m p => (hf m p).1)
      ξ x
  · exact hasSum_of_apply_basis (tensorBasis 3) _
      (fun m => PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 1)).val) ħ (chargeExponent 1 2 0)
      (fun p => tensorBasis 3 (p ∘ Equiv.swap 1 2)) (fun p => (hn p).2) (fun m p => (hf m p).2)
      ξ x

end Charges

section Sl2

open LieAlgebra

/-- Two operators on `ℂ² ⊗ ℂ²` are equal when they agree on the tensors `e_p ⊗ e_q`. -/
private theorem ext_two {f g : Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ))}
    (h : ∀ p q : Fin 2, f (tprod ℂ ![Pi.single p 1, Pi.single q 1]) =
      g (tprod ℂ ![Pi.single p 1, Pi.single q 1])) : f = g := by
  refine PiTensorProduct.ext
    (Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin 2)) fun v => ?_)
  have hv : (fun i => Pi.basisFun ℂ (Fin 2) (v i)) = ![Pi.single (v 0) 1, Pi.single (v 1) 1] := by
    funext k
    fin_cases k <;> simp
  simp only [LinearMap.compMultilinearMap_apply, hv]
  exact h _ _

private theorem tprod_zero_left {W : Type*} [AddCommGroup W] [Module ℂ W] (y : W) :
    PiTensorProduct.tprod ℂ ![(0 : W), y] = 0 :=
  (PiTensorProduct.tprod ℂ).map_coord_zero 0 rfl

private theorem tprod_zero_right {W : Type*} [AddCommGroup W] [Module ℂ W] (x : W) :
    PiTensorProduct.tprod ℂ ![x, (0 : W)] = 0 :=
  (PiTensorProduct.tprod ℂ).map_coord_zero 1 rfl

private theorem sub_half_smul {W : Type*} [AddCommGroup W] [Module ℂ W] (x : W) :
    x - (2⁻¹ : ℂ) • x = (2⁻¹ : ℂ) • x := by
  have h : (1 : ℂ) • x - (2⁻¹ : ℂ) • x = (2⁻¹ : ℂ) • x := by
    rw [← sub_smul]
    norm_num
  rwa [one_smul] at h

private theorem tprod_neg_right {W : Type*} [AddCommGroup W] [Module ℂ W] (x y : W) :
    PiTensorProduct.tprod ℂ ![x, -y] = -PiTensorProduct.tprod ℂ ![x, y] := by
  have h := (PiTensorProduct.tprod ℂ).map_smul_univ ![(1 : ℂ), -1] ![x, y]
  have h2 : (fun i => ![(1 : ℂ), -1] i • ![x, y] i) = ![x, -y] := by
    funext k
    fin_cases k <;> simp
  rw [h2] at h
  simpa [Fin.prod_univ_two] using h

private theorem tprod_neg_left {W : Type*} [AddCommGroup W] [Module ℂ W] (x y : W) :
    PiTensorProduct.tprod ℂ ![-x, y] = -PiTensorProduct.tprod ℂ ![x, y] := by
  have h := (PiTensorProduct.tprod ℂ).map_smul_univ ![(-1 : ℂ), 1] ![x, y]
  have h2 : (fun i => ![(-1 : ℂ), 1] i • ![x, y] i) = ![-x, y] := by
    funext k
    fin_cases k <;> simp
  rw [h2] at h
  simpa [Fin.prod_univ_two] using h

theorem sl2E_single_zero : ⁅sl2E ℂ, (Pi.single 0 1 : Fin 2 → ℂ)⁆ = 0 := by
  funext k
  fin_cases k <;> simp [sl2E, SpecialLinear.val_single, Matrix.mulVec, dotProduct]

theorem sl2E_single_one : ⁅sl2E ℂ, (Pi.single 1 1 : Fin 2 → ℂ)⁆ = Pi.single 0 1 := by
  funext k
  fin_cases k <;> simp [sl2E, SpecialLinear.val_single, Matrix.mulVec, dotProduct]

theorem sl2F_single_zero : ⁅sl2F ℂ, (Pi.single 0 1 : Fin 2 → ℂ)⁆ = Pi.single 1 1 := by
  funext k
  fin_cases k <;> simp [sl2F, SpecialLinear.val_single, Matrix.mulVec, dotProduct]

theorem sl2F_single_one : ⁅sl2F ℂ, (Pi.single 1 1 : Fin 2 → ℂ)⁆ = 0 := by
  funext k
  fin_cases k <;> simp [sl2F, SpecialLinear.val_single, Matrix.mulVec, dotProduct]

theorem sl2H_single_zero : ⁅sl2H ℂ, (Pi.single 0 1 : Fin 2 → ℂ)⁆ = Pi.single 0 1 := by
  funext k
  fin_cases k <;> simp [sl2H, SpecialLinear.val_singleSubSingle, Matrix.mulVec, dotProduct]

theorem sl2H_single_one : ⁅sl2H ℂ, (Pi.single 1 1 : Fin 2 → ℂ)⁆ = -Pi.single 1 1 := by
  funext k
  fin_cases k <;> simp [sl2H, SpecialLinear.val_singleSubSingle, Matrix.mulVec, dotProduct]

/-- The Casimir tensor `e ⊗ f + f ⊗ e + h ⊗ h / 2` of the trace form of `sl₂` acts on
`ℂ² ⊗ ℂ²` as the exchange of the factors minus one half. -/
theorem leg_casimirTensor_sl2 :
    leg (n := 2) (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 0 1 =
      swapLeg (n := 2) (Fin 2 → ℂ) 0 - (1 / 2 : ℂ) • 1 := by
  rw [casimirTensor_sl2TraceForm]
  refine ext_two ?_
  simp only [leg_add, leg_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, leg_zero_one_tprod, swapLeg_two_tprod, Fin.forall_fin_two,
    sl2E_single_zero, sl2E_single_one, sl2F_single_zero, sl2F_single_one, sl2H_single_zero,
    sl2H_single_one, tprod_zero_left, tprod_zero_right, tprod_neg_left, tprod_neg_right,
    zero_add, add_zero, smul_neg, one_div, ← sub_eq_add_neg, sub_half_smul, sub_neg_eq_add,
    and_self]

theorem leg_casimirTensor_sl2' :
    leg (n := 2) (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 1 0 =
      swapLeg (n := 2) (Fin 2 → ℂ) 0 - (1 / 2 : ℂ) • 1 := by
  rw [casimirTensor_sl2TraceForm]
  refine ext_two ?_
  simp only [leg_add, leg_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, leg_one_zero_tprod, swapLeg_two_tprod, Fin.forall_fin_two,
    sl2E_single_zero, sl2E_single_one, sl2F_single_zero, sl2F_single_one, sl2H_single_zero,
    sl2H_single_one, tprod_zero_left, tprod_zero_right, tprod_neg_left, tprod_neg_right,
    zero_add, add_zero, smul_neg, one_div, ← sub_eq_add_neg, sub_half_smul, sub_neg_eq_add,
    and_self]

private theorem sub_half_add_sub_half {W : Type*} [AddCommGroup W] [Module ℂ W] (P I : W) :
    P - (1 / 2 : ℂ) • I + (P - (1 / 2 : ℂ) • I) = (2 : ℂ) • P + (-1 : ℂ) • I := by
  module

private theorem eigen_symm {W : Type*} [AddCommGroup W] [Module ℂ W] (e f : ℂ) (x : W) :
    ((e + f) / 2) • x + ((e - f) / 2) • x = e • x := by
  module

private theorem eigen_anti {W : Type*} [AddCommGroup W] [Module ℂ W] (e f : ℂ) (x : W) :
    ((e + f) / 2) • -x + ((e - f) / 2) • x = -(f • x) := by
  module

/-- For `sl₂` with the trace form acting on `ℂ²`, on two points, `t_12 + t_21` is twice the
exchange of the factors minus one. -/
theorem leg_casimirTensor_sl2_add :
    leg (n := 2) (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 0 1 +
        leg (n := 2) (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 1 0 =
      (2 : ℂ) • swapLeg (n := 2) (Fin 2 → ℂ) 0 + (-1 : ℂ) • 1 := by
  rw [leg_casimirTensor_sl2, leg_casimirTensor_sl2']
  exact sub_half_add_sub_half (swapLeg (n := 2) (Fin 2 → ℂ) 0) 1

/-- The Knizhnik–Zamolodchikov equations of `sl₂` with the trace form and the module `ℂ²`, on
two points: for every complex `ħ` the monodromy representation exists, and it sends the
generator to the operator with the eigenvalue `exp (ħ / 4)` on the symmetric tensors and
`-exp (-3 ħ / 4)` on the antisymmetric ones. With `q = exp (ħ / 2)` these are `q ^ (1 / 2)` and
`-q ^ (-3 / 2)`, the eigenvalues of the braiding of the quantum group on the square of its
two-dimensional module. -/
theorem isMonodromyRep_sl2 (ħ : ℂ) :
    (∃ ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)))ˣ,
      IsMonodromyRep (Fin 2 → ℂ) ħ (casimirTensor (sl2TraceForm ℂ)) 2 ρ) ∧
    ∀ ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)))ˣ,
      IsMonodromyRep (Fin 2 → ℂ) ħ (casimirTensor (sl2TraceForm ℂ)) 2 ρ →
        (∀ x, swapLeg (n := 2) (Fin 2 → ℂ) 0 x = x →
          (ρ (Braid.BraidGroup.σ 0)).val x = Complex.exp (ħ / 4) • x) ∧
        ∀ x, swapLeg (n := 2) (Fin 2 → ℂ) 0 x = -x →
          (ρ (Braid.BraidGroup.σ 0)).val x = -(Complex.exp (-(3 * ħ) / 4) • x) := by
  refine ⟨exists_isMonodromyRep_two ħ leg_casimirTensor_sl2_add
    (isSymmInvariantTensor_casimirTensor_of_isSymm _ (sl2TraceForm_isSymm ℂ)
      (sl2TraceForm_lieInvariant ℂ)), fun ρ h => ?_⟩
  have hρ := ((isMonodromyRep_two_iff leg_casimirTensor_sl2_add ρ).1 h).2
  have h1 : ħ * (2 + -1) / 4 = ħ / 4 := by ring
  have h2 : ħ * (-1 - 2) / 4 = -(3 * ħ) / 4 := by ring
  rw [h1, h2] at hρ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hρ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hx,
      Module.End.one_apply]
    exact eigen_symm _ _ _
  · rw [hρ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hx,
      Module.End.one_apply]
    exact eigen_anti _ _ _

/-- In this case, for `ħ = 4`, the exchange of the two factors is not the monodromy of the
generator: on `e₀ ⊗ e₀` the monodromy is the multiplication by `exp 1`. -/
theorem isMonodromyRep_sl2_ne_swapLeg
    (ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)))ˣ)
    (h : IsMonodromyRep (Fin 2 → ℂ) 4 (casimirTensor (sl2TraceForm ℂ)) 2 ρ) :
    (ρ (Braid.BraidGroup.σ 0)).val ≠ swapLeg (Fin 2 → ℂ) 0 := by
  intro hρ
  have hx : swapLeg (n := 2) (Fin 2 → ℂ) 0
      (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1]) =
      tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] := swapLeg_two_tprod _ _
  have h1 := ((isMonodromyRep_sl2 4).2 ρ h).1 _ hx
  rw [hρ, hx, div_self (by norm_num : (4 : ℂ) ≠ 0)] at h1
  have h2 := congrArg (coordProd 2 fun _ => (0 : Fin 2)) h1
  rw [map_smul, coordProd_tprod] at h2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
    mul_one, smul_eq_mul] at h2
  have h2' : Complex.exp 1 = 1 := h2.symm
  have h3 : Real.exp 1 = 1 := by
    have h5 : (Complex.exp ((1 : ℝ) : ℂ)).re = Real.exp 1 := Complex.exp_ofReal_re 1
    rw [Complex.ofReal_one, h2'] at h5
    simpa using h5.symm
  have h4 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [h3] at h4
  norm_num at h4

private theorem swap_mul_first {A : Type*} [Ring A] [Algebra ℂ A] (P : A) (hP : P * P = 1) :
    P * (((1 ! : ℕ) : ℂ)⁻¹ • ((1 / 4 : ℂ) • ((2 : ℂ) • P + (-1 : ℂ) • 1)) ^ 1) =
      (1 / 2 : ℂ) • 1 - (1 / 4 : ℂ) • P := by
  rw [pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, mul_smul_comm, mul_add,
    mul_smul_comm, mul_smul_comm, hP, mul_one]
  module

/-- For `sl₂` with the trace form and the module `ℂ²`, on two points: the formal monodromy
representation exists, and its generator is the exchange `P` of the two factors times the
exponential series of `ℏ t_12 / 2`, where `t_12 = P - 1 / 2`; the coefficient of `ℏ` is
`1 / 2 - P / 4`. -/
theorem isFormalMonodromyRep_sl2 :
    (∃ ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ))))ˣ,
      IsFormalMonodromyRep (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 2 ρ) ∧
    ∀ ρ : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ))))ˣ,
      IsFormalMonodromyRep (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 2 ρ →
        PowerSeries.coeff 1 (ρ (Braid.BraidGroup.σ 0)).val =
          (1 / 2 : ℂ) • 1 - (1 / 4 : ℂ) • swapLeg (Fin 2 → ℂ) 0 := by
  refine ⟨exists_isFormalMonodromyRep_two _
    (isSymmInvariantTensor_casimirTensor_of_isSymm _ (sl2TraceForm_isSymm ℂ)
      (sl2TraceForm_lieInvariant ℂ)), fun ρ h => ?_⟩
  rw [((isFormalMonodromyRep_two_iff _ ρ).1 h).2 1, leg_casimirTensor_sl2_add]
  exact swap_mul_first (swapLeg (n := 2) (Fin 2 → ℂ) 0) (swapLeg_mul_self 0)

private theorem quadratic_of_mul_self {A : Type*} [Ring A] [Algebra ℂ A] (P : A)
    (hP : P * P = 1) (e f : ℂ) :
    (((e + f) / 2) • P + ((e - f) / 2) • (1 : A) - e • (1 : A)) *
      (((e + f) / 2) • P + ((e - f) / 2) • (1 : A) + f • (1 : A)) = 0 := by
  have h1 : ((e + f) / 2) • P + ((e - f) / 2) • (1 : A) - e • (1 : A) =
      ((e + f) / 2) • (P - 1) := by
    module
  have h2 : ((e + f) / 2) • P + ((e - f) / 2) • (1 : A) + f • (1 : A) =
      ((e + f) / 2) • (P + 1) := by
    module
  have h3 : (P - 1) * (P + 1) = 0 := by
    rw [sub_mul, mul_add, one_mul, mul_one, hP]
    abel
  rw [h1, h2, smul_mul_smul_comm, h3, smul_zero]

/-- For `sl₂` with the trace form and the module `ℂ²`, on two points, the monodromy `T` of the
generator satisfies `(T - exp (ħ / 4)) (T + exp (-3 ħ / 4)) = 0`. With `s = exp (ħ / 4)`, so that
`q = s ^ 2 = exp (ħ / 2)`, this is the quadratic relation `(c - s) (c + s⁻³) = 0` of the braiding
of the two-dimensional module of quantum `sl₂` with itself. -/
theorem isMonodromyRep_sl2_quadratic (ħ : ℂ)
    (ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)))ˣ)
    (h : IsMonodromyRep (Fin 2 → ℂ) ħ (casimirTensor (sl2TraceForm ℂ)) 2 ρ) :
    ((ρ (Braid.BraidGroup.σ 0)).val - Complex.exp (ħ / 4) • 1) *
      ((ρ (Braid.BraidGroup.σ 0)).val + Complex.exp (-(3 * ħ) / 4) • 1) = 0 := by
  have hρ := ((isMonodromyRep_two_iff leg_casimirTensor_sl2_add ρ).1 h).2
  have h1 : ħ * (2 + -1) / 4 = ħ / 4 := by ring
  have h2 : ħ * (-1 - 2) / 4 = -(3 * ħ) / 4 := by ring
  rw [h1, h2] at hρ
  rw [hρ]
  exact quadratic_of_mul_self (swapLeg (n := 2) (Fin 2 → ℂ) 0) (swapLeg_mul_self 0) _ _

/-- For `sl₂` with the trace form and the module `ℂ²`, on two points: the formal monodromy
representation is the expansion in powers of `ħ` of the monodromy representation. -/
theorem hasSum_formal_monodromy_sl2 (ħ : ℂ)
    (ρ : Braid.BraidGroup 2 →* (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)))ˣ)
    (hρ : IsMonodromyRep (Fin 2 → ℂ) ħ (casimirTensor (sl2TraceForm ℂ)) 2 ρ)
    (ρf : Braid.BraidGroup 2 →* (PowerSeries (Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ))))ˣ)
    (hρf : IsFormalMonodromyRep (Fin 2 → ℂ) (casimirTensor (sl2TraceForm ℂ)) 2 ρf)
    (ξ : Module.Dual ℂ (⨂[ℂ]^2 (Fin 2 → ℂ))) (x : ⨂[ℂ]^2 (Fin 2 → ℂ)) :
    HasSum (fun m : ℕ => ħ ^ m * ξ (PowerSeries.coeff m (ρf (Braid.BraidGroup.σ 0)).val x))
      (ξ ((ρ (Braid.BraidGroup.σ 0)).val x)) :=
  hasSum_formal_monodromy_two leg_casimirTensor_sl2_add ρ hρ ρf hρf ξ x

/-- The linear form on `sl₂ ⊗ sl₂` that sends `x ⊗ y` to `Tr (x a) Tr (y b)`. -/
private noncomputable def traceTmul (a b : SpecialLinear.sl (Fin 2) ℂ) :
    SpecialLinear.sl (Fin 2) ℂ ⊗[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ ((sl2TraceForm ℂ).flip a)
    ((sl2TraceForm ℂ).flip b))

private theorem traceTmul_tmul (a b x y : SpecialLinear.sl (Fin 2) ℂ) :
    traceTmul a b (x ⊗ₜ[ℂ] y) = sl2TraceForm ℂ x a * sl2TraceForm ℂ y b := by
  simp [traceTmul]

/-- In `sl₂` the tensor `e ⊗ f` is not symmetric, so the equations written with it have no
monodromy representation, on any number of points and for any `ħ`. -/
theorem not_isMonodromyRep_sl2_tmul (ħ : ℂ) (n : ℕ)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n (Fin 2 → ℂ)))ˣ) :
    ¬ IsMonodromyRep (Fin 2 → ℂ) ħ (sl2E ℂ ⊗ₜ[ℂ] sl2F ℂ) n ρ := by
  rintro ⟨⟨h, -⟩, -⟩
  have h2 := congrArg (traceTmul (sl2E ℂ) (sl2F ℂ)) h
  rw [TensorProduct.comm_tmul, traceTmul_tmul, traceTmul_tmul, sl2TraceForm_E, sl2TraceForm_F,
    sl2TraceForm_E, sl2TraceForm_F] at h2
  simp [sl2E, sl2F, SpecialLinear.val_single] at h2

/-- In `sl₂` the tensor `h ⊗ h`, for `h = E₁₁ - E₂₂`, is symmetric and is not invariant: `f`
sends it to `2 (f ⊗ h + h ⊗ f)`. So the equations written with it have no monodromy
representation. -/
theorem not_isMonodromyRep_sl2_tmul_self (ħ : ℂ) (n : ℕ)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n (Fin 2 → ℂ)))ˣ) :
    ¬ IsMonodromyRep (Fin 2 → ℂ) ħ
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) ⊗ₜ[ℂ]
        SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) n ρ := by
  rintro ⟨⟨-, h⟩, -⟩
  have h2 := congrArg (traceTmul (sl2E ℂ) (sl2H ℂ)) (h (sl2F ℂ))
  change traceTmul (sl2E ℂ) (sl2H ℂ) ⁅sl2F ℂ, sl2H ℂ ⊗ₜ[ℂ] sl2H ℂ⁆ = _ at h2
  rw [TensorProduct.LieModule.lie_tmul_right, map_add, traceTmul_tmul, traceTmul_tmul,
    map_zero, sl2TraceForm_E, sl2TraceForm_E, sl2TraceForm_H, sl2TraceForm_H] at h2
  simp [sl2F, sl2H, Ring.lie_def, SpecialLinear.val_single,
    SpecialLinear.val_singleSubSingle] at h2

/-- Likewise the formal equations written with the tensor `h ⊗ h` of `sl₂` have no formal
monodromy representation. -/
theorem not_isFormalMonodromyRep_sl2_tmul_self (n : ℕ)
    (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n (Fin 2 → ℂ))))ˣ) :
    ¬ IsFormalMonodromyRep (Fin 2 → ℂ)
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) ⊗ₜ[ℂ]
        SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) n ρ := by
  rintro ⟨⟨-, h⟩, -⟩
  have h2 := congrArg (traceTmul (sl2E ℂ) (sl2H ℂ)) (h (sl2F ℂ))
  change traceTmul (sl2E ℂ) (sl2H ℂ) ⁅sl2F ℂ, sl2H ℂ ⊗ₜ[ℂ] sl2H ℂ⁆ = _ at h2
  rw [TensorProduct.LieModule.lie_tmul_right, map_add, traceTmul_tmul, traceTmul_tmul,
    map_zero, sl2TraceForm_E, sl2TraceForm_E, sl2TraceForm_H, sl2TraceForm_H] at h2
  simp [sl2F, sl2H, Ring.lie_def, SpecialLinear.val_single,
    SpecialLinear.val_singleSubSingle] at h2

end Sl2

end MonodromySanity

end KZ
