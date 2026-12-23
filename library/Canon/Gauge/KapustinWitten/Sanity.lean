/-
Tests of the Kapustin–Witten equations in coordinates and of their linearisation.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.NoncommRing

/-!
# Tests for the Kapustin–Witten equations

The Hodge star of the coordinates has the standard values on flat and stretched metrics and gives the
Nahm pole as a solution exactly with the orientation `(x, y)`.  The linearisation is the linear
part of the equations, and its last component is the formal adjoint of the infinitesimal gauge
action: their pairing differs by a divergence.
-/

noncomputable section

namespace KapustinWitten.Sanity

open Matrix Finset

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The symbol is the product of the differences of the indices over `12`. -/
theorem leviCivita_eq (a b c d : Fin 4) :
    leviCivita ![a, b, c, d] = (((b.1 : ℝ) - a.1) * (c.1 - a.1) * (d.1 - a.1) * (c.1 - b.1) *
      (d.1 - b.1) * (d.1 - c.1)) / 12 := by
  have key : ∀ a b c d : Fin 4, 12 * ((1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix ![a, b, c, d] id).det =
      ((b.1 : ℤ) - a.1) * (c.1 - a.1) * (d.1 - a.1) * (c.1 - b.1) * (d.1 - b.1) * (d.1 - c.1) := by
    decide +kernel
  have e : leviCivita ![a, b, c, d] =
      ((((1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix ![a, b, c, d] id).det : ℤ) : ℝ) := by
    have e' : (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix ![a, b, c, d] id =
        ((1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix ![a, b, c, d] id).map (Int.castRingHom ℝ) := by
      refine Matrix.ext fun r s => ?_
      show (1 : Matrix (Fin 4) (Fin 4) ℝ) (![a, b, c, d] r) s =
        (Int.castRingHom ℝ) ((1 : Matrix (Fin 4) (Fin 4) ℤ) (![a, b, c, d] r) s)
      generalize (![a, b, c, d] : Fin 4 → Fin 4) r = x
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [leviCivita, e', ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  generalize hD : ((1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix ![a, b, c, d] id).det = D at e
  have := congrArg (fun n : ℤ => (n : ℝ)) (hD ▸ key a b c d)
  push_cast at this
  rw [e]
  linarith

/-- The symbol is `1` on `(0, 1, 2, 3)`, changes sign under an exchange and vanishes on repeated
indices. -/
theorem leviCivita_values :
    leviCivita ![0, 1, 2, 3] = 1 ∧ leviCivita ![1, 0, 2, 3] = -1 ∧
      leviCivita ![2, 3, 0, 1] = 1 ∧ leviCivita ![0, 0, 2, 3] = 0 := by
  simp only [leviCivita_eq]
  norm_num

/-- On the flat metric the star is `½ ∑ ε ω`. -/
theorem starTwo_one_apply (ω : Fin 4 → Fin 4 → 𝔸) (a b : Fin 4) :
    starTwo 1 ω a b = (1 / 2 : ℝ) • ∑ c, ∑ d, leviCivita ![a, b, c, d] • ω c d := by
  simp [starTwo, Matrix.one_apply]

/-- For the flat metric `⋆(dx⁰ ∧ dx¹) = dx² ∧ dx³`, and cyclically in `(1, 2, 3)`. -/
theorem starTwo_one (ω : Fin 4 → Fin 4 → 𝔸) (h : ∀ a b, ω b a = -ω a b) :
    starTwo 1 ω 0 1 = ω 2 3 ∧ starTwo 1 ω 0 2 = ω 3 1 ∧ starTwo 1 ω 0 3 = ω 1 2 ∧
      starTwo 1 ω 2 3 = ω 0 1 ∧ starTwo 1 ω 3 1 = ω 0 2 ∧ starTwo 1 ω 1 2 = ω 0 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [starTwo_one_apply, Fin.sum_univ_four, leviCivita_eq] <;>
    norm_num <;>
    simp [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3] <;> module

/-- On the stretched metric the star sees both the volume factor `2` and the raised indices. -/
theorem starTwo_stretched (ω : Fin 4 → Fin 4 → 𝔸) (h : ∀ a b, ω b a = -ω a b) :
    starTwo (Matrix.diagonal ![1, 1, 1, 4]) ω 2 3 = (2 : ℝ) • ω 0 1 ∧
      starTwo (Matrix.diagonal ![1, 1, 1, 4]) ω 1 2 = (1 / 2 : ℝ) • ω 0 3 := by
  set g : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, 4] with hg
  have hi : g⁻¹ = Matrix.diagonal ![1, 1, 1, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have hd : Real.sqrt g.det = 2 := by
    have h4 : g.det = 2 ^ 2 := by simp [hg, Fin.prod_univ_four]; norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  constructor <;>
    simp [starTwo, hi, hd, Fin.sum_univ_four, Matrix.diagonal_apply, leviCivita_eq] <;>
    simp [h 0 1, h 0 3] <;> module

/-- In flat space `⋆(dx⁰ ∧ dx¹)` is `1` on `(2, 3)`. -/
theorem starTwo_value :
    starTwo (1 : Matrix (Fin 4) (Fin 4) ℝ)
      (![![0, 1, 0, 0], ![-1, 0, 0, 0], 0, 0] : Fin 4 → Fin 4 → ℝ) 2 3 = 1 := by
  simp [starTwo_one_apply, Fin.sum_univ_four, leviCivita_eq]
  norm_num

/-- The coefficient of the divergence multiplies the value of the one-form: `c = (5, 0, 0, 0)` and
`φ = dx⁰` give `5`. -/
theorem equations_divergence_value :
    (jetEquations (1 : Matrix (Fin 4) (Fin 4) ℝ) ![5, 0, 0, 0] (0 : OneJet ℝ)
      (![1, 0, 0, 0], 0)).2 = 5 := by
  simp [jetEquations, divergence, Fin.sum_univ_four, Matrix.one_apply]

/-- The jet at height `y` of the field `∑ tₐ dxᵃ / y`. -/
def poleJet (t : Fin 3 → 𝔸) (y : ℝ) : OneJet 𝔸 :=
  (![y⁻¹ • t 0, y⁻¹ • t 1, y⁻¹ • t 2, 0],
    ![0, 0, 0, ![-(y⁻¹ ^ 2) • t 0, -(y⁻¹ ^ 2) • t 1, -(y⁻¹ ^ 2) • t 2, 0]])

/-- The left side of the equations at a pole, written out. -/
theorem equations_pole (t : Fin 3 → 𝔸) (y : ℝ) :
    (jetEquations 1 0 0 (poleJet t y)).2 = 0 ∧
      (jetEquations 1 0 0 (poleJet t y)).1 0 1 = y⁻¹ ^ 2 • (t 2 - (t 0 * t 1 - t 1 * t 0)) ∧
      (jetEquations 1 0 0 (poleJet t y)).1 1 2 = y⁻¹ ^ 2 • (t 0 - (t 1 * t 2 - t 2 * t 1)) ∧
      (jetEquations 1 0 0 (poleJet t y)).1 2 0 = y⁻¹ ^ 2 • (t 1 - (t 2 * t 0 - t 0 * t 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [jetEquations, divergence, poleJet, starTwo_one_apply, leviCivita_eq, Fin.sum_univ_four,
      pow_two] <;> norm_num <;> module

/-- The first equation is skew in its indices. -/
theorem equations_skew (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : OneJet 𝔸) :
    (∀ a b, (jetEquations g c A φ).1 a b = -(jetEquations g c A φ).1 b a) ∧
      ∀ a, (jetEquations g c A φ).1 a a = 0 := by
  have h : ∀ a b d e, leviCivita ![a, b, d, e] = -leviCivita ![b, a, d, e] := fun a b d e => by
    simp only [leviCivita_eq]; ring
  have s : ∀ ω : Fin 4 → Fin 4 → 𝔸, ∀ a b, starTwo g ω a b = -starTwo g ω b a := fun ω a b => by
    simp only [starTwo]
    rw [← smul_neg]
    simp only [← Finset.sum_neg_distrib, ← neg_smul]
    simp_rw [h a b, neg_mul]
  have k : ∀ a b, (jetEquations g c A φ).1 a b = -(jetEquations g c A φ).1 b a := fun a b => by
    simp only [jetEquations]
    rw [s _ a b]
    abel
  refine ⟨k, fun a => ?_⟩
  have h0 : ∀ d e, leviCivita ![a, a, d, e] = 0 := fun d e => by
    simp only [leviCivita_eq]; ring
  simp [jetEquations, starTwo, h0]

/-- **The Nahm pole is a solution**: for `[t₀, t₁] = t₂` and cyclically, `A = 0`,
`φ = ∑ tₐ dxᵃ / y` solves the equations for the orientation `(x₀, x₁, x₂, y)`. -/
theorem equations_nahm (t : Fin 3 → 𝔸) (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1) (y : ℝ) (a b : Fin 4) :
    (jetEquations 1 0 0 (poleJet t y)).1 a b = 0 := by
  obtain ⟨-, e2, e0, e1⟩ := equations_pole t y
  rw [h0, sub_self, smul_zero] at e2
  rw [h1, sub_self, smul_zero] at e0
  rw [h2, sub_self, smul_zero] at e1
  have z3 : ∀ c : Fin 3, (jetEquations 1 0 0 (poleJet t y)).1 c.castSucc 3 = 0 := by
    intro c
    fin_cases c <;>
      simp [jetEquations, poleJet, starTwo_one_apply, leviCivita_eq, Fin.sum_univ_four]
  have skew := equations_skew (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 (poleJet t y)
  fin_cases a <;> fin_cases b
  exacts [skew.2 0, e2, by rw [skew.1]; exact neg_eq_zero.2 e1, z3 0,
    by rw [skew.1]; exact neg_eq_zero.2 e2, skew.2 1, e0, z3 1,
    e1, by rw [skew.1]; exact neg_eq_zero.2 e0, skew.2 2, z3 2,
    by rw [skew.1]; exact neg_eq_zero.2 (z3 0), by rw [skew.1]; exact neg_eq_zero.2 (z3 1),
    by rw [skew.1]; exact neg_eq_zero.2 (z3 2), skew.2 3]

/-- The rotations about the three axes, a triple in `so(3)`. -/
def rotation : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0],
    !![0, -1, 0; 1, 0, 0; 0, 0, 0]]

/-- An example: the pole with the rotations of `ℝ³` solves the equations. -/
theorem equations_rotation (y : ℝ) (a b : Fin 4) :
    (jetEquations 1 0 0 (poleJet rotation y)).1 a b = 0 := by
  refine equations_nahm rotation ?_ ?_ ?_ y a b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [rotation]

/-- The example at height one, written out. -/
theorem equations_rotation_one :
    (jetEquations (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (0 : OneJet (Matrix (Fin 3) (Fin 3) ℝ))
      (![!![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, -1, 0; 1, 0, 0; 0, 0, 0], 0],
        ![0, 0, 0, ![-!![0, 0, 0; 0, 0, -1; 0, 1, 0], -!![0, 0, 1; 0, 0, 0; -1, 0, 0], -!![0, -1, 0; 1, 0, 0; 0, 0, 0], 0]])).1 0 1 = 0 := by
  have h := equations_rotation 1 0 1
  simpa [poleJet, rotation] using h

/-- With the sign of the pole reversed it is no solution. -/
theorem equations_rotation_neg : (jetEquations 1 0 0 (poleJet (-rotation) 1)).1 0 1 ≠ 0 := by
  rw [(equations_pole (-rotation) 1).2.1]
  intro h
  have := congrFun (congrFun h 1) 0
  simp [rotation] at this
  norm_num at this

/-- The linearisation is the linear part of the equations, which are quadratic in the fields. -/
theorem linearization_eq (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : OneJet 𝔸)
    (j : OneJet 𝔸 × OneJet 𝔸) (a b : Fin 4) :
    (jetEquations g c (A + j.1) (φ + j.2)).1 a b - (jetEquations g c (A - j.1) (φ - j.2)).1 a b =
        (2 : ℝ) • (jetLinearization g c A.1 φ.1 j).1 a b ∧
      (jetEquations g c (A + j.1) (φ + j.2)).2 - (jetEquations g c (A - j.1) (φ - j.2)).2 =
        (2 : ℝ) • (jetLinearization g c A.1 φ.1 j).2.1 := by
  constructor
  · simp only [jetEquations, jetLinearization, starTwo, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Pi.add_apply, Pi.sub_apply, mul_add, add_mul, mul_sub, sub_mul, smul_add,
      smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, two_smul]
    abel
  · simp only [jetEquations, jetLinearization, divergence, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Pi.add_apply, Pi.sub_apply, mul_add, add_mul, mul_sub, sub_mul, smul_add,
      smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, two_smul]
    abel

/-- **The gauge condition is the formal adjoint of `u ↦ (d_A u, [φ, u])`**: for a trace `τ` the
pairing of `(d_A u, [φ, u])` with `(a, ψ)` minus that of `u` with the condition, both for `−τ`,
is minus the divergence of `τ (u a_μ)`. -/
theorem linearization_adjoint (τ : 𝔸 →ₗ[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸) (u : 𝔸) (du : Fin 4 → 𝔸)
    (a ψ : OneJet 𝔸) :
    (-∑ μ, ∑ ν, g⁻¹ μ ν • (τ ((du μ + (A μ * u - u * A μ)) * a.1 ν) +
        τ ((φ μ * u - u * φ μ) * ψ.1 ν))) -
      -τ (u * (jetLinearization g c A φ (a, ψ)).2.2) =
      -((∑ ν, c ν * τ (u * a.1 ν)) +
        ∑ μ, ∑ ν, g⁻¹ μ ν * (τ (du μ * a.1 ν) + τ (u * a.2 μ ν))) := by
  have cyc : ∀ x y z : 𝔸, τ (x * y * z) = τ (y * (z * x)) := fun x y z => by
    rw [mul_assoc, hτ, mul_assoc]
  simp only [jetLinearization, divergence, mul_add, mul_neg, mul_sum, mul_smul_comm, map_neg, map_add,
    map_sum, map_smul, add_mul, sub_mul, mul_sub, map_sub, smul_eq_mul, cyc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc u]
  ring

/-- The gauge condition on `a = x⁰ X dx⁰` in flat space is `-X`. -/
theorem linearization_gauge_value (X : 𝔸) :
    (jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (0 : Fin 4 → 𝔸) 0
      ((0, fun μ ν => if μ = 0 ∧ ν = 0 then X else 0), 0)).2.2 = -X := by
  simp [jetLinearization, divergence, Matrix.one_apply, Fin.sum_univ_four]

/-- For a constant metric the coefficients of the divergence vanish. -/
theorem divCoeff_const (g : Matrix (Fin 4) (Fin 4) ℝ) (s : Set Coord) (x : Coord) :
    divCoeff (fun _ => g) s x = 0 := by
  funext ν
  simp [divCoeff]

/-- For the conformal metric `e^y |dx|²` the coefficient in the normal direction is `e^(-y)`. -/
theorem divCoeff_conformal (x : Coord) :
    divCoeff (fun z => Real.exp (z 3) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) Set.univ x 3 =
      Real.exp (-x 3) := by
  have hd : ∀ z : Coord, Real.sqrt (Real.exp (z 3) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      Real.exp (2 * z 3) := fun z => by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Real.exp_nat_mul,
      Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hi : ∀ z : Coord, (Real.exp (z 3) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ =
      Real.exp (-z 3) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun z => by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  have hder : ∀ v : Coord, fderiv ℝ (fun z : Coord => Real.exp (z 3)) x v =
      Real.exp (x 3) * v 3 := fun v => by
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) x).exp).fderiv
    rw [h]
    simp
  simp only [divCoeff, hd, hi, fderivWithin_univ, Fin.sum_univ_four]
  simp [← Real.exp_add, show ∀ r : ℝ, 2 * r + -r = r from fun r => by ring, hder]
  rw [← Real.exp_neg, ← Real.exp_add]
  ring_nf

end KapustinWitten.Sanity

end
