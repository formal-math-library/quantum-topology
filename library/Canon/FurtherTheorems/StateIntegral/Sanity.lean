/-
Tests of state integrals and of the q-difference equations of those of ideal triangulations.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Canon.Lemmas.FurtherTheorems.StateIntegral.Elimination
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightDatum
import Canon.Lemmas.FurtherTheorems.StateIntegral.ScaledPair
import Canon.Lemmas.FurtherTheorems.StateIntegral.SourceIntegrand
import Canon.Lemmas.FurtherTheorems.StateIntegral.TurnedHolomorphy
import Canon.FurtherTheorems.StateIntegral

/-!
# Tests: state integrals and their q-difference equations

* In one variable they are the integrals over `ℝ + i ε` of Garoufalidis, Gu and Mariño, where these
  converge.  For `0 < A < B` they exist for all parameters and are holomorphic in `τ = b²`, as is
  claimed there.
* They have the known values for `(A, B) = (1, 1)` and, for all integer parameters, for
  `(A, B) = (1, 2)`.
* The state integral of a triangulation is that of Dimofte and Garoufalidis, and its equations are
  those of the integrand under translations.
* For the figure-eight knot, in the triangulation of Dimofte and Garoufalidis, it is the
  one-dimensional integral for `(A, B) = (1, 2)`, and the q-difference equations are those of
  Garoufalidis, Gu and Mariño, with the basis `G⁰`, `G¹` of solutions, through which the state
  integral factorises.
-/

noncomputable section

open Complex MeasureTheory

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral.Sanity

open FigureEight (pair sourceDatum)

open FigureEightDescendant (gZero gOne)

section Integral

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {B : ι → ℕ} {l m : ι → ℂ} {b s s' : ℂ}

/-- A state integral has one value. -/
theorem value_unique (h : HasStateIntegral A B l m b s) (h' : HasStateIntegral A B l m b s') :
    s = s' := by
  obtain ⟨-, ⟨p, hp⟩, h⟩ := h
  exact (h p hp).symm.trans (h'.2.2 p hp)

/-- **It is symmetric** under `b ↦ 1/b`, which exchanges `λ` and `-μ`. -/
theorem hasStateIntegral_inv_iff :
    HasStateIntegral A B (-m) (-l) b⁻¹ s ↔ HasStateIntegral A B l m b s := by
  rcases eq_or_ne b 0 with rfl | hb₀
  · simp [HasStateIntegral]
  have hn : 0 < normSq b := normSq_pos.2 hb₀
  have hre : 0 < b⁻¹.re ↔ 0 < b.re := by rw [inv_re, div_pos_iff_of_pos_right hn]
  have him (δ : ℝ) : δ * |b⁻¹.im| < b⁻¹.re ↔ δ * |b.im| < b.re := by
    rw [inv_im, inv_re, abs_div, abs_neg, abs_of_pos hn, mul_div_assoc',
      div_lt_div_iff_of_pos_right hn]
  unfold HasStateIntegral
  rw [hre]
  refine and_congr_right fun hb => ?_
  have e (j : ι) : (-m) j * b⁻¹ - (-l) j / b⁻¹ = l j * b - m j / b := by
    rw [Pi.neg_apply, Pi.neg_apply, div_inv_eq_mul, div_eq_mul_inv]
    ring
  simp only [AndersenKashaev.faddeevPhiC_inv_of_re_pos hb, inv_inv, add_comm b⁻¹, e, him]

end Integral

section Unit

variable {A : ℝ} {B : ℕ} {b l m : ℂ}

/-- **The integral of Garoufalidis, Gu and Mariño** over `ℝ + i ε`, if it converges absolutely. -/
theorem hasStateIntegral_line {ε : ℝ} (hb : 0 < b.re) (hε : 0 < ε) (hε' : ε < (b + b⁻¹).re / 2)
    (h : Integrable fun t : ℝ => faddeevPhiC b (t + ε * I) ^ B *
      exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * (l * b - m / b) * (t + ε * I))) :
    HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b
      (∫ t : ℝ, faddeevPhiC b (t + ε * I) ^ B *
        exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * (l * b - m / b) * (t + ε * I))) :=
  Supplements.StateIntegral.hasStateIntegral_line hb hε hε' h

/-- **For `0 < A < B` it exists for all parameters and is holomorphic** in the plane of `τ = b²`
without `(-∞, 0]`. -/
theorem exists_holomorphic (hA : 0 < A) (hAB : A < B) (l m : ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F slitPlane ∧ ∀ b : ℂ, 0 < b.re →
      HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b
        (F (b ^ 2)) :=
  Supplements.StateIntegral.exists_differentiableOn_value hA hAB l m

/-- **Without parameters it exists only for `0 < A < B`.** -/
theorem exists_iff (hb : 0 < b.re) :
    (∃ s, HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => 0) (fun _ => 0) b
      s) ↔ 0 < A ∧ A < B :=
  Supplements.StateIntegral.exists_hasStateIntegral_unit_iff hb

/-- **With a diagonal quadratic form** it is the product of those in the single variables. -/
theorem hasStateIntegral_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℝ} {B : ι → ℕ}
    {l m s : ι → ℂ} (hb : 0 < b.re) (h : ∀ j, HasStateIntegral (fun _ _ : Unit => (A j : ℂ))
      (fun _ => B j) (fun _ => l j) (fun _ => m j) b (s j)) :
    HasStateIntegral (Matrix.diagonal fun j => (A j : ℂ)) B l m b (∏ j, s j) :=
  Supplements.StateIntegral.hasStateIntegral_diagonal hb h

end Unit

/-- **For `0 < A < B` and real `b`** it is the state integral of Garoufalidis and Kashaev. -/
theorem hasStateIntegral_value {A B : ℕ} (hA : 0 < A) (hAB : A < B) {b ε : ℝ} (hb : 0 < b)
    (hε : 0 < ε) (hε' : ε < (b + b⁻¹) / 2) :
    HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => 0) (fun _ => 0) b
      (StateIntegral.value A B b ε) :=
  StateIntegral.hasStateIntegral_value hA hAB hb hε hε'

variable {b : ℂ}

/-- **For `A = B = 1` it is a Fourier transform**, with the known value. -/
theorem hasStateIntegral_one_one {l m : ℂ} (hb : 0 < b.re)
    (h₁ : -((b + b⁻¹).re / 2) < (l * b - m / b).re) (h₂ : (l * b - m / b).re < 0) :
    HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 1) (fun _ => l) (fun _ => m) b
      (exp (-(π * I * ((l * b - m / b) ^ 2 + 1 / 4))) /
        faddeevPhiC b (-(I * (l * b - m / b + (b + b⁻¹) / 2)))) :=
  StateIntegral.hasStateIntegral_one_one hb h₁ h₂

/-- **The formula of Garoufalidis, Gu and Mariño** for `(A, B) = (1, 2)` and all integer
parameters. -/
theorem hasStateIntegral_one_two (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im) (k k' : ℤ) :
    HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b
      (I / 2 * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 + π * I * (b + b⁻¹) * (k * b - k' / b)) *
        (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
          b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k')) :=
  FigureEight.hasStateIntegral_one_two hb hb' k k'

section Dilogarithm

variable {Z : ℂ}

/-- **The quantum dilogarithm of a tetrahedron is the product of Dimofte and Garoufalidis** where
this converges, away from the poles: for `q = exp (2 π i b²)` and `p = exp (-2 π i / b²)` the
numerator is the product of the `1 - q^r exp (-Z)` for `r ≥ 1` and the denominator that of the
`1 - p^r exp (-Z / b²)` for `r ≥ 0`. -/
theorem tetrahedronDilog_mul_tprod (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im)
    (hZ : ∀ j k : ℕ, Z ≠ -(j * (2 * π * I * b ^ 2) + k * (2 * π * I))) :
    tetrahedronDilog b Z * ∏' r : ℕ, (1 - exp (-(2 * π * I) / b ^ 2) ^ r * exp (-Z / b ^ 2)) =
      ∏' r : ℕ, (1 - exp (2 * π * I * b ^ 2) ^ (r + 1) * exp (-Z)) := by
  have hb₀ : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine faddeevPhiC_mul_tprod hb hb' ?_ hZ
  field_simp
  ring

/-- **Its functional equation** for the translation by `ħ = 2 π i b²`, also for real `b`. -/
theorem tetrahedronDilog_add (hb : 0 < b.re)
    (hZ : ∀ j k : ℕ, Z ≠ -(j * (2 * π * I * b ^ 2) + k * (2 * π * I))) :
    tetrahedronDilog b (Z + 2 * π * I * b ^ 2) = (1 - exp (-Z)) * tetrahedronDilog b Z := by
  have hb₀ : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hx : I * (b + b⁻¹) / 2 - (Z + 2 * π * I * b ^ 2) / (2 * π * b) + I * b =
      I * (b + b⁻¹) / 2 - Z / (2 * π * b) := by
    field_simp
    ring
  have h := FurtherNotions.faddeevPhiC_add hb (fun m n e => hZ (m + 1) n ?_) (fun m n e => hZ m n ?_)
    (x := I * (b + b⁻¹) / 2 - (Z + 2 * π * I * b ^ 2) / (2 * π * b))
  · rw [tetrahedronDilog, ← h, hx, tetrahedronDilog, ← exp_add]
    congr 3
    rw [FurtherNotions.dilogPole]
    field_simp
    ring
  · rw [FurtherNotions.dilogPole] at e
    field_simp at e
    push_cast
    linear_combination -e
  · rw [hx, FurtherNotions.dilogPole] at e
    field_simp at e
    linear_combination -e

/-- It is symmetric under `b ↦ 1/b`, `Z ↦ Z / b²`. -/
theorem tetrahedronDilog_inv (hb : 0 < b.re) :
    tetrahedronDilog b⁻¹ (Z / b ^ 2) = tetrahedronDilog b Z := by
  have hb₀ : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  rw [tetrahedronDilog, AndersenKashaev.faddeevPhiC_inv_of_re_pos hb, tetrahedronDilog, inv_inv]
  congr 1
  field_simp
  ring

/-- For imaginary `b` it has the default `1`. -/
theorem tetrahedronDilog_default (hb : b.re = 0) : tetrahedronDilog b Z = 1 := by
  simp [tetrahedronDilog, faddeevPhiC, hb]

end Dilogarithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- **The exponential factor is that of Dimofte and Garoufalidis**, with the factor
`exp (- l · Z + m · Z / b²)` of the integer parameters. -/
theorem source_exponent (hB : D.B.det ≠ 0) (hb : b ≠ 0) : ∃ C : ℂ, C ≠ 0 ∧
    ∀ (l m : ι → ℤ) (x : ι → ℂ),
      let ħ : ℂ := 2 * π * I * b ^ 2
      let Z : ι → ℂ := fun j => π * I + ħ / 2 - 2 * π * b * x j
      let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
      exp (((Z ⬝ᵥ D.quadraticMatrix *ᵥ Z) / 2 - (π * I + ħ / 2) *
        (Z ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ))) / ħ +
          ∑ j, (m j / b ^ 2 - l j) * Z j) * exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) =
        C * exp (-(π * I * (x ⬝ᵥ D.quadraticMatrix *ᵥ x)) +
          2 * π * ∑ j, ((l j + w j / 2) * b - (m j - w j / 2) / b) * x j) := by
  obtain ⟨C, hC, h⟩ := exists_exp_source_eq D hB hb
  refine ⟨C, hC, fun l m x => ?_⟩
  intro ħ Z w
  rw [h, exponent, mul_assoc, ← exp_add, sub_add_cancel]
  rfl

/-- The source's datum of the figure-eight knot has its matrices. -/
theorem hasMatrices_sourceDatum : FigureEight.HasMatrices sourceDatum :=
  ⟨rfl, rfl, rfl⟩

/-- **The state integral of the figure-eight knot** with the parameters `l = (k, 0)`, `m = (k', 0)`
is a constant times that of Garoufalidis, Gu and Mariño for `(A, B) = (1, 2)` and `k`, `k'`.  It
converges only where the real part of `k b - k' / b` is small. -/
theorem hasStateIntegral_sourceDatum_iff {k k' : ℤ} {s : ℂ} :
    let D := sourceDatum
    let w : Bool → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
    HasStateIntegral D.quadraticMatrix 1 (fun j => pair k 0 j + w j / 2)
        (fun j => pair k' 0 j - w j / 2) b
        (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) * s) ↔
      |(k * b - k' / b).re| < (b + b⁻¹).re / 2 ∧
        HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b s :=
  (FigureEight.hasStateIntegral_datum_iff hasMatrices_sourceDatum).trans
    FigureEight.hasStateIntegral_pair_iff

/-- **The equations are those of the integrand**, divided by `(-1)^(l - m) q^(l / 2) q̃^(m / 2)`:
for every combination `u` of the gluing equations it satisfies the equation up to a translation of
the variables by `- i b u B`. -/
theorem shiftOperator_integrand (hB : D.B.det ≠ 0) (hb : 0 < b.re) (him : 0 < b.im) {x : ι → ℂ}
    (hx : ∀ j, ∀ n k : ℤ, x j ≠ I * ((n + 1 / 2) * b + (k + 1 / 2) * b⁻¹)) (u l m : ι → ℤ) :
    let q := exp (2 * π * I * b ^ 2)
    let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
    let f (x : ι → ℂ) (l : ι → ℤ) : ℂ := (∏ j, faddeevPhiC b (x j)) *
      exp (-(π * I * (x ⬝ᵥ D.quadraticMatrix *ᵥ x)) +
        2 * π * ∑ j, ((l j + w j / 2) * b - (m j - w j / 2) / b) * x j) /
          exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b))
    shiftOperator (shiftFactors q (u ᵥ* D.B)) (f x) l =
      (-1) ^ (u ⬝ᵥ D.ν) * q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
        shiftOperator (shiftFactors q (-(u ᵥ* D.B)))
          (f (x - fun j => ((u ᵥ* D.B) j : ℤ) * b * I)) (l + u ᵥ* D.A) := by
  have := StateIntegral.shiftOperator_integrand D hB hb him hx u l m
  have e (x : ι → ℂ) (l : ι → ℤ) : exp (exponent D b l m x) * ∏ j, faddeevPhiC b (x j) =
      (∏ j, faddeevPhiC b (x j)) * exp (-(π * I * (x ⬝ᵥ D.quadraticMatrix *ᵥ x)) +
        2 * π * ∑ j, ((l j + parameterShift D j / 2) * b - (m j - parameterShift D j / 2) / b) *
          x j) / exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) := by
    rw [exponent, exp_sub, mul_comm, mul_div_assoc]
  simp only [e] at this
  exact this

/-- The exponent in the equations is an integer. -/
theorem exists_exponent (u : ι → ℤ) : ∃ e : ℤ, 2 * e = u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) :=
  (D.two_dvd_exponent u).imp fun _ h => h.symm

section Solutions

variable {K : Type*} [Field K] {q : K}

/-- The polynomials in the shifts act as expected. -/
theorem shiftOperator_example (c : K) (y : (Bool → ℤ) → K) (l : Bool → ℤ) :
    shiftOperator ((1 - MvPolynomial.C c * MvPolynomial.X false) * MvPolynomial.X true) y l =
      y (l + Pi.single true 1) - c * y (l + Pi.single false 1 + Pi.single true 1) := by
  rw [shiftOperator_mul, Module.End.mul_apply, shiftOperator_one_sub, shiftOperator_X,
    shiftOperator_X]

/-- **The equations with translated quantum dilogarithms.**  The solutions are the values at `p = 0`
of the functions `y l p` that behave like the state integral with `ψ (Z + p ħ)` in place of
`ψ (Z)`. -/
theorem mem_solutions_iff_existsUnique (hB : D.B.det ≠ 0) (hq : q ≠ 0) {f : (ι → ℤ) → K} :
    f ∈ solutions D q ↔ ∃! y : (ι → ℤ) → (ι → ℤ) → K,
      (∀ l p j, y l (p + Pi.single j 1) = y l p - q ^ (-p j) * y (l + Pi.single j 1) p) ∧
      (∀ u l p : ι → ℤ, y l (p + u ᵥ* D.B) = (-1) ^ (u ⬝ᵥ D.ν) *
        q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
          y (l + u ᵥ* D.A) p) ∧
      ∀ l, y l 0 = f l :=
  StateIntegral.mem_solutions_iff_existsUnique hB hq

/-- The solutions for the figure-eight knot satisfy the equation of Garoufalidis, Gu and Mariño. -/
theorem recurrence (hq : q ≠ 0) {y : (Bool → ℤ) → K}
    (hy : y ∈ solutions sourceDatum q) (m : ℤ) :
    y (pair (m + 1) 0) - (2 - q ^ m) * y (pair m 0) + y (pair (m - 1) 0) = 0 :=
  FigureEight.recurrence hasMatrices_sourceDatum hq hy m

/-- **They are the solutions of that equation**: each of these is the restriction of exactly one. -/
theorem existsUnique_solution (hq : q ≠ 0) {f : ℤ → K}
    (hf : ∀ m, f (m + 1) - (2 - q ^ m) * f m + f (m - 1) = 0) :
    ∃! y, y ∈ solutions sourceDatum q ∧ ∀ m, y (pair m 0) = f m := by
  obtain ⟨y, hy, h⟩ := FigureEight.exists_solution hasMatrices_sourceDatum hq hf
  refine ⟨y, ⟨hy, h⟩, fun y' ⟨hy', h'⟩ => sub_eq_zero.1 ?_⟩
  exact FigureEight.eq_zero_of_line hasMatrices_sourceDatum hq (sub_mem hy' hy) fun m => by
    rw [Pi.sub_apply, h, h', sub_self]

/-- They form a space of dimension two. -/
theorem finrank_solutions (hq : q ≠ 0) : Module.finrank K (solutions sourceDatum q) = 2 :=
  FigureEight.finrank_solutions hasMatrices_sourceDatum hq

/-- A non-zero constant is no solution. -/
theorem const_notMem_solutions (hq : q ≠ 0) {c : K} (hc : c ≠ 0) :
    (fun _ => c) ∉ solutions sourceDatum q := fun h => by
  have := recurrence hq h 0
  rw [zpow_zero] at this
  exact hc (by linear_combination this)

end Solutions

/-- **The series `G⁰` and `G¹`** of Garoufalidis, Gu and Mariño are a basis of the solutions. -/
theorem exists_basis {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    ∃ W : Module.Basis (Fin 2) ℂ (solutions sourceDatum q),
      (∀ m, (W 0).1 (pair m 0) = gZero q m) ∧
        ∀ m, (W 1).1 (pair m 0) = gOne q m := by
  obtain ⟨y, hy, h⟩ := FigureEight.exists_solution hasMatrices_sourceDatum hq
    (FigureEightDescendant.recurrence hq hq')
  obtain ⟨y', hy', h'⟩ := FigureEight.exists_solution hasMatrices_sourceDatum hq
    (FigureEightDescendant.recurrence_gOne hq hq')
  have hli : LinearIndependent ℂ ![(⟨y, hy⟩ : solutions sourceDatum q), ⟨y', hy'⟩] := by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    have e (m : ℤ) : s * gZero q m + t * gOne q m = 0 := by
      rw [← h, ← h']
      exact congrArg (fun y : solutions sourceDatum q => y.1 (pair m 0)) e
    have hC := FigureEightDescendant.casoratian hq hq' 0
    have h0 := e 0
    have h1 := e (0 + 1)
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right (two_ne_zero' ℂ) <;> rw [← hC]
    · linear_combination gOne q (0 + 1) * h0 - gOne q 0 * h1
    · linear_combination gZero q 0 * h1 - gZero q (0 + 1) * h0
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_solutions hq]), ?_, ?_⟩
  · simpa using h
  · simpa using h'

/-- **The state integral of the figure-eight knot factorises** through `G⁰` and `G¹`: these series
are the two fundamental solutions, both in `q` and in `q̃`. -/
theorem exists_isFundamentalPair :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      IsFundamentalPair sourceDatum W W' ∧
        ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ (k : ℤ) (i : Fin 2),
          HasSum (fun n : ℤ => (W i (pair k 0)).coeff n * q ^ n) (![gZero q k, gOne q k] i) ∧
          HasSum (fun n : ℤ => (W' i (pair (-k) 0)).coeff n * q ^ n)
            (![gZero q k, gOne q k] i) :=
  FigureEight.exists_isFundamentalPair hasMatrices_sourceDatum

/-- **The factorisation restricts the fundamental solutions**: multiplied by `1 - 2 q`, those of the
figure-eight knot are still a basis of the solutions, but the state integral does not factorise
through them. -/
theorem exists_not_isFundamentalPair_smul :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      IsFundamentalPair sourceDatum W W' ∧ ¬ IsFundamentalPair sourceDatum
        ((1 - 2 * HahnSeries.single 1 1 : LaurentSeries ℂ) • W) W' :=
  FigureEight.exists_not_isFundamentalPair_smul hasMatrices_sourceDatum

/-- Two fundamental solutions for the figure-eight knot have two members each. -/
theorem IsFundamentalPair.card_eq_two {r : ℕ}
    {W W' : Fin r → (Bool → ℤ) → LaurentSeries ℂ}
    (h : IsFundamentalPair sourceDatum W W') : r = 2 := by
  have := finrank_span_eq_card h.2.1.1
  rw [h.2.1.2, finrank_solutions (by simp), Fintype.card_fin] at this
  exact this.symm

end FurtherTheorems.StateIntegral.Sanity

end
