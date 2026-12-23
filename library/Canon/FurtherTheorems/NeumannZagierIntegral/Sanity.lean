/-
Tests of the state integrals with integer parameters and of their linear q-difference equations.
-/
import Canon.Lemmas.AndersenKashaev.VolumeLimit
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightPair
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightStokes
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightValue
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.StrictAngles
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Symmetry
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightShapes
import Canon.Lemmas.StateIntegral.FigureEightValue
import Canon.FurtherTheorems.NeumannZagierIntegral

/-!
# Tests: state integrals and their linear q-difference equations

The example is the figure-eight knot, in the triangulation of Dimofte and Garoufalidis.

* The state integral converges, as there is a strict angle structure.
* The state integral is that of Andersen and Kashaev, up to a power of `b`.  Volume and torsion give
  its size for small `b`.  With parameters it is that of Garoufalidis, Gu and Mariño.
* Its linear q-difference equations follow from two of first order.  On a line of parameters they
  are the equation of Garoufalidis, Gu and Mariño, with the solutions `G⁰` and `G¹`.
* The state integral factorises through `G⁰` and `G¹`.
* The notions agree with those made of the integrand and of explicit equations.
-/

noncomputable section

open Complex Filter Topology

open scoped Matrix Real

namespace FurtherTheorems.NeumannZagierIntegral.Sanity

open StateIntegral.FigureEight (pair sourceDatum)

open FigureEightDescendant (gZero gOne)

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}

/-- The state integral has one value. -/
theorem value_unique {s s' : ℂ} (h : HasStateIntegral D b l m s)
    (h' : HasStateIntegral D b l m s') : s = s' := by
  obtain ⟨-, -, ⟨θ, hθ⟩, h⟩ := h
  exact (h θ hθ).symm.trans (h'.2.2.2 θ hθ)

/-- **The state integral divided by a factor that is not zero** is an integral of a product of
Faddeev's functions, one for each tetrahedron, with the quadratic form `B⁻¹ A`. -/
theorem HasStateIntegral.datum {s : ℂ} (h : HasStateIntegral D b l m s) :
    let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
    let c : ℂ := prefactor D b *
      ((2 * π) ^ Fintype.card ι * StateIntegral.gaussianFactor D b l m fun _ => π * I * (1 + b ^ 2))
    c ≠ 0 ∧ StateIntegral.HasStateIntegral D.quadraticMatrix 1 (fun j => l j + w j / 2)
      (fun j => m j - w j / 2) b (s / c) := by
  have hb := h.1
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨mul_ne_zero (prefactor_ne_zero hb₀ h.2.1)
    (mul_ne_zero (by simp [hπ]) (exp_ne_zero _)), ?_⟩
  rw [← div_div]
  exact (NeumannZagierIntegral.hasStateIntegral_iff.1 h).hasStateIntegral

/-- **The symmetry of the state integral** under `b ↦ b⁻¹`, which exchanges `l` and `-m`. -/
theorem hasStateIntegral_inv {s : ℂ} (h : HasStateIntegral D b l m s) :
    HasStateIntegral D b⁻¹ (-m) (-l) (b ^ 6 * s) :=
  h.inv

/-- **A strict angle structure makes the state integral converge**, for every `b` with positive real
part. -/
theorem exists_hasStateIntegral (hB : D.B.det ≠ 0) {θ θ'' : ι → ℝ}
    (hθ : ∀ j, 0 < θ j ∧ 0 < θ'' j ∧ θ j + θ'' j < π)
    (h : ∀ i, ∑ j, (D.A i j * θ j + D.B i j * θ'' j) = π * D.ν i) (hb : 0 < b.re) :
    ∃ s, HasStateIntegral D b 0 0 s :=
  exists_hasStateIntegral_zero hB hθ h hb

/-- By this symmetry the state integral factorises as soon as it is bilinear in one of the two
half-planes. -/
theorem factorizesThrough_iff {r : ℕ} {W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ} :
    (FactorizesThrough D W W' ↔ IsBilinear D 1 W W') ∧
      (FactorizesThrough D W W' ↔ IsBilinear D (-1) W' W) :=
  ⟨⟨And.left, fun h => ⟨h, h.symm⟩⟩, ⟨And.right, fun h => ⟨h.symm, h⟩⟩⟩

/-- If the state integral never converges, every equation holds for it. -/
theorem solutions_eq_bot (h : ∀ (b : ℂ) (l m : ι → ℤ) (s : ℂ), ¬ HasStateIntegral D b l m s)
    {K : Type*} [Field K] [Algebra ℂ K] (q : K) : solutions D q = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun y hy => funext fun l => by
    simpa using hy 1 1 0 0 0 (fun _ b l m v _ hv => (h b _ m _ (hv 0)).elim) l

end General

/-- The angles `π / 3` are a strict angle structure for the figure-eight knot, so its state integral
converges for every `b` with positive real part. -/
theorem exists_hasStateIntegral_sourceDatum {b : ℂ} (hb : 0 < b.re) :
    ∃ s, HasStateIntegral sourceDatum b 0 0 s := by
  have hπ := Real.pi_pos
  refine exists_hasStateIntegral (by decide) (θ := fun _ => π / 3) (θ'' := fun _ => π / 3)
    (fun j => ⟨by positivity, by positivity, by linarith⟩) (fun i => ?_) hb
  cases i <;> simp <;> ring

/-- **The state integral of the figure-eight knot** is that of Andersen and Kashaev, divided by
`-b³`. -/
theorem hasStateIntegral_sourceDatum {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) :
    HasStateIntegral sourceDatum b 0 0 (-(StateIntegral.dilogRatioIntegral b ε / b ^ 3)) := by
  convert FigureEight.hasStateIntegral_zero hb hε hε' using 1
  rw [StateIntegral.dilogRatioIntegral_eq hb hε hε']
  ring

/-- **The formula of Garoufalidis, Gu and Mariño** for complex `b` and the parameters `l = (k, 0)`,
`m = (k', 0)`, up to a power of `b`, wherever the integral converges. -/
theorem hasStateIntegral_pair {b : ℂ} (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im) {k k' : ℤ}
    (h : |(k * b - k' / b).re| < ((b + b⁻¹) / 2).re) :
    HasStateIntegral sourceDatum b (pair k 0) (pair k' 0)
      (I / b ^ 3 *
        (b / 2 * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k' -
          b⁻¹ / 2 * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k')) :=
  FigureEight.hasStateIntegral_pair hb hb' h

/-- **The one-dimensional integral of Garoufalidis, Gu and Mariño** for `A = 1`, `B = 2` and the
parameters `k`, `k'`.  It is `(-1) ^ (k - k') q ^ (k / 2) q̃ ^ (k' / 2)` times the state integral
with `l = (k, 0)` and `m = (k', 0)`, times a factor that does not depend on `k` and `k'`. -/
theorem HasStateIntegral.one_two {b s : ℂ} {k k' : ℤ}
    (h : HasStateIntegral sourceDatum b (pair k 0) (pair k' 0) s) :
    StateIntegral.HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b
      (-(b ^ 3 * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) *
        ((-1) ^ (k - k') * exp (π * I * b ^ 2 * k) * exp (-(π * I) / b ^ 2 * k')) * s) := by
  have hb := h.1
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine (StateIntegral.FigureEight.hasStateIntegral_pair_iff.1 ?_).2
  convert StateIntegral.FigureEight.hasStateIntegral_of_hasShapeIntegral ⟨rfl, rfl, rfl⟩
    (NeumannZagierIntegral.hasStateIntegral_iff.1 h) using 1
  have e : exp (π * I * (b + b⁻¹) * ∑ j, (pair k 0 j * b - pair k' 0 j / b)) =
      exp (π * I) * (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) *
        exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * ((-1) ^ (k - k') * exp (π * I * b ^ 2 * k) *
          exp (-(π * I) / b ^ 2 * k')) * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹ - 1) / 4)) := by
    rw [← exp_pi_mul_I, ← exp_int_mul]
    simp only [← exp_add, Fintype.sum_bool, StateIntegral.FigureEight.pair_false,
      StateIntegral.FigureEight.pair_true, Int.cast_zero, zero_mul, zero_div, sub_zero, zero_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [FigureEight.prefactor_sourceDatum hb₀, e, exp_pi_mul_I]
  have := exp_ne_zero (π * I * (b ^ 2 + (b ^ 2)⁻¹ - 1) / 4)
  field_simp

/-- At `b = 1` the state integral is not zero for `l = m = 0`, and for `l = (1, 0)`, `m = 0` it
diverges at all strict angle structures. -/
theorem hasStateIntegral_one (s : ℂ) : (HasStateIntegral sourceDatum 1 0 0 s → s ≠ 0) ∧
    ¬ HasStateIntegral sourceDatum 1 (pair 1 0) 0 s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, h₁⟩ := StateIntegral.dilogRatioIntegral_one_pos _ one_half_pos one_half_lt_one
    have h₂ := hasStateIntegral_sourceDatum one_pos one_half_pos (by norm_num)
    rw [ofReal_one, h₁] at h₂
    simp [value_unique h h₂, hr.ne']
  · obtain ⟨-, -, ⟨θ, hθ, hi⟩, -⟩ := h
    obtain ⟨h₁, h₂⟩ := StateIntegral.FigureEight.integrable_strictAngles_iff (b := 1)
      ⟨rfl, rfl, rfl⟩ one_pos hθ
    have h₃ := (h₂.1 hi false).2
    norm_num [StateIntegral.FigureEight.frequency, AndersenKashaev.width] at h₁ h₃
    exact h₁.2.1.asymm h₃

/-- **The state integral for small `b`** is asymptotic to `exp (- V / (2 π b²))` divided by
`-√(√3) b³`, for the volume `V` of the complement.  This is the first order of the series of
Dimofte and Garoufalidis, with the power `ħ ^ (-3 / 2)` and the torsion `√(-3) / 2`. -/
theorem tendsto_stateIntegral {s : ℝ → ℂ}
    (hs : ∀ b : ℝ, 0 < b → HasStateIntegral sourceDatum b 0 0 (s b)) :
    Tendsto (fun b : ℝ => s b * b ^ 3 /
      (Real.exp (-(Hyperbolic.figureEightVolume 0 / (2 * π)) / b ^ 2) : ℝ)) (𝓝[>] 0)
        (𝓝 (-(√(1 / √3) : ℝ))) := by
  refine AndersenKashaev.tendsto_dilogRatioIntegral.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb : 0 < b := hb
  have hε := AndersenKashaev.saddleHeight_mem hb
  rw [value_unique (hs b hb) (hasStateIntegral_sourceDatum hb hε.1 hε.2)]
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  field_simp

section Solutions

variable {K : Type*} [Field K] [Algebra ℂ K] {q : K}

/-- **All linear q-difference equations** of the state integral of the figure-eight knot follow from
two of first order. -/
theorem mem_solutions_iff (hq : q ≠ 0) {y : (Bool → ℤ) → K} : y ∈ solutions sourceDatum q ↔
    (∀ a b, y (pair a b) - y (pair (a + 1) b) = -q ^ (a + 1) * y (pair (a + 1) (b + 1))) ∧
      ∀ a b, y (pair a b) - y (pair a (b + 1)) = -q ^ (b + 1) * y (pair (a + 1) (b + 1)) :=
  FigureEight.mem_solutions_iff ⟨rfl, rfl, rfl⟩ hq

/-- The solutions satisfy the equation of Garoufalidis, Gu and Mariño. -/
theorem recurrence (hq : q ≠ 0) {y : (Bool → ℤ) → K} (hy : y ∈ solutions sourceDatum q) (k : ℤ) :
    y (pair (k + 1) 0) - (2 - q ^ k) * y (pair k 0) + y (pair (k - 1) 0) = 0 := by
  obtain ⟨h, h'⟩ := (mem_solutions_iff hq).1 hy
  have h₁ := h (k - 1) 0
  have h₂ := h k 0
  have h₃ := h' k 0
  rw [zero_add] at h₁ h₂ h₃
  rw [sub_add_cancel] at h₁
  rw [zpow_add_one₀ hq] at h₂
  rw [zpow_one] at h₃
  linear_combination h₁ - h₂ + q ^ k * h₃

/-- **The explicit equations** have the same solutions. -/
theorem solutions_eq (hq : q ≠ 0) :
    StateIntegral.solutions sourceDatum q = solutions sourceDatum q :=
  FigureEight.solutions_eq ⟨rfl, rfl, rfl⟩ hq

/-- The solutions form a space of dimension two. -/
theorem finrank_solutions (hq : q ≠ 0) : Module.finrank K (solutions sourceDatum q) = 2 := by
  rw [← solutions_eq hq]
  exact StateIntegral.FigureEight.finrank_solutions ⟨rfl, rfl, rfl⟩ hq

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
      (∀ k, (W 0).1 (pair k 0) = gZero q k) ∧ ∀ k, (W 1).1 (pair k 0) = gOne q k := by
  have hs {f : ℤ → ℂ} (hf : ∀ k, f (k + 1) - (2 - q ^ k) * f k + f (k - 1) = 0) :
      ∃ y : solutions sourceDatum q, ∀ k, y.1 (pair k 0) = f k := by
    obtain ⟨y, hy, h⟩ := StateIntegral.FigureEight.exists_solution (D := sourceDatum)
      ⟨rfl, rfl, rfl⟩ hq hf
    exact ⟨⟨y, (solutions_eq hq).le hy⟩, h⟩
  obtain ⟨y, hy⟩ := hs (FigureEightDescendant.recurrence hq hq')
  obtain ⟨y', hy'⟩ := hs (FigureEightDescendant.recurrence_gOne hq hq')
  have hli : LinearIndependent ℂ ![y, y'] := by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    have e (k : ℤ) : s * gZero q k + t * gOne q k = 0 := by
      rw [← hy, ← hy']
      exact congrArg (fun y : solutions sourceDatum q => y.1 (pair k 0)) e
    have hC := FigureEightDescendant.casoratian hq hq' 0
    have h0 := e 0
    have h1 := e (0 + 1)
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right (two_ne_zero' ℂ) <;> rw [← hC]
    · linear_combination gOne q (0 + 1) * h0 - gOne q 0 * h1
    · linear_combination gZero q 0 * h1 - gZero q (0 + 1) * h0
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_solutions hq]),
    by simpa using hy, by simpa using hy'⟩

/-- **The series `G⁰` and `G¹` are fundamental solutions** for the figure-eight knot, both in `q`
and in `q⁻¹`, and the state integral factorises through them. -/
theorem exists_isFundamentalPair :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      IsFundamentalPair sourceDatum W W' ∧ FactorizesThrough sourceDatum W W' ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ (k : ℤ) (i : Fin 2),
        HasSum (fun n : ℤ => (W i (pair k 0)).coeff n * q ^ n) (![gZero q k, gOne q k] i) ∧
        HasSum (fun n : ℤ => (W' i (pair (-k) 0)).coeff n * q ^ n) (![gZero q k, gOne q k] i) :=
  FigureEight.exists_isFundamentalPair ⟨rfl, rfl, rfl⟩

/-- **The factorisation restricts the fundamental solutions**: multiplied by `1 - 2 q`, those of the
figure-eight knot are still fundamental solutions, but the state integral does not factorise through
them. -/
theorem exists_not_factorizesThrough_smul :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      let c : LaurentSeries ℂ := 1 - 2 * HahnSeries.single 1 1
      (IsFundamentalPair sourceDatum W W' ∧ FactorizesThrough sourceDatum W W') ∧
        IsFundamentalPair sourceDatum (c • W) W' ∧ ¬ FactorizesThrough sourceDatum (c • W) W' :=
  FigureEight.exists_not_factorizesThrough_smul ⟨rfl, rfl, rfl⟩

open StateIntegral.FigureEight (fundamentalMatrix) in
/-- **The Stokes matrices of the figure-eight knot**, as Garoufalidis, Gu and Mariño give them, are
bilinear in the values of the two fundamental solutions at `-1` and `0`, and they are the only
matrices of this form with their constant terms `(1 3; 0 1)` and `(1 0; -3 1)`. -/
theorem exists_stokesMatrices :
    let c (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map HahnSeries.C
    let p (M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let w : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := fundamentalMatrix (-1)
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ) (A A' : Matrix (Fin 2) (Fin 2) ℂ)
      (Splus Sminus : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)),
      let U : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := .of fun i j => W j (pair (![-1, 0] i) 0)
      let U' : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := .of fun i j => W' j (pair (![-1, 0] i) 0)
      (IsFundamentalPair sourceDatum W W' ∧ FactorizesThrough sourceDatum W W') ∧
        p Splus = c !![0, 1; 1, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![0, -1; 1, 2] ∧
        p Sminus = c !![-1, -1; 0, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![1, 0; -2, 1] ∧
        ∀ P M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), P = Splus ∧ M = Sminus ↔
          (∃ C C' : Matrix (Fin 2) (Fin 2) ℂ, p P = c A * U' * c C * (c A * U)ᵀ ∧
            p M = c A' * U * c C' * (c A' * U')ᵀ) ∧
            P.map PowerSeries.constantCoeff = !![1, 3; 0, 1] ∧
            M.map PowerSeries.constantCoeff = !![1, 0; -3, 1] :=
  FigureEight.exists_stokesMatrices ⟨rfl, rfl, rfl⟩

/-- Two fundamental solutions for the figure-eight knot have two members each. -/
theorem IsFundamentalPair.card_eq_two {r : ℕ} {W W' : Fin r → (Bool → ℤ) → LaurentSeries ℂ}
    (h : IsFundamentalPair sourceDatum W W') : r = 2 := by
  have := finrank_span_eq_card h.1.1
  rw [h.1.2, finrank_solutions (by simp), Fintype.card_fin] at this
  exact this.symm

/-- **The two fundamental solutions cannot be exchanged**: no solution at `q⁻¹` but zero is one at
`q`. -/
theorem IsFundamentalPair.not_symm {r : ℕ} {W W' : Fin r → (Bool → ℤ) → LaurentSeries ℂ}
    (h : IsFundamentalPair sourceDatum W W') : ¬ IsFundamentalPair sourceDatum W' W := fun h' => by
  obtain rfl := IsFundamentalPair.card_eq_two h
  have hq : (HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  have h₁ := ((mem_solutions_iff hq).1 (h.1.2.le (Submodule.subset_span ⟨0, rfl⟩))).1
  have h₂ := ((mem_solutions_iff (inv_ne_zero hq)).1 (h'.2.2.le (Submodule.subset_span ⟨0, rfl⟩))).1
  have key (a b : ℤ) (ha : a ≠ 0) : W 0 (pair a b) = 0 := by
    have e := (h₁ (a - 1) (b - 1)).symm.trans (h₂ (a - 1) (b - 1))
    rw [sub_add_cancel, sub_add_cancel, inv_zpow', ← RatFunc.single_zpow,
      ← RatFunc.single_zpow] at e
    refine (mul_eq_mul_right_iff.1 e).resolve_left fun e => ?_
    have := congrArg (HahnSeries.coeff · a) (neg_injective e)
    simp [show a ≠ -a by lia] at this
  refine h.1.1.ne_zero 0 (funext fun l => ?_)
  rw [← StateIntegral.FigureEight.pair_eta l, Pi.zero_apply]
  by_cases hl : l false = 0
  · have e := h₁ 0 (l true)
    rwa [key (0 + 1) _ (by decide), key (0 + 1) _ (by decide), mul_zero, sub_zero, ← hl] at e
  · exact key _ _ hl

/-- **Fundamental solutions of the explicit equations** are fundamental solutions, and the state
integral over the shapes factorises through them too. -/
theorem isFundamentalPair_and_factorizesThrough {r : ℕ}
    {W W' : Fin r → (Bool → ℤ) → LaurentSeries ℂ}
    (h : StateIntegral.IsFundamentalPair sourceDatum W W') :
    IsFundamentalPair sourceDatum W W' ∧ FactorizesThrough sourceDatum W W' :=
  FigureEight.isFundamentalPair_and_factorizesThrough ⟨rfl, rfl, rfl⟩ h

end FurtherTheorems.NeumannZagierIntegral.Sanity

end
