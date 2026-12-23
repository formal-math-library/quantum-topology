/-
Tests of the state integral of a Neumann–Zagier datum and of its linear q-difference equations.
-/
import Canon.KnotResurgence.StateIntegral
import Canon.Lemmas.AndersenKashaev.VolumeLimit
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightFundamentalPair
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightPlane
import Canon.Lemmas.Supplements.KnotResurgence.StateIntegralEquations
import Canon.Lemmas.KnotResurgence.StateIntegral.Inversion
import Canon.Lemmas.KnotResurgence.StateIntegral.ShapeForm
import Canon.Lemmas.KnotResurgence.StateIntegral.StrictAngles
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.FigureEightPair
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightDatum
import Canon.Lemmas.FurtherTheorems.StateIntegral.TurnedHolomorphy
import Canon.Lemmas.StateIntegral.FigureEightValue

/-!
# Tests: the state integral of a triangulation and its linear q-difference equations

The example is the figure-eight knot, in the triangulation of Dimofte and Garoufalidis.

* The state integral converges if there is a strict angle structure, and it has a symmetry under
  `b ↦ 1 / b`.  Where the integral of Dimofte and Garoufalidis converges, it is its value.
* For the figure-eight knot all parameters have a value.  Without parameters it is that of Andersen
  and Kashaev, up to a factor of absolute value `1`, and volume and torsion give its size for small
  `b`.  On a line of parameters it is the one-dimensional integral of Garoufalidis, Gu and Mariño.
* On a line of parameters all its linear q-difference equations follow from one, whose solutions are
  spanned by `G⁰` and `G¹`.
* The state integral factorises through these solutions and through no other multiples of them.  The
  Stokes matrices are bilinear in any two fundamental solutions.
-/

noncomputable section

open Complex Filter Function.Periodic Topology

open scoped LaurentPolynomial Matrix Real

namespace NeumannZagierDatum.StateIntegral

open FigureEightDescendant (gOne gZero)

open Supplements (HasLaurentValue extend)

open Supplements.StateIntegral (IsContinued isContinued_const_iff)

open Supplements.FigureEight (descendant eq_of_recursion exists_recursion
  factorizesThrough_descendant factorizesThrough_smul_iff hasLaurentValue_descendant
  isFundamentalPair_descendant mem_products)

open FurtherTheorems.NeumannZagierIntegral.FigureEight (isFundamentalPair_and_factorizesThrough)

open FurtherTheorems.StateIntegral.FigureEight (exists_eq_integral_lineIntegrand frequency
  fundamentalMatrix hasStateIntegral_datum_iff pair sourceDatum)

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}

/-- The state integral has one value. -/
theorem value_unique {s s' : ℂ} (h : D.HasStateIntegral b l m s)
    (h' : D.HasStateIntegral b l m s') : s = s' :=
  IsContinued.unique h.2 h'.2

/-- **For `l = m = 0`** it is the integral itself, without a continuation. -/
theorem hasStateIntegral_zero_iff {s : ℂ} :
    let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
    D.HasStateIntegral b 0 0 s ↔ D.B.det ≠ 0 ∧ FurtherTheorems.StateIntegral.HasStateIntegral
      D.quadraticMatrix 1 (fun j => w j / 2) (fun j => -(w j / 2)) b s := by
  refine and_congr_right fun _ => Iff.trans ?_ isContinued_const_iff
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, zero_sub, Pi.smul_apply, smul_eq_mul,
    ← div_eq_inv_mul]
  rfl

/-- **The symmetry of the state integral** under `b ↦ 1 / b`, which exchanges `l` and `-m`. -/
theorem hasStateIntegral_inv {s : ℂ} (h : D.HasStateIntegral b l m s) :
    D.HasStateIntegral b⁻¹ (-m) (-l) s :=
  h.inv

/-- **A strict angle structure makes the state integral converge**, for every `b` with positive real
part, for `l = m = 0` and all other parameters for which `2 π Re (lⱼ b - mⱼ / b)` lies between
`-Q θ''ⱼ` and `Q θ'ⱼ`, where `Q = Re (b + b⁻¹)`.  Its value is then the integral itself. -/
theorem exists_hasStateIntegral (hB : D.B.det ≠ 0) {θ θ'' : ι → ℝ}
    (hθ : ∀ j, 0 < θ j ∧ 0 < θ'' j ∧ θ j + θ'' j < π)
    (h : ∀ i, ∑ j, (D.A i j * θ j + D.B i j * θ'' j) = π * D.ν i) (hb : 0 < b.re)
    (hlm : ∀ j, 2 * π * (l j * b - m j / b).re ∈
      Set.Ioo (-((b + b⁻¹).re * θ'' j)) ((b + b⁻¹).re * (π - θ j - θ'' j))) :
    let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
    ∃ s, D.HasStateIntegral b l m s ∧ FurtherTheorems.StateIntegral.HasStateIntegral D.quadraticMatrix
      1 (fun j => l j + w j / 2) (fun j => m j - w j / 2) b s :=
  NeumannZagierDatum.exists_hasStateIntegral hB hθ h hb hlm

/-- **The integral of Dimofte and Garoufalidis** over the logarithmic shapes, with the factor that
they put in front of it, is the state integral without the factor that its poles contribute, times
a number that depends on `b` alone. -/
theorem exists_hasReducedValue (hb : b ≠ 0) (hB : D.B.det ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (l m : ι → ℤ) (s : ℂ),
      FurtherTheorems.NeumannZagierIntegral.HasStateIntegral D b l m s →
        D.HasReducedValue b l m (s / c) :=
  ⟨_, mul_ne_zero (FurtherTheorems.NeumannZagierIntegral.prefactor_ne_zero hb hB)
    (mul_ne_zero (pow_ne_zero _ (by simp [Real.pi_ne_zero]))
      FurtherTheorems.StateIntegral.shapeFactor_ne_zero),
    fun _ _ _ => hasReducedValue_of_hasStateIntegral⟩

/-- If the state integral never has a value, every equation holds for it. -/
theorem qDifferenceSolutions_eq_bot
    (h : ∀ (b : ℂ) (l m : ι → ℤ) (s : ℂ), ¬ D.HasStateIntegral b l m s) (e : ι → ℤ) {K : Type*}
    [Field K] (q : K) : D.qDifferenceSolutions e q = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun y hy => funext fun l => by
    simpa using hy 1 1 0 0 0 (fun _ b l m v _ hv => (h b _ _ _ (hv 0)).elim) l

/-- **The solutions are the common ones** of all linear q-difference equations, in the sense of the
library's `QDifference.IsSolution`, that the state integral satisfies wherever it has a value. -/
theorem mem_qDifferenceSolutions_iff_isSolution {e : ι → ℤ} {q : ℂˣ} {y : ℤ → ℂ} :
    y ∈ D.qDifferenceSolutions e (q : ℂ) ↔
      ∀ (r : ℕ) (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]),
        (∀ (τ : UpperHalfPlane) (b : ℂ) (p : ℂˣ), b * b = τ → (p : ℂ) = exp (2 * π * I * τ) →
          ∀ (l m : ℤ) (v : Fin (r + 1) → ℂ),
            (∀ j : Fin (r + 1), D.HasReducedValue b ((l + j) • e) (m • e) (v j)) →
              ∑ j, QDifference.coefficientAt p (p ^ l) (a j) * v j = 0) →
        QDifference.IsSolution a q y :=
  Supplements.mem_qDifferenceSolutions_iff

/-- **The factorisation in the upper half-plane** is enough.  Here the factor that the poles
contribute is left out. -/
theorem factorizesThrough_iff {e : ι → ℤ} {r : ℕ} {W W' : Fin r → ℤ → LaurentSeries ℚ} :
    D.FactorizesThrough e W W' ↔ ∃ (a : Matrix (Fin r) (Fin r) ℂ) (n n' : Fin r → ℤ) (x : ℚ),
      ∀ (τ : UpperHalfPlane) (b : ℂ) (l m : ℤ) (v : ℂ), b * b = τ →
        D.HasReducedValue b (l • e) (m • e) v → ∃ w w' : Fin r → ℂ,
          (∀ i, HasSum (fun k : ℤ => (W i l).coeff k * qParam 1 τ ^ k) (w i)) ∧
          (∀ j, HasSum (fun k : ℤ => (W' j (-m)).coeff k * qParam 1 (-1 / τ) ^ k) (w' j)) ∧
          v = exp (π * I * x * (τ + 1 / τ)) * ∑ i, ∑ j, a i j * b ^ (n i + n' j) * w i * w' j :=
  NeumannZagierDatum.factorizesThrough_iff

/-- **The factorisation in the lower half-plane**: there `W'` gives functions of `q⁻¹`, where `q` is
`exp (2 π i b²)`, and `W` gives functions of `q̃⁻¹`, for `q̃ = exp (-2 π i / b²)`. -/
theorem FactorizesThrough.of_im_neg {e : ι → ℤ} {r : ℕ} {W W' : Fin r → ℤ → LaurentSeries ℚ}
    (h : D.FactorizesThrough e W W') :
    ∃ (a : Matrix (Fin r) (Fin r) ℂ) (n n' : Fin r → ℤ) (x : ℚ), ∀ (b : ℂ) (l m : ℤ) (v : ℂ),
      (b ^ 2).im < 0 → D.HasReducedValue b (l • e) (m • e) v → ∃ w w' : Fin r → ℂ,
        (∀ i, HasSum (fun k : ℤ => (W i (-m)).coeff k * exp (2 * π * I / b ^ 2) ^ k) (w i)) ∧
        (∀ j, HasSum (fun k : ℤ => (W' j l).coeff k * exp (-(2 * π * I) * b ^ 2) ^ k) (w' j)) ∧
        v = exp (π * I * x * (b ^ 2 + 1 / b ^ 2)) * ∑ i, ∑ j, a i j * b ^ (n i + n' j) * w i * w' j := by
  obtain ⟨a, n, n', x, h⟩ := factorizesThrough_iff.1 h
  refine ⟨a, -n, -n', x, fun b l m v hb hv => ?_⟩
  have hτ : 0 < (b⁻¹ * b⁻¹).im := by
    rw [← pow_two, inv_pow, inv_im]
    exact div_pos (neg_pos.2 hb) (normSq_pos.2 fun h => by simp [h] at hb)
  obtain ⟨w, w', hw, hw', e⟩ := h ⟨_, hτ⟩ b⁻¹ (-m) (-l) v rfl (by
    simpa only [neg_smul] using hv.inv)
  have e₁ : qParam 1 (b⁻¹ * b⁻¹) = exp (2 * π * I / b ^ 2) := by
    simp [qParam, pow_two, div_eq_mul_inv]
  have e₂ : qParam 1 (-1 / (b⁻¹ * b⁻¹)) = exp (-(2 * π * I) * b ^ 2) := by
    simp [qParam, neg_div, pow_two]
  have e₃ : b⁻¹ * b⁻¹ + 1 / (b⁻¹ * b⁻¹) = b ^ 2 + 1 / b ^ 2 := by
    rw [← mul_inv, one_div, inv_inv, ← pow_two, one_div, add_comm]
  simp only [neg_neg, inv_zpow', neg_add, e₁, e₂, e₃] at hw hw' e
  exact ⟨w, w', hw, hw', e⟩

end General

/-- **The datum of Dimofte and Garoufalidis** for the figure-eight knot, and the notation for the
parameters of its two tetrahedra. -/
theorem sourceDatum_matrices :
    let f : Fin 2 → Bool := ![false, true]
    sourceDatum.A.submatrix f f = !![2, 2; 1, 1] ∧ sourceDatum.B.submatrix f f = !![1, 1; 1, 0] ∧
      sourceDatum.ν ∘ f = ![2, 1] ∧ ∀ a b : ℤ, pair a b ∘ f = ![a, b] := by
  refine ⟨by decide, by decide, by decide, fun a b => funext fun i => ?_⟩
  fin_cases i <;> rfl

/-- **The state integral of Andersen and Kashaev** for the figure-eight knot. -/
theorem dilogRatioIntegral_eq_integral (b ε : ℝ) : StateIntegral.dilogRatioIntegral b ε =
    ∫ t : ℝ, faddeevPhi b (t + ε * I) / faddeevPhi b (-(t + ε * I)) :=
  rfl

/-- **The q-series `G⁰` and `G¹`** of Garoufalidis, Gu and Mariño. -/
theorem gZero_eq_and_gOne_eq (q : ℂ) (k : ℤ) :
    let t (n : ℕ) : ℂ := (-1) ^ n * q ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + k * n) /
      (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 2
    let E : ℂ := 1 - 4 * ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))
    gZero q k = ∑' n, t n ∧ gOne q k = ∑' n, t n *
      (2 * k + (E + 2 * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)))) :=
  ⟨rfl, rfl⟩

/-- **The state integral of the figure-eight knot has a value** for all integer parameters and every
`b` with positive real part. -/
theorem exists_hasStateIntegral_sourceDatum {b : ℂ} (hb : 0 < b.re) (l m : Bool → ℤ) :
    ∃ s, sourceDatum.HasStateIntegral b l m s :=
  FigureEight.exists_hasStateIntegral ⟨rfl, rfl, rfl⟩ hb l m

/-- **The state integral of the figure-eight knot** is that of Andersen and Kashaev, up to a factor
of absolute value `1`. -/
theorem hasStateIntegral_sourceDatum {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) :
    sourceDatum.HasStateIntegral b 0 0 (exp (-(π * (b ^ 2 + (b ^ 2)⁻¹ + 3) / 4 : ℝ) * I) *
      StateIntegral.dilogRatioIntegral b ε) := by
  convert FigureEight.hasStateIntegral_zero (D := sourceDatum) ⟨rfl, rfl, rfl⟩ hb hε hε' using 1
  rw [StateIntegral.dilogRatioIntegral_eq hb hε hε', ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- **The one-dimensional integral of Garoufalidis, Gu and Mariño** for `A = 1`, `B = 2` and the
parameters `k`, `k'` is the state integral with `l = (k, 0)` and `m = (k', 0)`, up to a factor that
does not depend on `k` and `k'`. -/
theorem hasStateIntegral_pair_iff {b s : ℂ} {k k' : ℤ} :
    sourceDatum.HasStateIntegral b (pair k 0) (pair k' 0)
        (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) * s) ↔
      FurtherTheorems.StateIntegral.HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k)
        (fun _ => k') b s :=
  FigureEight.hasStateIntegral_pair_iff ⟨rfl, rfl, rfl⟩

/-- **The formula of Garoufalidis, Gu and Mariño** for complex `b` and the parameters `l = (k, 0)`,
`m = (k', 0)`. -/
theorem hasStateIntegral_pair {b : ℂ} (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im) {k k' : ℤ} :
    let q := exp (2 * π * I * b ^ 2)
    let p := exp (-(2 * π * I) / b ^ 2)
    sourceDatum.HasStateIntegral b (pair k 0) (pair k' 0)
      (exp (π * I * (b + b⁻¹) * (k * b - k' / b)) *
        (exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) / 2 *
          (b⁻¹ * gZero q k * gOne p k' - b * gOne q k * gZero p k'))) := by
  have := (FigureEight.hasReducedValue_pair_iff (D := sourceDatum) (k := k) (k' := k')
    ⟨rfl, rfl, rfl⟩ hb').2 ⟨hb, rfl⟩
  simpa [HasReducedValue, Supplements.FigureEight.pairValue] using this

/-- **The state integral is a holomorphic function of `τ = b²`** in the plane without `(-∞, 0]`, for
all these parameters, as Garoufalidis, Gu and Mariño ask of state integrals. -/
theorem exists_differentiableOn_value (k k' : ℤ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F slitPlane ∧ ∀ b : ℂ, 0 < b.re →
      sourceDatum.HasStateIntegral b (pair k 0) (pair k' 0) (F (b ^ 2)) := by
  obtain ⟨F, hF, h⟩ := Supplements.StateIntegral.exists_differentiableOn_value (A := 1) (B := 2)
    one_pos one_lt_two k k'
  exact ⟨fun τ => exp (-(π * I * (4 * (τ + τ⁻¹) + 9) / 12)) * F τ,
    .mul (by fun_prop (disch := exact fun _ => slitPlane_ne_zero)) hF,
    fun b hb => hasStateIntegral_pair_iff.2 (by simpa using h b hb)⟩

/-- The integral for `l = (1, 0)` and `m = (-1, 0)` itself diverges for all `b`, so it has to be
continued. -/
theorem not_hasStateIntegral_neg_one (b s : ℂ) :
    let w : Bool → ℂ := (sourceDatum.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ
      fun i => sourceDatum.ν i - ∑ j, sourceDatum.A i j
    ¬ FurtherTheorems.StateIntegral.HasStateIntegral sourceDatum.quadraticMatrix 1
      (fun j => pair 1 0 j + w j / 2) (fun j => pair (-1) 0 j - w j / 2) b s := by
  intro w h
  obtain ⟨y, h₁, -, h₂, -⟩ := exists_eq_integral_lineIntegrand
    ((hasStateIntegral_datum_iff ⟨rfl, rfl, rfl⟩).1 h)
  have h₃ : 0 < (b + b⁻¹).re := AndersenKashaev.width_pos h.1
  simp [frequency, neg_div] at h₁ h₂ h₃
  linarith

/-- At `b = 1` the state integral for `l = m = 0` is not zero. -/
theorem not_hasStateIntegral_one : ¬ sourceDatum.HasStateIntegral 1 0 0 0 := fun h => by
  obtain ⟨r, hr, h₁⟩ := StateIntegral.dilogRatioIntegral_one_pos _ one_half_pos one_half_lt_one
  have h₂ := hasStateIntegral_sourceDatum one_pos one_half_pos (by norm_num)
  rw [ofReal_one, h₁] at h₂
  simpa [hr.ne', exp_ne_zero] using value_unique h h₂

/-- **The state integral for small `b`** is asymptotic to `exp (- V / (2 π b²))` divided by `√(√3)`,
for the volume `V` of the complement, up to a factor of absolute value `1`.  This is the first order
of the series of Dimofte and Garoufalidis, with the torsion `√(-3) / 2`. -/
theorem tendsto_stateIntegral {s : ℝ → ℂ}
    (hs : ∀ b : ℝ, 0 < b → sourceDatum.HasStateIntegral b 0 0 (s b)) :
    Tendsto (fun b : ℝ => exp ((π * (b ^ 2 + (b ^ 2)⁻¹ + 3) / 4 : ℝ) * I) * s b /
      (Real.exp (-(Hyperbolic.figureEightVolume 0 / (2 * π)) / b ^ 2) : ℝ)) (𝓝[>] 0)
        (𝓝 (√(1 / √3) : ℝ)) := by
  refine AndersenKashaev.tendsto_dilogRatioIntegral.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb : 0 < b := hb
  have hε := AndersenKashaev.saddleHeight_mem hb
  rw [value_unique (hs b hb) (hasStateIntegral_sourceDatum hb hε.1 hε.2), ← mul_assoc, ← exp_add]
  simp

section Solutions

variable {K : Type*} [Field K] {q : K}

/-- **All linear q-difference equations** of the state integral of the figure-eight knot on the line
of the parameters `(l, 0)` and `(m, 0)` follow from that of Garoufalidis, Gu and Mariño. -/
theorem mem_qDifferenceSolutions_iff (hq : q ≠ 0) {y : ℤ → K} :
    y ∈ sourceDatum.qDifferenceSolutions (pair 1 0) q ↔
      ∀ k, y (k + 1) - (2 - q ^ k) * y k + y (k - 1) = 0 :=
  FigureEight.mem_qDifferenceSolutions_iff ⟨rfl, rfl, rfl⟩ hq

/-- The solutions form a space of dimension two. -/
theorem finrank_qDifferenceSolutions (hq : q ≠ 0) :
    Module.finrank K (sourceDatum.qDifferenceSolutions (pair 1 0) q) = 2 := by
  let φ : sourceDatum.qDifferenceSolutions (pair 1 0) q →ₗ[K] K × K :=
    { toFun y := (y.1 0, y.1 1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨fun y y' h => Subtype.ext (funext fun k => ?_), fun x => ?_⟩
    · exact eq_of_recursion ((mem_qDifferenceSolutions_iff hq).1 y.2)
        ((mem_qDifferenceSolutions_iff hq).1 y'.2) (congrArg Prod.fst h) (congrArg Prod.snd h) k
    · obtain ⟨f, h0, h1, hf⟩ := exists_recursion (fun k => 2 - q ^ k) x.1 x.2
      exact ⟨⟨f, (mem_qDifferenceSolutions_iff hq).2 hf⟩, Prod.ext h0 h1⟩
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- A non-zero constant is no solution. -/
theorem const_notMem_qDifferenceSolutions (hq : q ≠ 0) {c : K} (hc : c ≠ 0) :
    (fun _ => c) ∉ sourceDatum.qDifferenceSolutions (pair 1 0) q := fun h => by
  have := (mem_qDifferenceSolutions_iff hq).1 h 0
  rw [zpow_zero] at this
  exact hc (by linear_combination this)

/-- The solutions at `q⁻¹` are those at `q` with the sign of the argument changed. -/
theorem comp_neg_mem_qDifferenceSolutions_iff (hq : q ≠ 0) {y : ℤ → K} :
    (fun k => y (-k)) ∈ sourceDatum.qDifferenceSolutions (pair 1 0) q⁻¹ ↔
      y ∈ sourceDatum.qDifferenceSolutions (pair 1 0) q := by
  rw [mem_qDifferenceSolutions_iff hq, mem_qDifferenceSolutions_iff (inv_ne_zero hq),
    ← (Equiv.neg ℤ).forall_congr_right]
  refine forall_congr' fun k => ?_
  rw [Equiv.neg_apply, inv_zpow', neg_neg, show -(-k + 1) = k - 1 by ring,
    show -(-k - 1) = k + 1 by ring]
  constructor <;> intro h <;> linear_combination h

/-- **The explicit equations**, one for each combination of the gluing equations, have the same
solutions on that line. -/
theorem mem_qDifferenceSolutions_iff_exists (hq : q ≠ 0) {y : ℤ → K} :
    y ∈ sourceDatum.qDifferenceSolutions (pair 1 0) q ↔
      ∃ y' ∈ FurtherTheorems.StateIntegral.solutions sourceDatum q, ∀ k, y' (pair k 0) = y k := by
  rw [mem_qDifferenceSolutions_iff hq]
  refine ⟨fun hy => ?_, fun ⟨y', hy', h⟩ k => ?_⟩
  · exact FurtherTheorems.StateIntegral.FigureEight.exists_solution ⟨rfl, rfl, rfl⟩ hq hy
  · simpa only [h] using
      FurtherTheorems.StateIntegral.FigureEight.recurrence ⟨rfl, rfl, rfl⟩ hq hy' k

end Solutions

/-- **The series `G⁰` and `G¹`** of Garoufalidis, Gu and Mariño are a basis of the solutions. -/
theorem exists_basis {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    ∃ W : Module.Basis (Fin 2) ℂ (sourceDatum.qDifferenceSolutions (pair 1 0) q),
      (W 0).1 = gZero q ∧ (W 1).1 = gOne q := by
  let y : sourceDatum.qDifferenceSolutions (pair 1 0) q :=
    ⟨gZero q, (mem_qDifferenceSolutions_iff hq).2 (FigureEightDescendant.recurrence hq hq')⟩
  let y' : sourceDatum.qDifferenceSolutions (pair 1 0) q :=
    ⟨gOne q, (mem_qDifferenceSolutions_iff hq).2 (FigureEightDescendant.recurrence_gOne hq hq')⟩
  have hli : LinearIndependent ℂ ![y, y'] := by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    have e (k : ℤ) : s * gZero q k + t * gOne q k = 0 :=
      congrArg (fun y : sourceDatum.qDifferenceSolutions (pair 1 0) q => y.1 k) e
    have hC := FigureEightDescendant.casoratian hq hq' 0
    have h0 := e 0
    have h1 := e (0 + 1)
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right (two_ne_zero' ℂ) <;> rw [← hC]
    · linear_combination gOne q (0 + 1) * h0 - gOne q 0 * h1
    · linear_combination gZero q 0 * h1 - gZero q (0 + 1) * h0
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_qDifferenceSolutions hq]),
    by simp [y], by simp [y']⟩

/-- **Fundamental solutions** for the figure-eight knot have two members. -/
theorem eq_two_of_isFundamentalPair {r : ℕ} {W W' : Fin r → ℤ → LaurentSeries ℚ}
    (h : sourceDatum.IsFundamentalPair (pair 1 0) W W') : r = 2 := by
  have := finrank_span_eq_card h.1.1
  rw [h.1.2, finrank_qDifferenceSolutions (by simp), Fintype.card_fin] at this
  exact this.symm

/-- **The series `G⁰` and `G¹` are fundamental solutions** for the figure-eight knot, as functions
of `k` in `q` and as functions of `-k` in `q⁻¹`, and the state integral factorises through them.
Their multiples by Laurent series in `q` are fundamental solutions too, but it factorises through
the constant multiples alone. -/
theorem exists_isFundamentalPair :
    ∃ W W' : Fin 2 → ℤ → LaurentSeries ℚ,
      (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ (i : Fin 2) (k : ℤ),
        HasSum (fun n : ℤ => (W i k).coeff n * q ^ n) (![gZero q k, gOne q k] i) ∧
        HasSum (fun n : ℤ => (W' i (-k)).coeff n * q ^ n) (![gZero q k, gOne q k] i)) ∧
      ∀ c : Fin 2 → LaurentSeries ℚ,
        (sourceDatum.IsFundamentalPair (pair 1 0) (fun i => c i • W i) W' ↔ ∀ i, c i ≠ 0) ∧
        (sourceDatum.FactorizesThrough (pair 1 0) (fun i => c i • W i) W' ↔
          ∀ i, ∃ r : ℚ, r ≠ 0 ∧ c i = HahnSeries.C r) := by
  refine ⟨descendant, fun i k => descendant i (-k), fun q hq hq' i k => ?_, fun c =>
    ⟨⟨fun h i hi => h.1.1.ne_zero i (by rw [hi, zero_smul]), fun hc => ?_⟩,
      factorizesThrough_smul_iff ⟨rfl, rfl, rfl⟩⟩⟩
  · simp only [neg_neg, and_self]
    exact hasLaurentValue_descendant i k q hq hq'
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := isFundamentalPair_descendant (D := sourceDatum) ⟨rfl, rfl, rfl⟩
    refine ⟨⟨h₁.units_smul fun i => Units.mk0 _ (hc i), ?_⟩, h₃⟩
    rw [← h₂]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨i, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [← inv_smul_smul₀ (hc i) (descendant i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The Stokes matrices of the figure-eight knot**, as Garoufalidis, Gu and Mariño give them, are
bilinear in any two fundamental solutions through which the state integral factorises: these have
two members each, and the entries of the matrices are rational combinations of the products of their
values. -/
theorem exists_stokesMatrices :
    let c (M : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map fun r => HahnSeries.C (r : ℂ)
    let w : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := fundamentalMatrix (-1)
    ∃ S S' : Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ),
      S.map extend = c !![0, 1; 1, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![0, -1; 1, 2] ∧
      S'.map extend = c !![-1, -1; 0, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![1, 0; -2, 1] ∧
      ∀ (r : ℕ) (W W' : Fin r → ℤ → LaurentSeries ℚ),
        sourceDatum.IsFundamentalPair (pair 1 0) W W' →
        sourceDatum.FactorizesThrough (pair 1 0) W W' →
          let E := Submodule.span ℚ {x | ∃ i j k l, x = W i k * W' j l}
          r = 2 ∧ ∀ i j, S i j ∈ E ∧ S' i j ∈ E := by
  obtain ⟨S, S', hS, hS', h⟩ :=
    Supplements.FigureEight.exists_stokesMatrices (D := sourceDatum) ⟨rfl, rfl, rfl⟩
  exact ⟨S, S', hS, hS', fun r W W' hW hW' =>
    ⟨(mem_products ⟨rfl, rfl, rfl⟩ hW hW').1, h hW hW'⟩⟩

/-- **Fundamental solutions in all parameters of the tetrahedra** are defined in two more ways in
the library.  For the figure-eight knot both give solutions that extend the ones on the line. -/
theorem exists_extension :
    ∃ (W W' : Fin 2 → ℤ → LaurentSeries ℚ) (V V' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ),
      (sourceDatum.IsFundamentalPair (pair 1 0) W W' ∧
        sourceDatum.FactorizesThrough (pair 1 0) W W') ∧
      FurtherTheorems.StateIntegral.IsFundamentalPair sourceDatum V V' ∧
      (FurtherTheorems.NeumannZagierIntegral.IsFundamentalPair sourceDatum V V' ∧
        FurtherTheorems.NeumannZagierIntegral.FactorizesThrough sourceDatum V V') ∧
      ∀ i k, V i (pair k 0) = extend (W i k) ∧ V' i (pair k 0) = extend (W' i k) := by
  obtain ⟨V, V', h, hV⟩ := FurtherTheorems.StateIntegral.FigureEight.exists_isFundamentalPair
    (D := sourceDatum) ⟨rfl, rfl, rfl⟩
  refine ⟨descendant, fun i k => descendant i (-k), V, V',
    ⟨isFundamentalPair_descendant ⟨rfl, rfl, rfl⟩, factorizesThrough_descendant ⟨rfl, rfl, rfl⟩⟩, h,
    isFundamentalPair_and_factorizesThrough ⟨rfl, rfl, rfl⟩ h, fun i k => ⟨?_, ?_⟩⟩
  · exact HasLaurentValue.eq_of_eqOn (fun q hq hq' => (hV q hq hq' k i).1)
      (hasLaurentValue_descendant i k) fun _ _ _ => rfl
  · have := HasLaurentValue.eq_of_eqOn (fun q hq hq' => (hV q hq hq' (-k) i).2)
      (hasLaurentValue_descendant i (-k)) fun _ _ _ => rfl
    rwa [neg_neg] at this

end NeumannZagierDatum.StateIntegral

end
