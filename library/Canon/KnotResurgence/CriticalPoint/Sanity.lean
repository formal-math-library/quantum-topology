/-
Tests of the critical points of a Neumann–Zagier datum.
-/
import Canon.KnotResurgence.ComplexVolume
import Canon.KnotResurgence.CriticalPoint
import Canon.Lemmas.FurtherTheory.FibreSlope.Datum
import Canon.Lemmas.KnotResurgence.RegularPairCriticalPoints
import Canon.Lemmas.KnotResurgence.VolumeData
import Canon.Lemmas.ComplementaryLemmas.KnotResurgence.TurnedEight
import Canon.Lemmas.KnotResurgence.Hessian
import Canon.Lemmas.KnotResurgence.FiniteCriticalPoints

/-!
# Tests: critical points

* Those of a datum of the figure-eight knot are the two regular pairs,
  `e^(π i / 3)` and `e^(-π i / 3)`, both non-degenerate.
* Along a curve whose row is even, a solution of the gluing equations with half product `-1` is
  no critical point.
* The shapes of a datum are a critical point exactly when it has a complex volume.
* For `det B ≠ 0` they are the shapes at which all partial derivatives of the leading order of
  the integrand vanish, on some branch of the dilogarithm.
* When `(A B)` reaches every integral vector they are all solutions of the gluing equations.
* The conjugate of the figure-eight knot is stationary only off the first window of logarithms.
* The sign of the right-hand side counts: for other quad types along a longer curve
  `(π i/3, π i/3)` is critical and its negative is not.
* The non-degenerate points are those with invertible Hessian.
* There are degenerate critical points, with `det B ≠ 0`: a datum has a whole curve of them and
  no non-degenerate one.
* Non-degenerate points are critical, they include real ones, their coordinates are algebraic,
  and, when `(A B)` reaches every integral vector, they are permuted by field automorphisms.
-/

noncomputable section

open Complex Finset

open scoped Real

namespace NeumannZagierDatum.CriticalPointSanity

open ComplementaryLemmas.KnotResurgence FurtherTheory RegularPairCriticalPoints

open ConjugateSeries (regularShape_sq)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The logarithms of both regular pairs are stationary for the datum of the figure-eight knot
with its meridian. -/
theorem mem_criticalShapes_figureEight :
    (fun _ => regularShape) ∈ regularPair.criticalShapes ∧
      (fun _ => starRingEnd ℂ regularShape) ∈ regularPair.criticalShapes :=
  mem_criticalShapes_regularPair

/-- **The example of the source**: the figure-eight knot has two critical points,
`e^(± π i / 3)`. -/
theorem criticalShapes_figureEight :
    regularPair.criticalShapes =
        {fun _ => regularShape, fun _ => starRingEnd ℂ regularShape} ∧
      (fun _ : Fin 2 => regularShape) ≠ fun _ => starRingEnd ℂ regularShape :=
  ⟨criticalShapes_regularPair, conj_regularShape_ne⟩

/-- **All branches are needed**: the conjugate point of the figure-eight knot is critical, but it
has no stationary logarithms in the window `0 ≤ Im Z ≤ 2 π`, `-π < Im Z'' ≤ π`, where the rotated
branch lies between its cuts on the imaginary axis. -/
theorem conj_figureEight_mem_only_on_other_branch :
    (fun _ => starRingEnd ℂ regularShape) ∈ regularPair.criticalShapes ∧
      ¬∃ Z Z'' : Fin 2 → ℂ, (∀ j, Complex.exp (Z j) = starRingEnd ℂ regularShape ∧
          Complex.exp (Z'' j) = 1 - 1 / starRingEnd ℂ regularShape) ∧
        (∀ j, 0 ≤ (Z j).im ∧ (Z j).im ≤ 2 * π ∧ -π < (Z'' j).im ∧ (Z'' j).im ≤ π) ∧
        ∀ i, ∑ j, ((regularPair.A i j : ℂ) * Z j + (regularPair.B i j : ℂ) * Z'' j) =
          π * Complex.I * regularPair.ν i := by
  refine ⟨mem_criticalShapes_regularPair.2, fun ⟨Z, Z'', he, hb, heq⟩ => ?_⟩
  have hc : starRingEnd ℂ regularShape = Complex.exp (-π * Complex.I / 3) :=
    conj_regularShape
  have key : ∀ j, (Z j).im = 5 * π / 3 ∧ (Z'' j).im = -π / 3 := fun j => by
    obtain ⟨h1, h2⟩ := he j
    rw [one_sub_one_div_conj_regularShape, hc, Complex.exp_eq_exp_iff_exists_int]
      at h2
    rw [hc, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    obtain ⟨b1, b2, b3, b4⟩ := hb j
    have hk' := congrArg Complex.im hk
    have hl' := congrArg Complex.im hl
    simp at hk' hl'
    have hπ := Real.pi_pos
    have : k = 1 := by
      have h0 : (0 : ℝ) < k := by nlinarith
      have h2 : (k : ℝ) < 2 := by nlinarith
      have : (0 : ℤ) < k := by exact_mod_cast h0
      have : k < 2 := by exact_mod_cast h2
      omega
    have : l = 0 := by
      have h0 : (-1 : ℝ) < l := by nlinarith
      have h2 : (l : ℝ) < 1 := by nlinarith
      have : (-1 : ℤ) < l := by exact_mod_cast h0
      have : l < 1 := by exact_mod_cast h2
      omega
    subst this
    subst k
    simp at hk' hl'
    constructor <;> linarith
  have h := congrArg Complex.im (heq 0)
  simp [regularPair, Fin.sum_univ_two, (key 0).1, (key 0).2, (key 1).1, (key 1).2] at h
  nlinarith [Real.pi_pos]

/-- **The correspondence of the source**: when `(A B)` takes every integral value, every solution
of the gluing equations is the shape of a critical point. -/
theorem mem_criticalShapes_iff_equation
    (hs : ∀ m : ι → ℤ, ∃ k l, D.A.mulVec k + D.B.mulVec l = m) (z : ι → ℂ) :
    z ∈ D.criticalShapes ↔ (∀ j, z j ≠ 0 ∧ z j ≠ 1) ∧
      ∀ i, (∏ j, z j ^ D.A i j * (1 - 1 / z j) ^ D.B i j) = (-1 : ℂ) ^ D.ν i := by
  refine ⟨fun h => ⟨(D.mem_criticalShapes_iff.1 h).1, D.equation_of_mem_criticalShapes h⟩,
    fun ⟨hz, he⟩ => D.mem_criticalShapes_iff.2 ?_⟩
  have hu : ∀ j, 1 - 1 / z j ≠ 0 := fun j h => (hz j).2 (by
    have := sub_eq_zero.mp h
    field_simp [(hz j).1] at this
    exact this)
  have hn : ∀ i, ∃ n : ℤ,
      ∑ j, ((D.A i j : ℂ) * log (z j) + (D.B i j : ℂ) * log (1 - 1 / z j)) =
        (D.ν i : ℂ) * (Real.pi * I) + n * (2 * Real.pi * I) := fun i => by
    refine exp_eq_exp_iff_exists_int.mp ?_
    rw [exp_sum, exp_int_mul, exp_pi_mul_I, ← he i]
    refine prod_congr rfl fun j _ => ?_
    rw [exp_add, exp_int_mul, exp_int_mul, exp_log (hz j).1, exp_log (hu j)]
  choose n hn using hn
  obtain ⟨k, l, hkl⟩ := hs n
  refine ⟨hz, fun j => log (z j) - k j * (2 * Real.pi * I),
    fun j => log (1 - 1 / z j) - l j * (2 * Real.pi * I), fun j => ⟨?_, ?_⟩, fun i => ?_⟩
  · rw [exp_sub, exp_int_mul, exp_two_pi_mul_I, one_zpow, div_one, exp_log (hz j).1]
  · rw [exp_sub, exp_int_mul, exp_two_pi_mul_I, one_zpow, div_one, exp_log (hu j)]
  · have hi := congrFun hkl i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← sum_add_distrib] at hi
    have hi' : ∑ j, ((D.A i j : ℂ) * k j + (D.B i j : ℂ) * l j) = (n i : ℂ) := by exact_mod_cast hi
    calc _ = ∑ j, ((D.A i j : ℂ) * log (z j) + (D.B i j : ℂ) * log (1 - 1 / z j)) -
          (∑ j, ((D.A i j : ℂ) * k j + (D.B i j : ℂ) * l j)) * (2 * Real.pi * I) := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hn i, hi']; ring

/-- The matrices of the figure-eight knot with its meridian reach every integral vector, so
there the critical points are all the solutions of the gluing equations. -/
theorem surjective_regularPair (m : Fin 2 → ℤ) :
    ∃ k l, regularPair.A.mulVec k + regularPair.B.mulVec l = m := by
  refine ⟨0, ![-m 1, m 0 + m 1], funext fun i => ?_⟩
  fin_cases i <;> simp [regularPair]

/-- The datum of the figure-eight knot along a peripheral curve that winds differently: the
equations are `z₀ (z₀ - 1) z₁ (z₁ - 1) = 1` and `(z₁ - 1)² = (z₀ - 1)²`. -/
def eightDatum : NeumannZagierDatum (Fin 2) :=
  { goldenPair with
    z := fun _ => regularShape
    f := ![0, 0]
    f'' := ![1, 1]
    z_ne := fun _ => ⟨exp_ne_zero _, regularShape_ne_one⟩
    equation := fun i => by
      have h3 := regularShape_pow_three
      fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_regularShape] <;>
        simp [goldenPair, zpow_ofNat]
      · linear_combination (regularShape ^ 3 - 1) * h3
      · field_simp [show regularShape ≠ 0 from exp_ne_zero _]
    flattening := by decide }

/-- The regular pair is a critical point along that curve. -/
theorem z_mem_criticalShapes_eightDatum : eightDatum.z ∈ eightDatum.criticalShapes := by
  refine eightDatum.mem_criticalShapes_iff.2 ⟨eightDatum.z_ne, fun _ => π * I / 3,
    fun _ => π * I / 3,
    fun j => ⟨rfl, one_sub_one_div_regularShape.symm⟩, fun i => ?_⟩
  · fin_cases i <;> simp [eightDatum, goldenPair, Fin.sum_univ_two] <;> ring

/-- **Not every solution of the gluing equations is critical**: the points `1 ± s` with
`s⁴ = s² + 1` solve those of that curve, but half of its even row has product `-1`, so no choice
of logarithms is stationary. -/
theorem gluing_not_mem_criticalShapes_eightDatum (s : ℂ) (hs : s ^ 4 = s ^ 2 + 1) :
    (∀ i, (∏ j, ![1 + s, 1 - s] j ^ eightDatum.A i j *
        (1 - 1 / ![1 + s, 1 - s] j) ^ eightDatum.B i j) = (-1 : ℂ) ^ eightDatum.ν i) ∧
      (∀ j, ![1 + s, 1 - s] j ≠ 0 ∧ ![1 + s, 1 - s] j ≠ 1) ∧
      ![1 + s, 1 - s] ∉ eightDatum.criticalShapes := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hp : (1 : ℂ) + s ≠ 0 := fun h => by
    rw [show s = -1 by linear_combination h] at hs
    norm_num at hs
  have hm : (1 : ℂ) - s ≠ 0 := fun h => by
    rw [show s = 1 by linear_combination -h] at hs
    norm_num at hs
  refine ⟨fun i => ?_, fun j => by fin_cases j <;> simp [h0, hp, hm], ?_⟩
  · fin_cases i <;> simp [eightDatum, goldenPair, Fin.prod_univ_two, zpow_ofNat]
    · field_simp
      linear_combination hs
    · field_simp
      rw [add_sub_cancel_left, show 1 - s - 1 = -s by ring]
      field_simp
  · intro hmem
    obtain ⟨-, Z, Z'', hexp, heq⟩ := eightDatum.mem_criticalShapes_iff.1 hmem
    have h1 := heq 1
    simp [eightDatum, goldenPair, Fin.sum_univ_two] at h1
    have e : Z 1 + Z'' 1 = Z 0 + Z'' 0 := by linear_combination h1 / 2
    have h2 := congrArg exp e
    rw [exp_add, exp_add, (hexp 1).1, (hexp 1).2, (hexp 0).1, (hexp 0).2] at h2
    simp at h2
    field_simp at h2
    exact h0 (by linear_combination -h2 / 2)

/-- Along that curve the equal shapes `t` with `t² = t + 1`, where the representation is not
discrete, are critical points beside the regular pairs. -/
theorem mem_criticalShapes_eightDatum (t : ℂ) (ht : t ^ 2 = t + 1) :
    (fun _ => t) ∈ eightDatum.criticalShapes := by
  have h0 : t ≠ 0 := fun h => by simp [h] at ht
  have hu : 1 - 1 / t = (t ^ 2)⁻¹ := by
    field_simp
    linear_combination ht
  have hu' : 1 - t⁻¹ = (t ^ 2)⁻¹ := by rw [← one_div t]; exact hu
  have h1 : t ≠ 1 := fun h => by rw [h] at ht; norm_num at ht
  refine eightDatum.mem_criticalShapes_iff.2 ⟨fun j => ⟨h0, h1⟩, ![log t + 2 * Real.pi * I, log t],
    ![-(2 * log t) - 2 * Real.pi * I, -(2 * log t)],
    fun j => ?_, fun i => ?_⟩
  · have e2 : exp (2 * log t) = t ^ 2 := by
      rw [show (2 : ℂ) * log t = log t + log t by ring, exp_add, exp_log h0, pow_two]
    fin_cases j <;> simp [exp_add, exp_sub, exp_neg, exp_log h0, exp_two_pi_mul_I, e2, hu']
  · fin_cases i <;> simp [eightDatum, goldenPair, Fin.sum_univ_two] <;> ring

/-- The shapes of a datum are a critical point exactly when the exponent has a critical value
there, a complex volume. -/
theorem z_mem_criticalShapes_iff :
    D.z ∈ D.criticalShapes ↔ ∃ V, D.IsComplexVolume V :=
  ⟨fun h => let ⟨_, Z, Z'', h₁, h₂⟩ := D.mem_criticalShapes_iff.1 h
      ⟨_, 0, Z, Z'', h₁, h₂, rfl⟩,
    fun ⟨_, _, Z, Z'', h₁, h₂, _⟩ => D.mem_criticalShapes_iff.2 ⟨D.z_ne, Z, Z'', h₁, h₂⟩⟩

/-- A degenerate shape is no critical point. -/
theorem not_mem_criticalShapes_of_degenerate {z : ι → ℂ} {j : ι} (h : z j = 0 ∨ z j = 1) :
    z ∉ D.criticalShapes := fun hz => h.elim ((D.mem_criticalShapes_iff.1 hz).1 j).1
      ((D.mem_criticalShapes_iff.1 hz).1 j).2

/-- Moving a datum to its own shapes changes nothing, and moving it to conjugate shapes gives
the conjugate datum. -/
theorem atCriticalPoint_eq (σ : ℂ →+* ℂ) :
    (∀ h : D.z ∈ D.criticalShapes, D.atCriticalPoint h = D) ∧
      ∀ h : (D.conjugate σ).z ∈ D.criticalShapes, D.atCriticalPoint h = D.conjugate σ :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The Hessian `-B⁻¹ A + diag (1 / (1 - z))` times `B` and `diag (1 - 1/z)` is minus the matrix
of the one-loop invariant. -/
theorem det_hessian_eq_zero_iff (hB : D.B.det ≠ 0) :
    (-D.quadraticMatrix + Matrix.diagonal (fun j => 1 / (1 - D.z j))).det = 0 ↔
      D.oneLoop = 0 :=
  D.det_hessian_eq_zero_iff hB

/-- **The non-degenerate points are those with invertible Hessian**, where formal Gaussian
integration applies. -/
theorem mem_nondegenerateCriticalPoints_iff (hB : D.B.det ≠ 0) {z : ι → ℂ}
    (h : z ∈ D.criticalShapes) :
    z ∈ D.nondegenerateCriticalPoints ↔
      (-(D.atCriticalPoint h).quadraticMatrix +
        Matrix.diagonal (fun j => 1 / (1 - z j))).det ≠ 0 :=
  D.mem_nondegenerateCriticalPoints_iff hB h

/-- Both critical points of the figure-eight knot are non-degenerate. -/
theorem nondegenerateCriticalPoints_figureEight :
    regularPair.nondegenerateCriticalPoints =
      {fun _ => regularShape, fun _ => starRingEnd ℂ regularShape} :=
  nondegenerateCriticalPoints_regularPair

/-- **A degenerate critical point**: `(2, 2)` is critical for a datum with `det B ≠ 0` along a
curve of constant holonomy, and none of that datum's critical points is non-degenerate. -/
theorem nondegenerateCriticalPoints_fibreSlope :
    FibreSlope.datum.B.det ≠ 0 ∧ FibreSlope.datum.z ∈ FibreSlope.datum.criticalShapes ∧
      FibreSlope.datum.nondegenerateCriticalPoints = ∅ := by
  refine ⟨FibreSlope.det_B_ne_zero, FibreSlope.datum.mem_criticalShapes_iff.2
    ⟨FibreSlope.datum.z_ne, FibreSlope.logs⟩, Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_⟩
  refine hz.2 hz.1 ?_
  have h := (FibreSlope.det_eq_zero (FibreSlope.datum.mem_criticalShapes_iff.1 hz.1).1
    (FibreSlope.datum.equation_of_mem_criticalShapes hz.1)).2
  show _ * _ / 2 = (0 : ℂ)
  exact div_eq_zero_iff.2 (Or.inl (mul_eq_zero.2 (Or.inl h)))

/-- **Degenerate points are not isolated there**: for every
`t ≠ 0, 1` the shapes `t, t / (t - 1)` are critical and are no non-degenerate point. -/
theorem mem_criticalShapes_fibreSlope (t : ℂ) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ![t, t / (t - 1)] ∈ FibreSlope.datum.criticalShapes ∧
      ![t, t / (t - 1)] ∉ FibreSlope.datum.nondegenerateCriticalPoints := by
  refine ⟨?_, fun h => by simp [nondegenerateCriticalPoints_fibreSlope.2.2] at h⟩
  have h : t - 1 ≠ 0 := sub_ne_zero.2 h1
  have e : (t - 1) / t ≠ 0 := div_ne_zero h h0
  refine FibreSlope.datum.mem_criticalShapes_iff.2
    ⟨fun j => ?_, ![log t, -log ((t - 1) / t)], ![log ((t - 1) / t), -log t], fun j => ?_,
      fun i => ?_⟩
  · fin_cases j
    · exact ⟨h0, h1⟩
    · refine ⟨div_ne_zero h0 h, fun h2 => ?_⟩
      have : t / (t - 1) = 1 := h2
      field_simp at this
      exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination this)
  · fin_cases j <;> simp [exp_neg, exp_log h0, exp_log e] <;> field_simp <;> ring
  · fin_cases i <;> simp [FibreSlope.datum, Fin.sum_univ_two] <;> ring

/-- A solution of the gluing equations that is no critical point is no non-degenerate critical
point, though its one-loop determinant does not vanish. -/
theorem gluing_not_mem_nondegenerateCriticalPoints (s : ℂ) (hs : s ^ 4 = s ^ 2 + 1) :
    (eightDatum.A.map (Int.cast : ℤ → ℂ) *
          Matrix.diagonal (fun j => 1 - 1 / ![1 + s, 1 - s] j) +
        eightDatum.B.map (Int.cast : ℤ → ℂ) *
          Matrix.diagonal (fun j => (![1 + s, 1 - s] j)⁻¹)).det ≠ 0 ∧
      ![1 + s, 1 - s] ∉ eightDatum.nondegenerateCriticalPoints := by
  refine ⟨?_, fun h => (gluing_not_mem_criticalShapes_eightDatum s hs).2.2 h.1⟩
  obtain ⟨-, hz, -⟩ := gluing_not_mem_criticalShapes_eightDatum s hs
  have hp : (1 : ℂ) + s ≠ 0 := (hz 0).1
  have hm : (1 : ℂ) - s ≠ 0 := (hz 1).1
  simp [eightDatum, goldenPair, Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
  field_simp
  intro h
  have h2 : 2 * s ^ 2 = 1 := by linear_combination (-(1 : ℂ) / 4) * h
  have := congrArg (fun x : ℂ => 4 * x) hs
  norm_num [show s ^ 4 = (s ^ 2) ^ 2 by ring,
    show s ^ 2 = 1 / 2 by linear_combination h2 / 2] at this

/-- **Real points count**: the real critical point `(1 - √5) / 2` of the figure-eight knot along
the other curve is non-degenerate. -/
theorem goldenRoot_mem_nondegenerateCriticalPoints :
    (fun _ => (goldenRoot : ℂ)) ∈ eightDatum.nondegenerateCriticalPoints := by
  have ht : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
  refine ⟨mem_criticalShapes_eightDatum _ ht, fun h h0 => ?_⟩
  have hne := goldenRoot_ne.1
  have hu := (one_sub_one_div_goldenRoot : 1 - 1 / (goldenRoot : ℂ) = _)
  have hu' : (1 - 1 / (goldenRoot : ℂ)) ≠ 0 := by
    rw [hu]; exact_mod_cast (by linarith [goldenRoot_mem_Ioo.2] : (0 : ℝ) < 2 - goldenRoot).ne'
  simp [oneLoop, atCriticalPoint, eightDatum, goldenPair, Matrix.det_fin_two, Matrix.add_apply,
    Matrix.map_apply, Fin.prod_univ_two] at h0
  field_simp at h0
  norm_num at h0
  rcases h0 with (h0 | h0) | h0
  · have h4 : (goldenRoot : ℂ) = 1 / 2 := by linear_combination h0 / 2
    rw [h4] at ht
    norm_num at ht
  · exact hne (by linear_combination h0 / 2)
  · exact hne (by simp [h0])

/-- **The points are algebraic numbers**, as in the source: each coordinate of a non-degenerate
critical point is algebraic over `ℚ`. -/
theorem isAlgebraic_of_mem_nondegenerateCriticalPoints {z : ι → ℂ}
    (h : z ∈ D.nondegenerateCriticalPoints) (j : ι) : IsAlgebraic ℚ (z j) :=
  NeumannZagierDatum.isAlgebraic_of_mem_nondegenerateCriticalPoints h j

/-- **Conjugates of non-degenerate points are non-degenerate**, when every solution of the gluing
equations is critical. -/
theorem map_mem_nondegenerateCriticalPoints
    (hs : ∀ m : ι → ℤ, ∃ k l, D.A.mulVec k + D.B.mulVec l = m) (σ : ℂ →+* ℂ) {z : ι → ℂ}
    (h : z ∈ D.nondegenerateCriticalPoints) :
    (fun j => σ (z j)) ∈ D.nondegenerateCriticalPoints := by
  let E := D.atCriticalPoint h.1
  have hc : (E.conjugate σ).z ∈ D.criticalShapes :=
    (mem_criticalShapes_iff_equation D hs _).2 ⟨(E.conjugate σ).z_ne, (E.conjugate σ).equation⟩
  refine ⟨hc, fun _ h0 => h.2 h.1 ?_⟩
  have e : (E.conjugate σ).oneLoop = 0 := h0
  rw [ConjugateSeries.oneLoop_conjugate] at e
  exact σ.injective (e.trans σ.map_zero.symm)

/-- **The values of the source**: at the two points of the figure-eight knot the one-loop
invariant is `± √-3 / 2`. -/
theorem oneLoop_at_figureEight :
    (∀ h : (fun _ : Fin 2 => regularShape) ∈ regularPair.criticalShapes,
      (regularPair.atCriticalPoint h).oneLoop = I * Real.sqrt 3 / 2) ∧
    ∀ h : (fun _ : Fin 2 => starRingEnd ℂ regularShape) ∈ regularPair.criticalShapes,
      (regularPair.atCriticalPoint h).oneLoop = -(I * Real.sqrt 3 / 2) :=
  ⟨fun _ => oneLoop_regularPair, fun _ => oneLoop_regularPair_conj⟩

/-- The matrix `B⁻¹ A` of the quadratic term is symmetric. -/
theorem quadraticMatrix_symm (hB : D.B.det ≠ 0) :
    D.quadraticMatrix.transpose = D.quadraticMatrix := by
  set A := D.A.map (Int.cast : ℤ → ℂ)
  set B := D.B.map (Int.cast : ℤ → ℂ)
  have hd : IsUnit B.det := isUnit_iff_ne_zero.2 (by
    rw [show B = D.B.map (Int.castRingHom ℂ) from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    simpa using hB)
  have h : A * B.transpose = B * A.transpose := by
    have := congrArg (fun M => M.map (Int.castRingHom ℂ)) D.mul_transpose_eq
    simp only [Matrix.map_mul, Matrix.transpose_map] at this
    exact this
  have hdt : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
  show (B⁻¹ * A).transpose = B⁻¹ * A
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc A.transpose * B.transpose⁻¹
      = B⁻¹ * (B * A.transpose) * B.transpose⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    _ = B⁻¹ * A := by
        rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one]

/-- The coefficient of `1/ħ` in the exponent of the integrand, with the function `L j` for the
branch of `Li₂(e^(-Z))` at the tetrahedron `j`, up to a constant. -/
def leadingExponent (L : ι → ℂ → ℂ) (Z : ι → ℂ) : ℂ :=
  -(Real.pi * I) * dotProduct Z ((D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun j => (D.ν j : ℂ)) +
    dotProduct Z (D.quadraticMatrix.mulVec Z) / 2 + ∑ j, L j (Z j)

/-- **The defining property in the source**: for `det B ≠ 0`, all partial derivatives of the
leading exponent vanish at `Z` exactly when `A Z + B Z'' = π i ν`, with `Z''` the derivatives of
the dilogarithms. -/
theorem stationary_iff (hB : D.B.det ≠ 0) (L : ι → ℂ → ℂ) (Z Z'' : ι → ℂ)
    (hL : ∀ j, HasDerivAt (L j) (Z'' j) (Z j)) :
    (∀ i, HasDerivAt (fun t : ℂ => leadingExponent D L (Z + t • Pi.single i 1)) 0 0) ↔
      ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = Real.pi * I * D.ν i := by
  set A := D.A.map (Int.cast : ℤ → ℂ)
  set B := D.B.map (Int.cast : ℤ → ℂ)
  set Q := D.quadraticMatrix
  set b := B⁻¹.mulVec fun j => (D.ν j : ℂ)
  have hd : IsUnit B.det := isUnit_iff_ne_zero.2 (by
    rw [show B = D.B.map (Int.castRingHom ℂ) from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    simpa using hB)
  have key : ∀ i, HasDerivAt (fun t : ℂ => leadingExponent D L (Z + t • Pi.single i 1))
      (-(Real.pi * I) * b i + Q.mulVec Z i + Z'' i) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℂ => dotProduct (Z + t • Pi.single i 1) b) (b i) 0 := by
      have : (fun t : ℂ => dotProduct (Z + t • Pi.single i 1) b) =
          fun t => dotProduct Z b + t * b i := by
        funext t
        rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (b i)).const_add (dotProduct Z b)
    have hsymm : dotProduct Z (Q.mulVec (Pi.single i 1)) = Q.mulVec Z i := by
      rw [Matrix.mulVec_single_one]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      exact congrArg (· * Z j) (congrFun (congrFun (quadraticMatrix_symm D hB).symm j) i)
    have hquad : HasDerivAt
        (fun t : ℂ => dotProduct (Z + t • Pi.single i 1) (Q.mulVec (Z + t • Pi.single i 1)))
        (2 * Q.mulVec Z i) 0 := by
      have : (fun t : ℂ =>
          dotProduct (Z + t • Pi.single i 1) (Q.mulVec (Z + t • Pi.single i 1))) =
          fun t => dotProduct Z (Q.mulVec Z) + t * (2 * Q.mulVec Z i) +
            t * t * dotProduct (Pi.single i 1) (Q.mulVec (Pi.single i 1)) := by
        funext t
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm, single_one_dotProduct]
        ring
      rw [this]
      simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (2 * Q.mulVec Z i)).const_add
        (dotProduct Z (Q.mulVec Z))).fun_add
        (((hasDerivAt_id (0 : ℂ)).mul (hasDerivAt_id 0)).mul_const
          (dotProduct (Pi.single i 1) (Q.mulVec (Pi.single i 1))))
    have hsum : HasDerivAt (fun t : ℂ => ∑ j, L j ((Z + t • (Pi.single i 1 : ι → ℂ)) j))
        (Z'' i) 0 := by
      have : Z'' i = ∑ j, Z'' j * (Pi.single i 1 : ι → ℂ) j := by simp [Pi.single_apply]
      rw [this]
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (fun t : ℂ => Z j + t * (Pi.single i 1 : ι → ℂ) j)
          ((Pi.single i 1 : ι → ℂ) j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single i 1 : ι → ℂ) j)).const_add (Z j)
      exact (hL j).comp_of_eq 0 h1 (by simp)
    unfold leadingExponent
    have h2 := ((hlin.const_mul (-(Real.pi * I))).add (hquad.div_const 2)).add hsum
    rw [mul_div_cancel_left₀ (Q.mulVec Z i) two_ne_zero] at h2
    exact h2
  have hz : ∀ i, HasDerivAt (fun t : ℂ => leadingExponent D L (Z + t • Pi.single i 1)) 0 0 ↔
      -(Real.pi * I) * b i + Q.mulVec Z i + Z'' i = 0 := fun i =>
    ⟨fun h => (key i).unique h, fun h => h ▸ key i⟩
  have hBQ : ∀ v : ι → ℂ, B.mulVec (Q.mulVec v) = A.mulVec v := fun v => by
    rw [Matrix.mulVec_mulVec, show Q = B⁻¹ * A from rfl, Matrix.mul_nonsing_inv_cancel_left _ _ hd]
  have hBb : B.mulVec b = fun j => (D.ν j : ℂ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have eqn : ∀ i, B.mulVec (-(Real.pi * I) • b + Q.mulVec Z + Z'') i =
      ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) - Real.pi * I * D.ν i := fun i => by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hBQ, hBb, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sum_add_distrib]
    simp only [Matrix.mulVec, dotProduct, A, B, Matrix.map_apply]
    ring
  refine ⟨fun h i => ?_, fun h i => (hz i).2 ?_⟩
  · have e : -(Real.pi * I) • b + Q.mulVec Z + Z'' = 0 :=
      funext fun j => by simpa using (hz j).1 (h j)
    have := eqn i
    rw [e, Matrix.mulVec_zero, Pi.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · have e : B.mulVec (-(Real.pi * I) • b + Q.mulVec Z + Z'') = 0 :=
      funext fun j => (eqn j).trans (sub_eq_zero.2 (h j))
    have e' := congrArg B⁻¹.mulVec e
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec,
      Matrix.mulVec_zero] at e'
    simpa using congrFun e' i

/-- **The meaning of the source**: a vector of logarithmic shapes is critical exactly when the
exponent is stationary there, a branch of `Li₂(e^(-Z))` entering only through its derivative, a
logarithm of `1 - e^(-Z)`. -/
theorem mem_criticalPoints_iff_stationary (hB : D.B.det ≠ 0) (Z : ι → ℂ) :
    Z ∈ D.criticalPoints ↔ ∃ (Z'' : ι → ℂ) (L : ι → ℂ → ℂ),
      (∀ j, exp (Z'' j) = 1 - exp (-Z j) ∧ HasDerivAt (L j) (Z'' j) (Z j)) ∧
      ∀ i, HasDerivAt (fun t : ℂ => leadingExponent D L (Z + t • Pi.single i 1)) 0 0 := by
  constructor
  · rintro ⟨Z'', h1, h2⟩
    have hL : ∀ j, HasDerivAt (fun t : ℂ => Z'' j * t) (Z'' j) (Z j) := fun j => by
      simpa using (hasDerivAt_id (Z j)).const_mul (Z'' j)
    exact ⟨Z'', fun j t => Z'' j * t, fun j => ⟨h1 j, hL j⟩,
      (stationary_iff D hB _ Z Z'' hL).2 h2⟩
  · rintro ⟨Z'', L, h1, h2⟩
    exact ⟨Z'', fun j => (h1 j).1, (stationary_iff D hB L Z Z'' fun j => (h1 j).2).1 h2⟩

/-- For the figure-eight knot `(π i/3, π i/3)` is critical, with the shapes `e^(π i/3)`. -/
theorem mem_criticalPoints_figureEight :
    (fun _ : Fin 2 => (π : ℂ) * I / 3) ∈ regularPair.criticalPoints ∧
      ∀ j : Fin 2, exp ((fun _ : Fin 2 => (π : ℂ) * I / 3) j) = regularShape := by
  have he : exp ((π : ℂ) * I / 3) = regularShape := rfl
  refine ⟨⟨fun _ => π * I / 3, fun j => ?_, fun i => ?_⟩, fun _ => he⟩
  · rw [exp_neg, he, ← one_div]
    exact one_sub_one_div_regularShape.symm
  · fin_cases i <;> simp [regularPair, Fin.sum_univ_two] <;> ring

/-- **Not every lift of a critical shape is critical**: along the other curve
`(π i/3 + 2 π i, π i/3)` has the shapes of a critical point and is none. -/
theorem not_mem_criticalPoints_eightDatum_lift :
    ![(π : ℂ) * I / 3 + 2 * π * I, π * I / 3] ∉ eightDatum.criticalPoints ∧
      (fun j : Fin 2 => exp (![(π : ℂ) * I / 3 + 2 * π * I, π * I / 3] j)) ∈
        eightDatum.criticalShapes := by
  have he : ∀ j : Fin 2, exp (![(π : ℂ) * I / 3 + 2 * π * I, π * I / 3] j) = regularShape := by
    intro j
    fin_cases j <;> simp [exp_add, exp_two_pi_mul_I] <;> rfl
  refine ⟨fun ⟨Z'', h'', heq⟩ => ?_, ?_⟩
  · have hn : ∀ j, ∃ n : ℤ, Z'' j = π * I / 3 + n * (2 * π * I) := fun j =>
      exp_eq_exp_iff_exists_int.1 <| by
        rw [h'' j, exp_neg, he j, ← one_div, one_sub_one_div_regularShape]
        rfl
    choose n hn using hn
    have h0 := heq 0
    have h1 := heq 1
    simp [eightDatum, goldenPair, Fin.sum_univ_two, hn] at h0 h1
    have hne := two_pi_I_ne_zero
    have e0 : (n 0 : ℂ) + n 1 + 2 = 0 :=
      mul_right_cancel₀ hne (by linear_combination h0)
    have e1 : (n 1 : ℂ) - n 0 - 1 = 0 :=
      mul_right_cancel₀ hne (by linear_combination h1 / 2)
    have e0' : n 0 + n 1 + 2 = 0 := by exact_mod_cast e0
    have e1' : n 1 - n 0 - 1 = 0 := by exact_mod_cast e1
    omega
  · simp only [he]
    exact z_mem_criticalShapes_eightDatum

/-- **The sign of the logarithms counts**: along the other curve the shapes `t` with `t² = t + 1` have
the stationary logarithms `(log t + 2 π i, log t)`, and the opposite vector is not stationary. -/
theorem neg_not_mem_criticalPoints_goldenPair (t : ℂ) (ht : t ^ 2 = t + 1) :
    ![log t + 2 * π * I, log t] ∈ goldenPair.criticalPoints ∧
      -![log t + 2 * π * I, log t] ∉ goldenPair.criticalPoints := by
  have h0 : t ≠ 0 := fun h => by simp [h] at ht
  have e2 : exp (2 * log t) = t ^ 2 := by rw [two_mul, exp_add, exp_log h0, pow_two]
  have hu : 1 - t⁻¹ = (t ^ 2)⁻¹ := by
    field_simp
    linear_combination ht
  refine ⟨⟨![-(2 * log t) - 2 * π * I, -(2 * log t)], fun j => ?_, fun i => ?_⟩, fun h => ?_⟩
  · fin_cases j <;> simp [exp_add, exp_sub, exp_neg, exp_log h0, exp_two_pi_mul_I, e2, hu]
  · fin_cases i <;> simp [goldenPair, Fin.sum_univ_two] <;> ring
  · have he := goldenPair.equation_of_mem_criticalShapes ⟨_, h, fun j => rfl⟩ 0
    simp [goldenPair, Fin.prod_univ_two, zpow_ofNat, exp_add, exp_neg, exp_log h0,
      exp_two_pi_mul_I] at he
    field_simp at he
    exact h0 (by linear_combination (-1 / 4) * he - (t ^ 2 + t + 1) / 4 * ht)

/-- **The sign of the right-hand side counts**: for other quad types, along a longer curve,
`(π i/3, π i/3)` is critical and its negative is not. -/
theorem mem_criticalPoints_turnedEight :
    (fun _ : Fin 2 => (π : ℂ) * I / 3) ∈ turnedEight.criticalPoints ∧
      (fun _ : Fin 2 => -((π : ℂ) * I / 3)) ∉ turnedEight.criticalPoints := by
  have he : exp ((π : ℂ) * I / 3) = regularShape := rfl
  have hs : exp (-((π : ℂ) * I / 3)) = 1 - exp ((π : ℂ) * I / 3) := by
    rw [exp_neg, he, ← one_div]
    linear_combination -one_sub_one_div_regularShape
  refine ⟨⟨fun _ => π * I / 3, fun j => ?_, fun i => ?_⟩, fun ⟨Z'', h'', heq⟩ => ?_⟩
  · rw [hs]
    ring
  · fin_cases i <;> simp [turnedEight, Fin.sum_univ_two]
    ring
  · have hn : ∀ j, ∃ n : ℤ, Z'' j = -((π : ℂ) * I / 3) + n * (2 * π * I) := fun j =>
      exp_eq_exp_iff_exists_int.1 (by rw [h'' j, neg_neg, hs])
    choose n hn using hn
    have h0 := heq 0
    have h1 := heq 1
    simp [turnedEight, Fin.sum_univ_two, hn] at h0 h1
    have hne := two_pi_I_ne_zero
    have e0 : (n 0 : ℂ) + n 1 - 1 = 0 := mul_right_cancel₀ hne (by linear_combination h0 / 2)
    have e1 : (n 0 : ℂ) - n 1 = 0 := mul_right_cancel₀ hne (by linear_combination h1 / 2)
    have e0' : n 0 + n 1 - 1 = 0 := by exact_mod_cast e0
    have e1' : n 0 - n 1 = 0 := by exact_mod_cast e1
    omega

/-- A vector with an entry in `2 π i ℤ`, a shape `1`, is no critical point. -/
theorem not_mem_criticalPoints_of_exp_eq_one {Z : ι → ℂ} {j : ι} (h : exp (Z j) = 1) :
    Z ∉ D.criticalPoints := fun ⟨Z'', h'', _⟩ => by
  have := h'' j
  rw [exp_neg, h, inv_one, sub_self] at this
  exact exp_ne_zero _ this

end NeumannZagierDatum.CriticalPointSanity

end
