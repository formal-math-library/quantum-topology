/-
Tests for the topological recursion in genus zero.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Canon.Combinatorics.Young.Kappa.Sanity
import Canon.Homfly.TorusKnotExpansion.Sanity
import Canon.Lemmas.FurtherTheory.SpectralCurve.TorusKnotAmplitude
import Canon.Lemmas.FurtherTheory.SpectralCurve.TorusKnotAnnulus
import Canon.Lemmas.Homfly.TorusKnot.FramedValue
import Canon.Lemmas.Homfly.TorusKnot.InsertionBase
import Canon.Lemmas.Homfly.TorusKnot.IsExpansion
import Canon.Lemmas.Homfly.TorusKnot.RecursionPotential
import Canon.Lemmas.FurtherNotions.RecursionAiry
import Canon.Lemmas.FurtherNotions.RecursionConjugate
import Canon.Lemmas.FurtherNotions.RecursionCoordinate
import Canon.Lemmas.FurtherNotions.RecursionPole
import Canon.Lemmas.FurtherNotions.RecursionTorusKnot
import Canon.Lemmas.StatementNotions.EynardOrantin.Airy
import Canon.Lemmas.StatementNotions.EynardOrantin.Sphere
import Canon.Lemmas.TopologicalRecursion.Airy
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Canon.Lemmas.TopologicalRecursion.LaurentCoefficient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the recursion in genus zero

* residues of simple and higher poles, of `exp z / z` and of analytic functions; the residue
  of a meromorphic function is the Laurent coefficient of `(z - a)⁻¹`, unique and linear;
* `y z - y w` for linear `dy` and for the derivative of an entire `y`;
* conjugations for `x = s²` and for `x = log (s (2 - s))`; at every ramification point the
  conjugation is an involution, is unique and takes a point to the second one with its value of
  `x`; none at a point where `dx` is not holomorphic with a simple zero;
* the kernel on the Airy curve, and the bracket at the first two stable levels;
* the curves with `y = s + s³` and with two ramification points have invariants, with their
  values of `ω₁,₁`; a `y` that is singular or has `dy = 0` at a ramification point gives none;
* the Airy curve `x = s²`, `y = s` has invariants, and any have `ω₁,₁ = 1/(16 p⁴)`,
  `ω₀,₃ = 1/(2 p₀² p₁² p₂²)` and the `ω₁,₂` and `ω₂,₁` of the intersection numbers;
* on the curve of the framed unknot `ω₁,₁` gives the printed amplitude of genus one;
* the invariants do not depend on the coordinate of the projective line, are analytic off the
  ramification points, and get no residue from a pole of `x`, ramified or not, where `dy` is
  holomorphic and not zero;
* the curve of a torus knot has two ramification points, conjugations and invariants, with the
  printed ramification points, annulus amplitudes and amplitudes of genus one;
* on the sphere the forms of the recursion on a compact Riemann surface are the invariants, and on
  the Airy curve the invariants are its correlation functions;
* the clause on the point at infinity says that `dx` has no zero there; so the Airy curve in the
  coordinate `1 / s` has no invariants;
* the bidifferential is free on the diagonal, the invariants at the ramification points;
* without ramification points the stable invariants vanish; the zero family, a set `R` other
  than the ramification points and a wrong conjugation give no solution.
-/

namespace TopologicalRecursion.Sanity

open Filter
open scoped Topology

/-- The residue of `c / (z - a)` is `c`. -/
theorem hasResidue_pole (c a : ℂ) : HasResidue (fun z => c / (z - a)) a c :=
  (hasCircleResidue_simplePole (g := fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)).hasResidue

/-- A simple pole with coefficient `1` has a residue other than `0`. -/
theorem not_hasResidue_zero : ¬ HasResidue (fun z => 1 / (z - 0)) 0 0 := fun h =>
  zero_ne_one (h.unique (hasResidue_pole 1 0))

/-- A double pole has residue `0`. -/
theorem hasResidue_double (a : ℂ) : HasResidue (fun z => ((z - a) ^ 2)⁻¹) a 0 := by
  simpa using (hasCircleResidue_pow_inv a 2).hasResidue

/-- An entire function has residue `0`. -/
theorem hasResidue_exp (a : ℂ) : HasResidue Complex.exp a 0 :=
  (hasCircleResidue_analytic (Complex.differentiable_exp.analyticAt a)).hasResidue

/-- The residue of `exp z / z` is `1`. -/
theorem hasResidue_exp_div : HasResidue (fun z => Complex.exp z / z) 0 1 := by
  have h := (hasCircleResidue_simplePole (f := fun z => Complex.exp z / z)
    (Complex.differentiable_exp.analyticAt 0) (Eventually.of_forall fun z => by simp)).hasResidue
  simpa using h

/-- For `dy = 2u` the difference is `z² - w²`. -/
theorem valueDiff_linear (z w : ℂ) : valueDiff (fun u => 2 * u) z w = z ^ 2 - w ^ 2 := by
  have h : ∫ t in (0 : ℝ)..1, (2 : ℂ) * (w + (t : ℂ) * (z - w)) = z + w := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
      intervalIntegral.integral_ofReal]
    simp [integral_id]
    ring
  rw [valueDiff, h]
  ring

/-- If `dy` is the derivative of `y`, the difference is `y z - y w`. -/
theorem valueDiff_deriv {y : ℂ → ℂ} (hy : Differentiable ℂ y) (z w : ℂ) :
    valueDiff (deriv y) z w = y z - y w := by
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => y (w + t * (z - w)))
      ((z - w) * deriv y (w + t * (z - w))) t := by
    have h1 : HasDerivAt (fun t : ℂ => w + t * (z - w)) (z - w) t := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (z - w)).const_add w
    exact ((hy _).hasDerivAt.comp _ h1 |>.comp_ofReal).congr_deriv (mul_comm _ _)
  have hc : Continuous fun t : ℝ => (z - w) * deriv y (w + t * (z - w)) := by
    have := hy.contDiff (n := 1) |>.continuous_deriv le_rfl
    fun_prop
  rw [valueDiff, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable 0 1)]
  simp

/-- For `x = s²` the conjugation at `0` is `s ↦ -s`. -/
theorem isDeckInvolution_square : IsDeckInvolution (fun s => 2 * s) 0 fun s => -s :=
  ⟨neg_zero, analyticAt_id.neg, by simp, Eventually.of_forall fun z => by simp, by fun_prop,
    by simp, by simp⟩

/-- The identity is not a conjugation. -/
theorem not_isDeckInvolution_id : ¬ IsDeckInvolution (fun s => 2 * s) 0 id := fun h => by
  have := h.2.2.1
  simp only [deriv_id] at this
  norm_num at this

/-- For `x = log (s (2 - s))` the conjugation at `1` is `s ↦ 2 - s`. -/
theorem isDeckInvolution_log : IsDeckInvolution (fun s => 1 / s - 1 / (2 - s)) 1 fun s => 2 - s :=
  have h2 : HasDerivAt (fun s : ℂ => 1 / s - 1 / (2 - s)) (-2) 1 := by
    simp only [one_div]
    exact ((hasDerivAt_inv (one_ne_zero (α := ℂ))).fun_sub
      (((hasDerivAt_id' (1 : ℂ)).const_sub 2).fun_inv (by norm_num))).congr_deriv (by norm_num)
  ⟨by norm_num, analyticAt_const.sub analyticAt_id, by simp,
    Eventually.of_forall fun z => by simp, by fun_prop (disch := norm_num), by norm_num,
    by rw [h2.deriv]; norm_num⟩

/-- A conjugation of the sheets is an involution near its point. -/
theorem isDeckInvolution_involutive {dx σ : ℂ → ℂ} {a : ℂ} (h : IsDeckInvolution dx a σ) :
    ∀ᶠ z in 𝓝 a, σ (σ z) = z :=
  h.eventually_apply_apply

/-- At each ramification point the conjugation is unique as a germ. -/
theorem isDeckInvolution_unique {dx σ σ' : ℂ → ℂ} {a : ℂ} (h : IsDeckInvolution dx a σ)
    (h' : IsDeckInvolution dx a σ') : ∀ᶠ z in 𝓝 a, σ' z = σ z :=
  h.eventually_eq h'

/-- At a quadratic ramification point of `x` the conjugation is the map, continuous there, that
takes every other point nearby to the second point with the same value of `x`. -/
theorem isDeckInvolution_deriv_iff {x σ : ℂ → ℂ} {a : ℂ} (hx : AnalyticAt ℂ x a)
    (h0 : deriv x a = 0) (h1 : deriv (deriv x) a ≠ 0) : IsDeckInvolution (deriv x) a σ ↔
      σ a = a ∧ ContinuousAt σ a ∧ ∀ᶠ z in 𝓝[≠] a, σ z ≠ z ∧ x (σ z) = x z :=
  FurtherNotions.Recursion.isDeckInvolution_deriv_iff hx h0 h1

/-- The same for a curve given by `log X`: conjugate points are those with the same value of `X`. -/
theorem isDeckInvolution_logDeriv_iff {X σ : ℂ → ℂ} {a : ℂ} (hX : AnalyticAt ℂ X a) (ha : X a ≠ 0)
    (h0 : deriv X a = 0) (h1 : deriv (deriv X) a ≠ 0) : IsDeckInvolution (logDeriv X) a σ ↔
      σ a = a ∧ ContinuousAt σ a ∧ ∀ᶠ z in 𝓝[≠] a, σ z ≠ z ∧ X (σ z) = X z :=
  FurtherNotions.Recursion.isDeckInvolution_logDeriv_iff hX ha h0 h1

/-- Where `dx` vanishes identically there is no conjugation. -/
theorem not_isDeckInvolution_zero : ¬ IsDeckInvolution 0 0 fun s => -s := fun h =>
  h.2.2.2.2.2.2 (by simp)

/-- At a triple ramification point there is no conjugation. -/
theorem not_isDeckInvolution_cube (σ : ℂ → ℂ) : ¬ IsDeckInvolution (fun s => s ^ 2) 0 σ := fun h =>
  h.2.2.2.2.2.2 (by simp)

/-- Away from the zeros of `dx` there is no conjugation. -/
theorem not_isDeckInvolution_const (σ : ℂ → ℂ) : ¬ IsDeckInvolution (fun _ => 1) 0 σ := fun h =>
  one_ne_zero h.2.2.2.2.2.1

/-- At the triple zero of `dx` for `x = s ^ 4` there is no conjugation, although `s ↦ -s` leaves `x`
as it is: four sheets meet there. -/
theorem not_isDeckInvolution_quartic : ¬ IsDeckInvolution (fun s => s ^ 3) 0 fun s => -s := fun h =>
  h.2.2.2.2.2.2 (by simp)

/-- The differential `dx` has to be holomorphic near the point: `s (1 + |s|²)` is odd and has a
simple zero at `0`, but no conjugation there. -/
theorem not_isDeckInvolution_normSq :
    ¬ IsDeckInvolution (fun s => s * (1 + ‖s‖ ^ 2)) 0 fun s => -s := fun h => by
  have hd := h.2.2.2.2.1
  have hp : AnalyticAt ℂ (fun s : ℂ => s * (1 + s ^ 2)) 0 := by fun_prop
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
  have he := (hd.frequently_eq_iff_eventually_eq hp).1
    (hreal.frequently (Eventually.frequently (Eventually.of_forall fun t => by
      simp [← Complex.ofReal_pow])))
  have himag : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((himag.eventually he).and eventually_mem_nhdsWithin).exists
  have ht0 : t ≠ 0 := ht0
  have hI : (t : ℂ) * Complex.I ≠ 0 := by simp [ht0]
  have h2 := mul_left_cancel₀ hI ht
  rw [mul_pow, Complex.I_sq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow] at h2
  have h3 : (2 : ℂ) * (t : ℂ) ^ 2 = 0 := by linear_combination h2
  simp [ht0] at h3

/-- The conjugation for `x = s²` is unique as a germ. -/
theorem isDeckInvolution_square_unique {σ : ℂ → ℂ}
    (h : IsDeckInvolution (fun s => 2 * s) 0 σ) : ∀ᶠ z in 𝓝 0, σ z = -z := by
  obtain ⟨h0, ha, hd, he, -⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (he.and ha.eventually_analyticAt)
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) ε, HasDerivAt (fun w => σ w ^ 2 - w ^ 2) 0 z := by
    intro z hz
    have hz' := hb (Metric.mem_ball.1 hz)
    have h1 : HasDerivAt (fun w => σ w ^ 2 - w ^ 2) (2 * σ z * deriv σ z - 2 * z) z := by
      simpa using (hz'.2.differentiableAt.hasDerivAt.fun_pow 2).fun_sub (hasDerivAt_pow 2 z)
    rwa [hz'.1, sub_self] at h1
  have hconst : ∀ z ∈ Metric.ball (0 : ℂ) ε, σ z ^ 2 - z ^ 2 = 0 := fun z hz => by
    have hsq := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball (0 : ℂ) ε).isPreconnected
      (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hder w hw).deriv) hz (Metric.mem_ball_self hε)
    simpa [h0] using hsq
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), σ z ≠ z := by
    have h1 : HasDerivAt (fun w => σ w - w) (-1 - 1) 0 := by
      simpa [hd] using ha.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id (0 : ℂ))
    filter_upwards [h1.eventually_ne (c := 0) (by norm_num)] with z hz
    exact sub_ne_zero.1 hz
  filter_upwards [Metric.ball_mem_nhds 0 hε, eventually_nhdsWithin_iff.1 hne] with z hz hz'
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using h0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 (hconst z hz)) with h1 | h1
    · exact absurd h1 (hz' hz0)
    · exact h1

/-- On the Airy curve the kernel is `-1 / (4 z (p² - z²))`. -/
theorem kernel_airy {p z : ℂ} (hz : z ≠ 0) (h : p ^ 2 - z ^ 2 ≠ 0) :
    kernel (fun s => 2 * s) (fun _ => 1) p z (-z) = -1 / (4 * z * (p ^ 2 - z ^ 2)) := by
  have h1 : p - z ≠ 0 := fun e => h (by linear_combination (p + z) * e)
  have h2 : p + z ≠ 0 := fun e => h (by linear_combination (p - z) * e)
  simp only [kernel, valueDiff, intervalIntegral.integral_const, sub_zero, one_smul, sub_neg_eq_add,
    mul_one]
  field_simp
  ring

/-- At `g = 1` with one point the bracket is the bidifferential at the two conjugate points. -/
theorem bracket_one_one (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (p : Fin 0 → ℂ) (z w : ℂ) :
    bracket ω 1 p z w = ω 0 2 (Fin.cons z (Fin.cons w p)) := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [bracket, if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one, h,
    Finset.sum_singleton, Finset.sum_singleton, if_pos (Or.inl ⟨rfl, rfl⟩),
    if_pos (Or.inr ⟨rfl, rfl⟩)]
  simp

/-- At `g = 0` with three points the bracket has the two mixed products of bidifferentials. -/
theorem bracket_zero_three {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : ∀ p : Fin 2 → ℂ, p 0 ≠ p 1 → ω 0 2 p = 1 / (p 0 - p 1) ^ 2) (p : Fin 2 → ℂ) (z w : ℂ)
    (hz : ∀ i, z ≠ p i) (hw : ∀ i, w ≠ p i) :
    bracket ω 0 p z w =
      1 / (z - p 0) ^ 2 * (1 / (w - p 1) ^ 2) + 1 / (z - p 1) ^ 2 * (1 / (w - p 0) ^ 2) := by
  classical
  have key : ∀ (k : ℕ) (q : Fin k → ℂ) (u x : ℂ), k = 1 → u ≠ x → (∀ j, q j = x) →
      ω 0 (k + 1) (Fin.cons u q) = 1 / (u - x) ^ 2 := by
    rintro k q u x rfl hux hq
    rw [h _ (by simp [hq, hux])]
    simp [hq]
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  have hsingle : ∀ (i : Fin 2) (J : Finset (Fin 2)) (u : ℂ), J = {i} → u ≠ p i →
      ω 0 (J.card + 1) (Fin.cons u (subTuple p J)) = 1 / (u - p i) ^ 2 := by
    rintro i J u rfl hu'
    exact key _ _ u (p i) (Finset.card_singleton i) hu' fun j => congrArg p
      (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl j))
  rw [bracket, if_pos rfl, Finset.sum_range_one, zero_add, Nat.sub_zero, hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, if_pos (Or.inl ⟨rfl, rfl⟩), if_neg (by decide), if_neg (by decide),
    if_pos (Or.inr ⟨rfl, rfl⟩), hsingle 0 {0} z rfl (hz 0), hsingle 1 {0}ᶜ w (by decide) (hw 1),
    hsingle 1 {1} z rfl (hz 1), hsingle 0 {1}ᶜ w (by decide) (hw 0)]
  ring

/-- Any invariants of the Airy curve have `ω₁,₁ = 1 / (16 p⁴)`. -/
theorem airy_one_one {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) ω)
    {c : ℂ} (hc : c ≠ 0) : ω 1 1 (fun _ => c) = 1 / (16 * c ^ 4) := by
  obtain ⟨v, hv, hval⟩ := h.2.2.2 1 0 (by norm_num) (fun _ => c) (by simp [hc])
  rw [hval, Finset.sum_singleton]
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), c ^ 2 - z ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa using hc)
  have han : AnalyticAt ℂ (fun z => z / (16 * c ^ 4 * (c ^ 2 - z ^ 2))) 0 :=
    analyticAt_id.div (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2)))
      (by simp [hc])
  have hres := ((((hasCircleResidue_pow_inv 0 3).const_mul (1 / (16 * c ^ 2))).add
    ((hasCircleResidue_pow_inv 0 1).const_mul (1 / (16 * c ^ 4)))).add
      (hasCircleResidue_analytic han))
  refine (hv 0 (Finset.mem_singleton_self 0)).unique ?_
  refine HasCircleResidue.hasResidue ?_
  have h2 := hres.congr (g := fun z => kernel (fun s => 2 * s) (fun _ => 1) c z (-z) *
      deriv (fun s : ℂ => -s) z * bracket ω 1 (Fin.tail fun _ => c) z (-z)) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with z (hz : z ≠ 0) hz2
    rw [kernel_airy hz hz2, bracket_one_one,
      h.2.2.1 _ (show (Fin.cons z (Fin.cons (-z) _) : Fin 2 → ℂ) 0 ≠ _ by
        simpa [eq_neg_iff_add_eq_zero, ← two_mul] using hz)]
    simp only [deriv_neg, Fin.cons_zero, Fin.cons_one, sub_zero, pow_one]
    field_simp
    ring)
  simpa using h2

/-- Any invariants of the Airy curve have `ω₀,₃ = 1 / (2 p₀² p₁² p₂²)`. -/
theorem airy_zero_three {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) ω)
    {p : Fin 3 → ℂ} (hp : ∀ i, p i ≠ 0) :
    ω 0 3 p = 1 / (2 * p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 2) := by
  obtain ⟨v, hv, hval⟩ := h.2.2.2 0 2 (by norm_num) p (by simpa using hp)
  rw [hval, Finset.sum_singleton]
  have e1 : ∀ᶠ z in 𝓝 (0 : ℂ), p 0 ^ 2 - z ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa using hp 0)
  have e2 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, z ≠ Fin.tail p i ∧ -z ≠ Fin.tail p i :=
    eventually_all.2 fun i => (eventually_ne_nhds (hp i.succ).symm).and
      ((continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually
        (eventually_ne_nhds (hp i.succ).symm))
  set G : ℂ → ℂ := fun z => (1 / (z - p 1) ^ 2 * (1 / (-z - p 2) ^ 2) +
    1 / (z - p 2) ^ 2 * (1 / (-z - p 1) ^ 2)) / (4 * (p 0 ^ 2 - z ^ 2)) with hG
  have han : AnalyticAt ℂ G 0 := by
    have a : ∀ i, AnalyticAt ℂ (fun z : ℂ => 1 / (z - p i) ^ 2) 0 := fun i =>
      analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2) (by simp [hp i])
    have b : ∀ i, AnalyticAt ℂ (fun z : ℂ => 1 / (-z - p i) ^ 2) 0 := fun i =>
      analyticAt_const.div ((analyticAt_id.neg.sub analyticAt_const).pow 2) (by simp [hp i])
    exact (((a 1).mul (b 2)).add ((a 2).mul (b 1))).div
      (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))) (by simp [hp 0])
  have hres := hasCircleResidue_simplePole (f := fun z => kernel (fun s => 2 * s) (fun _ => 1)
      (p 0) z (-z) * deriv (fun s : ℂ => -s) z * bracket ω 0 (Fin.tail p) z (-z)) han (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds e1,
      mem_nhdsWithin_of_mem_nhds e2] with z (hz : z ≠ 0) hz2 hz3
    rw [kernel_airy hz hz2, bracket_zero_three h.2.2.1 _ _ _ (fun i => (hz3 i).1)
      (fun i => (hz3 i).2), hG]
    simp only [deriv_neg, Fin.tail, sub_zero]
    have : (Fin.succ 0 : Fin 3) = 1 ∧ (Fin.succ 1 : Fin 3) = 2 := ⟨rfl, rfl⟩
    rw [this.1, this.2]
    generalize 1 / (z - p 1) ^ 2 * (1 / (-z - p 2) ^ 2) = A
    generalize 1 / (z - p 2) ^ 2 * (1 / (-z - p 1) ^ 2) = B
    field_simp)
  rw [(hv 0 (Finset.mem_singleton_self 0)).unique hres.hasResidue, hG]
  have := hp 0; have := hp 1; have := hp 2
  simp only [zero_sub, neg_zero, neg_sq, zero_pow two_ne_zero, sub_zero]
  field_simp
  ring

/-- Any invariants of the Airy curve have
`ω₁,₂(p, q) = (5 p⁴ + 3 p² q² + 5 q⁴) / (32 p⁶ q⁶)`. -/
theorem airy_one_two {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) ω) {p q : ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ω 1 2 ![p, q] = (5 * p ^ 4 + 3 * p ^ 2 * q ^ 2 + 5 * q ^ 4) / (32 * p ^ 6 * q ^ 6) := by
  have h11 : ∀ {c : ℂ}, c ≠ 0 → ω 1 1 ![c] = 1 / (16 * c ^ 4) := fun {c} hc => by
    rw [← airy_one_one h hc, Matrix.vec_single_eq_const]
  obtain ⟨v, hv, hval⟩ := h.2.2.2 1 1 (by norm_num) ![p, q] fun i => by fin_cases i <;> simpa
  rw [hval, Finset.sum_singleton]
  refine (hv 0 (Finset.mem_singleton_self 0)).unique (HasCircleResidue.hasResidue
    ((FurtherNotions.Recursion.hasCircleResidue_one_two hp hq).congr ?_))
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), (p ^ 2 - z ^ 2) * (q ^ 2 - z ^ 2) ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp [hp, hq])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with z (hz : z ≠ 0) hz2
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hz2
  have h5 : z ≠ q := fun e => h4 (by rw [e, sub_self])
  have h6 : -z ≠ q := fun e => h4 (by rw [← e]; ring)
  have ht : Fin.tail ![p, q] 0 = q := rfl
  rw [Matrix.cons_val_zero, kernel_airy hz h3, FurtherNotions.Recursion.bracket_one_two, ht, h11 hz,
    h11 (neg_ne_zero.2 hz), h.2.2.1 _ h5, h.2.2.1 _ h6,
    airy_zero_three h fun i => by fin_cases i <;> simp [hz, hq]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, deriv_neg]
  ring

/-- The Airy curve has invariants, with `ω₁,₁(2) = 1/256` and `ω₀,₃(1,1,1) = 1/2`. -/
theorem exists_airy_invariants : ∃ ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ,
    IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) ω ∧
      ω 1 1 (fun _ => 2) = 1 / 256 ∧ ω 0 3 (fun _ => 1) = 1 / 2 := by
  refine ⟨Airy.invariant, Airy.isGenusZeroInvariants, ?_, ?_⟩
  · rw [airy_one_one Airy.isGenusZeroInvariants two_ne_zero]
    norm_num
  · rw [airy_zero_three Airy.isGenusZeroInvariants (fun _ => one_ne_zero)]
    norm_num

/-- **Higher values**: the Airy curve has invariants with these `ω₀,₃`, `ω₁,₁`, `ω₁,₂` and `ω₂,₁`,
the generating functions of the intersection numbers of `ψ`-classes: `105 / 1024` is `9!! / 8` times
`⟨τ₄⟩ = 1 / 1152` in genus two. -/
theorem exists_airy_values : ∃ ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ,
    IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) ω ∧
      ∀ p q r : ℂ, p ≠ 0 → q ≠ 0 → r ≠ 0 →
        ω 0 3 ![p, q, r] = 1 / (2 * p ^ 2 * q ^ 2 * r ^ 2) ∧
        ω 1 1 ![p] = 1 / (16 * p ^ 4) ∧
        ω 1 2 ![p, q] = (5 * p ^ 4 + 3 * p ^ 2 * q ^ 2 + 5 * q ^ 4) / (32 * p ^ 6 * q ^ 6) ∧
        ω 2 1 ![p] = 105 / (1024 * p ^ 10) := by
  have h := Airy.isGenusZeroInvariants
  have h11 : ∀ {c : ℂ}, c ≠ 0 → Airy.invariant 1 1 ![c] = 1 / (16 * c ^ 4) := fun {c} hc => by
    rw [← airy_one_one h hc, Matrix.vec_single_eq_const]
  refine ⟨_, h, fun p q r hp hq hr =>
    ⟨airy_zero_three h fun i => by fin_cases i <;> simpa, h11 hp, airy_one_two h hp hq, ?_⟩⟩
  obtain ⟨v, hv, hval⟩ := h.2.2.2 2 0 (by norm_num) ![p] fun _ => by simpa
  rw [hval, Finset.sum_singleton]
  refine (hv 0 (Finset.mem_singleton_self 0)).unique (HasCircleResidue.hasResidue
    ((FurtherNotions.Recursion.hasCircleResidue_two_one hp).congr ?_))
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), p ^ 2 - z ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp [hp])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with z (hz : z ≠ 0) hz2
  rw [Matrix.cons_val_zero, kernel_airy hz hz2, FurtherNotions.Recursion.bracket_two_one, h11 hz,
    h11 (neg_ne_zero.2 hz), airy_one_two h hz (neg_ne_zero.2 hz)]
  simp only [deriv_neg]
  field_simp
  ring

/-- **The point at infinity**: the condition there says that `dx`, which is
`-dx(1 / w) dw / w²` in the coordinate `w = 1 / s`, has no zero at `w = 0`. -/
theorem not_tendsto_iff_meromorphicOrderAt {dx : ℂ → ℂ} (h : MeromorphicAt (fun w => dx w⁻¹) 0) :
    ¬ Tendsto (fun s => s ^ 2 * dx s) (Bornology.cobounded ℂ) (𝓝 0) ↔
      meromorphicOrderAt (fun w => -dx w⁻¹ / w ^ 2) 0 ≤ 0 := by
  rw [← not_lt, ← tendsto_zero_iff_meromorphicOrderAt_pos (h.fun_neg.fun_div (by fun_prop)),
    not_iff_not,
    ← inv_nhdsNE_zero, ← Filter.map_inv, tendsto_map'_iff]
  have : (fun w : ℂ => -dx w⁻¹ / w ^ 2) = fun w => -((fun s => s ^ 2 * dx s) ∘ Inv.inv) w :=
    funext fun w => by simp [div_eq_mul_inv, mul_comm]
  rw [this, ← tendsto_neg_iff (a := (0 : ℂ)), neg_zero]

/-- **The Airy curve in the coordinate `1 / s`**, where its ramification point lies at infinity, is
no curve in the sense of the definition. -/
theorem not_isGenusZeroInvariants_infinity (dy : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)
    (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) :
    ¬ IsGenusZeroInvariants (fun s => -2 / s ^ 3) dy R σ ω := fun h => h.1.2.2 <| by
  refine ((tendsto_inv₀_cobounded (α := ℂ)).const_mul (-2)).congr' ?_ |>.trans (by simp)
  filter_upwards [Bornology.eventually_ne_cobounded 0] with s hs
  field_simp

/-- Without ramification points the stable invariants vanish. -/
theorem eq_zero_of_empty {dx dy : ℂ → ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants dx dy ∅ σ ω) {g n : ℕ} (hn : 2 ≤ 2 * g + n) (p : Fin (n + 1) → ℂ) :
    ω g (n + 1) p = 0 := by
  obtain ⟨v, -, hv⟩ := h.2.2.2 g n hn p (by simp)
  simpa using hv

/-- At coinciding arguments, the pole of the bidifferential, any value is allowed. -/
theorem exists_diagonal_value (v : ℂ) : ∃ ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ,
    IsGenusZeroInvariants (fun _ => 1) 0 ∅ (fun _ s => s) ω ∧ ω 0 2 (fun _ => 1) = v := by
  refine ⟨fun g n p => if hn : g = 0 ∧ n = 2 then
    (if p ⟨0, by omega⟩ = p ⟨1, by omega⟩ then v
      else 1 / (p ⟨0, by omega⟩ - p ⟨1, by omega⟩) ^ 2) else 0,
    ⟨⟨by simp, by simp, FurtherNotions.not_tendsto_cobounded_zero 1 fun s hs => by simpa using hs⟩,
      by simp, fun p hp => ?_, fun g n hgn p _ => ⟨0, by simp, ?_⟩⟩, ?_⟩
  · simp [hp]
  · rw [Finset.sum_empty]
    exact dif_neg (by omega)
  · simp

/-- At arguments among the ramification points, poles of the invariants, any value is allowed. -/
theorem exists_ramification_value (v : ℂ) : ∃ ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ,
    IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) ω ∧
      ω 1 1 (fun _ => 0) = v ∧ ω 0 3 ![1, 0, 0] = v := by
  classical
  let ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ := fun g n p =>
    if (∃ i, p i = 0) ∧ n ≠ 2 then v else Airy.invariant g n p
  have hω (g n : ℕ) (p : Fin n → ℂ) (hp : ∀ i, p i ≠ 0) : ω g n p = Airy.invariant g n p :=
    if_neg fun h => h.1.elim fun i hi => hp i hi
  have hA := Airy.isGenusZeroInvariants
  refine ⟨ω, ⟨hA.1, hA.2.1, fun p hp => (if_neg fun h => h.2 rfl).trans (hA.2.2.1 p hp),
    fun g n hgn p hp => ?_⟩, if_pos ⟨⟨0, rfl⟩, by norm_num⟩, if_pos ⟨⟨1, rfl⟩, by norm_num⟩⟩
  obtain ⟨u, hu, hs⟩ := hA.2.2.2 g n hgn p hp
  have hp' : ∀ i, p i ≠ 0 := fun i => by simpa using hp i
  refine ⟨u, fun a ha => ?_, (hω _ _ p hp').trans hs⟩
  obtain rfl := Finset.mem_singleton.1 ha
  refine (hu 0 ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine congrArg _ (circleIntegral.integral_congr hr.le fun z hz => ?_)
  have hz : z ≠ 0 := fun h => hr.ne (by simpa [h] using hz)
  have hb : bracket ω g (Fin.tail p) z (-z) = bracket Airy.invariant g (Fin.tail p) z (-z) := by
    have hc {k : ℕ} {q : Fin k → ℂ} (hq : ∀ i, q i ≠ 0) {c : ℂ} (hc : c ≠ 0) :
        ∀ i, Fin.cons (α := fun _ => ℂ) c q i ≠ 0 := Fin.cases hc hq
    have ht : ∀ i, Fin.tail p i ≠ 0 := fun i => hp' _
    have hs (J : Finset (Fin n)) : ∀ i, subTuple (Fin.tail p) J i ≠ 0 := fun i => ht _
    unfold bracket
    rw [hω _ _ _ (hc (hc ht (neg_ne_zero.2 hz)) hz)]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun J _ => ?_)
    rw [hω _ _ _ (hc (hs J) hz), hω _ _ _ (hc (hs Jᶜ) (neg_ne_zero.2 hz))]
  simp only [hb]

/-- The zero family is not a solution. -/
theorem not_isGenusZeroInvariants_zero (dx dy : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ) :
    ¬ IsGenusZeroInvariants dx dy R σ fun _ _ _ => 0 := fun h => by
  have := h.2.2.1 ![1, 0] (by simp)
  norm_num at this

/-- A further point among the ramification points gives no solution. -/
theorem not_isGenusZeroInvariants_insert (σ : ℂ → ℂ → ℂ) (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) :
    ¬ IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0, 1} σ ω := fun h => by
  have := ((h.1.1 1).1 (by simp)).2
  norm_num at this

/-- A missing ramification point gives no solution. -/
theorem not_isGenusZeroInvariants_empty (σ : ℂ → ℂ → ℂ) (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) :
    ¬ IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) ∅ σ ω := fun h =>
  Finset.notMem_empty (0 : ℂ) ((h.1.1 0).2 ⟨by fun_prop, by simp⟩)

/-- A wrong conjugation gives no solution. -/
theorem not_isGenusZeroInvariants_id (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) :
    ¬ IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => s) ω := fun h =>
  not_isDeckInvolution_id (h.2.1 0 (Finset.mem_singleton_self 0))

/-- A meromorphic function is a principal part plus an analytic function, and the coefficient of
`(z - a)⁻¹` is its residue and no other number is. -/
theorem hasResidue_laurent {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) :
    ∃ (N : ℕ) (c : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h a ∧
      (∀ᶠ z in 𝓝[≠] a,
        f z = (∑ k ∈ Finset.range (N + 1), c k * ((z - a) ^ (k + 1))⁻¹) + h z) ∧
      ∀ v, HasResidue f a v ↔ v = c 0 :=
  hasResidue_iff_laurentCoefficient hf

/-- The residue of `g z / (z - a) ^ (n + 1)` is the Taylor coefficient of `g`. -/
theorem hasResidue_taylor {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (n : ℕ) :
    HasResidue (fun z => g z / (z - a) ^ (n + 1)) a (iteratedDeriv n g a / n.factorial) :=
  hasResidue_div_pow hg n

/-- A function has at most one residue, and residues of meromorphic functions are linear. -/
theorem hasResidue_unique_linear {f g : ℂ → ℂ} {a v w : ℂ} :
    (∀ v', HasResidue f a v → HasResidue f a v' → v = v') ∧
      (MeromorphicAt f a → MeromorphicAt g a → ∀ b : ℂ, HasResidue f a v → HasResidue g a w →
        HasResidue (fun z => f z + b * g z) a (v + b * w)) :=
  ⟨fun _ h h' => h.unique h', fun hf hg b hv hw => hasResidue_add_const_mul hf hg b hv hw⟩

/-- The residue of a function, if it has one, is the number `TopologicalRecursion.residue`. -/
theorem residue_eq {f : ℂ → ℂ} {a v : ℂ} (h : HasResidue f a v) : residue f a = v :=
  h.limUnder_eq

/-- For `dy = 1 + 3 u²` the difference of `y = u + u³` at conjugate points is `2z + 2z³`. -/
theorem valueDiff_cubic (z : ℂ) :
    valueDiff (fun u => 1 + 3 * u ^ 2) z (-z) = 2 * z + 2 * z ^ 3 := by
  have h : ∫ t in (0 : ℝ)..1, (1 + 3 * (-z + (t : ℂ) * (z - -z)) ^ 2 : ℂ) = 1 + z ^ 2 := by
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 + 3 * z ^ 2) * (t : ℂ) - 6 * z ^ 2 * (t : ℂ) ^ 2 +
          4 * z ^ 2 * (t : ℂ) ^ 3) (1 + 3 * (-z + (t : ℂ) * (z - -z)) ^ 2) t := fun t _ => by
      have h : HasDerivAt (fun u : ℂ => (1 + 3 * z ^ 2) * u - 6 * z ^ 2 * u ^ 2 + 4 * z ^ 2 * u ^ 3)
          (1 + 3 * (-z + (t : ℂ) * (z - -z)) ^ 2) t :=
        ((((hasDerivAt_id' (t : ℂ)).const_mul (1 + 3 * z ^ 2)).fun_sub
          ((hasDerivAt_pow 2 (t : ℂ)).const_mul (6 * z ^ 2))).fun_add
            ((hasDerivAt_pow 3 (t : ℂ)).const_mul (4 * z ^ 2))).congr_deriv (by push_cast; ring)
      exact h.comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    push_cast
    ring
  rw [valueDiff, h]
  ring

/-- The conjugation of `x = s²` gives this ramification set for `dx = 2 s`. -/
theorem mem_singleton_zero_iff (a : ℂ) :
    a ∈ ({0} : Finset ℂ) ↔ AnalyticAt ℂ (fun s : ℂ => 2 * s) a ∧ (fun s : ℂ => 2 * s) a = 0 := by
  simpa using fun _ => (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 2 * s) a)

/-- On the curve `x = s²`, `y = s + s³`, whose `dy` is not constant, the invariants exist and any
have `ω₁,₁ = (1/c⁴ - 1/c²) / 16`. -/
theorem cubic_one_one :
    (∃ ω, IsGenusZeroInvariants (fun s => 2 * s) (fun s => 1 + 3 * s ^ 2) {0} (fun _ s => -s) ω) ∧
      ∀ ω, IsGenusZeroInvariants (fun s => 2 * s) (fun s => 1 + 3 * s ^ 2) {0} (fun _ s => -s) ω →
        ∀ c : ℂ, c ≠ 0 → ω 1 1 (fun _ => c) = (1 / c ^ 4 - 1 / c ^ 2) / 16 := by
  refine ⟨⟨_, isGenusZeroInvariants_pointInvariant (fun a _ => by fun_prop) (fun a _ => by fun_prop)
    (fun a ha => by obtain rfl := Finset.mem_singleton.1 ha; exact isDeckInvolution_square)
    mem_singleton_zero_iff (fun a ha => by obtain rfl := Finset.mem_singleton.1 ha; simp)
    Airy.isGenusZeroInvariants.1.2.2⟩, fun ω h c hc => ?_⟩
  obtain ⟨v, hv, hval⟩ := h.2.2.2 1 0 (by norm_num) (fun _ => c) (by simp [hc])
  rw [hval, Finset.sum_singleton]
  set K : ℂ := (1 / c ^ 4 - 1 / c ^ 2) / 16 with hK
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), (c ^ 2 - z ^ 2) * (1 + z ^ 2) ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa using hc)
  have han : AnalyticAt ℂ (fun z => z * (c ^ 2 + (1 - c ^ 2) ^ 2 + (1 - c ^ 2) * z ^ 2) /
      (16 * c ^ 4 * ((c ^ 2 - z ^ 2) * (1 + z ^ 2)))) 0 := by
    fun_prop (disch := simp [hc])
  have hres := ((((hasCircleResidue_pow_inv 0 3).const_mul (1 / (16 * c ^ 2))).add
    ((hasCircleResidue_pow_inv 0 1).const_mul K)).add (hasCircleResidue_analytic han))
  refine (hv 0 (Finset.mem_singleton_self 0)).unique ?_
  refine HasCircleResidue.hasResidue ?_
  have h2 := hres.congr (g := fun z => kernel (fun s => 2 * s) (fun s => 1 + 3 * s ^ 2) c z (-z) *
      deriv (fun s : ℂ => -s) z * bracket ω 1 (Fin.tail fun _ => c) z (-z)) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with z (hz : z ≠ 0) hz2
    obtain ⟨hz3, hz4⟩ := mul_ne_zero_iff.1 hz2
    have hz5 : c - z ≠ 0 := fun e => hz3 (by linear_combination (c + z) * e)
    have hz6 : c + z ≠ 0 := fun e => hz3 (by linear_combination (c - z) * e)
    rw [kernel, valueDiff_cubic, bracket_one_one,
      h.2.2.1 _ (show (Fin.cons z (Fin.cons (-z) _) : Fin 2 → ℂ) 0 ≠ _ by
        simpa [eq_neg_iff_add_eq_zero, ← two_mul] using hz)]
    simp only [deriv_neg, Fin.cons_zero, Fin.cons_one, sub_zero, pow_one, sub_neg_eq_add, hK]
    rw [show 2 * z + 2 * z ^ 3 = 2 * z * (1 + z ^ 2) by ring]
    field_simp
    ring)
  simpa using h2

/-- The curve `x = s + 1/s`, `y = s` has two ramification points, `1` and `-1`; its invariants
exist and any have `ω₁,₁(2) = 8/81`, the sum of the residues at both. -/
theorem two_points_one_one :
    (∃ ω, IsGenusZeroInvariants (fun s => 1 - 1 / s ^ 2) (fun _ => 1) {1, -1}
      (fun _ s => s⁻¹) ω) ∧
    ∀ ω, IsGenusZeroInvariants (fun s => 1 - 1 / s ^ 2) (fun _ => 1) {1, -1} (fun _ s => s⁻¹) ω →
      ω 1 1 (fun _ => 2) = 8 / 81 := by
  have hmem : ∀ a : ℂ, a ∈ ({1, -1} : Finset ℂ) → a ≠ 0 ∧ a ^ 2 = 1 := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · simp
    · obtain rfl := Finset.mem_singleton.1 ha
      simp
  have hdx : ∀ a : ℂ, a ≠ 0 → AnalyticAt ℂ (fun s : ℂ => 1 - 1 / s ^ 2) a := fun a ha => by
    fun_prop (disch := simp [ha])
  have hdeck : ∀ a ∈ ({1, -1} : Finset ℂ),
      IsDeckInvolution (fun s : ℂ => 1 - 1 / s ^ 2) a fun s => s⁻¹ := fun a ha => by
    obtain ⟨h0, h2⟩ := hmem a ha
    have hd : HasDerivAt (fun s : ℂ => 1 - 1 / s ^ 2) (2 / a ^ 3) a := by
      simp only [one_div]
      exact (((hasDerivAt_pow 2 a).fun_inv (pow_ne_zero 2 h0)).const_sub 1).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp)
    refine ⟨inv_eq_of_mul_eq_one_right (by rwa [← sq]), analyticAt_inv h0,
      by rw [(hasDerivAt_inv h0).deriv, h2]; norm_num, ?_, hdx a h0, by simp [h2],
      by rw [hd.deriv]; simp [h0]⟩
    filter_upwards [eventually_ne_nhds h0] with z hz
    rw [(hasDerivAt_inv hz).deriv]
    field_simp
    ring
  have hR : ∀ a : ℂ, a ∈ ({1, -1} : Finset ℂ) ↔
      AnalyticAt ℂ (fun s : ℂ => 1 - 1 / s ^ 2) a ∧ (fun s : ℂ => 1 - 1 / s ^ 2) a = 0 := by
    intro a
    refine ⟨fun ha => ⟨hdx a (hmem a ha).1, by simp [(hmem a ha).2]⟩, fun h => ?_⟩
    have h2 : a ^ 2 = 1 := by
      have h3 : 1 - (a ^ 2)⁻¹ = 0 := by simpa only [one_div] using h.2
      exact inv_eq_one.1 (sub_eq_zero.1 h3).symm
    simpa [sq_eq_one_iff] using h2
  refine ⟨⟨_, isGenusZeroInvariants_pointInvariant (fun a ha => hdx a (hmem a ha).1)
    (fun a _ => by fun_prop) hdeck hR (fun _ _ => one_ne_zero)
    (FurtherNotions.not_tendsto_cobounded_zero 2 fun s hs => ?_)⟩, fun ω h => ?_⟩
  · have hs0 : s ≠ 0 := norm_pos_iff.1 (two_pos.trans_le hs)
    have h := norm_sub_norm_le (s ^ 2) 1
    rw [norm_one, norm_pow] at h
    rw [mul_sub, mul_one_div_cancel (pow_ne_zero 2 hs0), mul_one]
    nlinarith
  obtain ⟨v, hv, hval⟩ := h.2.2.2 1 0 (by norm_num) (fun _ => 2) (fun _ => by norm_num)
  have key : ∀ (a x y w : ℂ) (N D : ℂ → ℂ), a ∈ ({1, -1} : Finset ℂ) → AnalyticAt ℂ N a →
      AnalyticAt ℂ D a → D a ≠ 0 →
      (∀ z, z ≠ a → z ≠ 0 → z ^ 2 ≠ 1 → (2 * z - 1 : ℂ) ≠ 0 → (2 - z : ℂ) ≠ 0 →
        x * ((z - a) ^ 3)⁻¹ + y * ((z - a) ^ 2)⁻¹ + w * ((z - a) ^ 1)⁻¹ + N z / D z =
          z ^ 3 / (2 * (2 * z - 1) * (2 - z) * (z ^ 2 - 1) ^ 3)) →
      v a = w := by
    intro a x y w N D ha hN hD hD0 hid
    refine (hv a ha).unique (HasCircleResidue.hasResidue ?_)
    obtain ⟨h0, h2⟩ := hmem a ha
    have hres := ((((hasCircleResidue_pow_inv a 3).const_mul x).add
      ((hasCircleResidue_pow_inv a 2).const_mul y)).add
      ((hasCircleResidue_pow_inv a 1).const_mul w)).add (hasCircleResidue_analytic (hN.div hD hD0))
    have hne : ∀ᶠ z in 𝓝 a, z ≠ 0 ∧ (2 * z - 1 : ℂ) ≠ 0 ∧ (2 - z : ℂ) ≠ 0 := by
      refine (eventually_ne_nhds h0).and
        (((Continuous.continuousAt (by fun_prop)).eventually_ne ?_).and
          ((Continuous.continuousAt (by fun_prop)).eventually_ne ?_)) <;>
      rcases Finset.mem_insert.1 ha with rfl | ha' <;>
      first
      | (norm_num; done)
      | (obtain rfl := Finset.mem_singleton.1 ha'; norm_num)
    have hsq : ∀ᶠ z in 𝓝[≠] a, z ^ 2 ≠ 1 := by
      have hd : HasDerivAt (fun z : ℂ => z ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
      exact hd.eventually_ne (c := 1) (mul_ne_zero two_ne_zero h0)
    have hgoal : HasCircleResidue (fun z =>
        kernel (fun s : ℂ => 1 - 1 / s ^ 2) (fun _ => 1) 2 z z⁻¹ * deriv (fun s : ℂ => s⁻¹) z *
        bracket ω 1 (Fin.tail fun _ : Fin 1 => (2 : ℂ)) z z⁻¹) a
        (x * (if (3 : ℕ) = 1 then 1 else 0) + y * (if (2 : ℕ) = 1 then 1 else 0) +
          w * (if (1 : ℕ) = 1 then 1 else 0) + 0) := by
      refine hres.congr ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne, hsq]
        with z (hza : z ≠ a) ⟨hz0, hz1, hz2⟩ hz3
      rw [Pi.div_apply, hid z hza hz0 hz3 hz1 hz2, bracket_one_one,
        h.2.2.1 _ (show (Fin.cons z (Fin.cons z⁻¹ _) : Fin 2 → ℂ) 0 ≠ _ by
          simp only [Fin.cons_zero, Fin.cons_one]
          exact fun e => hz3 (by rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ hz0))]
      simp only [kernel, valueDiff, intervalIntegral.integral_const, sub_zero, one_smul, mul_one,
        (hasDerivAt_inv hz0).deriv, Fin.cons_zero, Fin.cons_one]
      have e1 : z * 2 - 1 ≠ 0 := by rwa [mul_comm]
      have e2 : z ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hz3
      field_simp
      ring
    simpa using hgoal
  rw [hval, Finset.sum_pair (by norm_num),
    key 1 (1 / 16) (1 / 32) (3 / 32)
      (fun z => -3 / 4 + 33 / 16 * (z - 1) + 33 / 8 * (z - 1) ^ 2 + 35 / 16 * (z - 1) ^ 3 +
        3 / 8 * (z - 1) ^ 4)
      (fun z => (2 * z - 1) * (4 - 2 * z) * (z + 1) ^ 3) (Finset.mem_insert_self _ _)
      (by fun_prop) (by fun_prop) (by norm_num) ?_,
    key (-1) (-1 / 144) (1 / 288) (13 / 2592)
      (fun z => 13 / 36 - 1153 / 1296 * (z + 1) + 151 / 216 * (z + 1) ^ 2 -
        85 / 432 * (z + 1) ^ 3 + 13 / 648 * (z + 1) ^ 4)
      (fun z => (2 * z - 1) * (4 - 2 * z) * (z - 1) ^ 3)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (by fun_prop) (by fun_prop) (by norm_num) ?_]
  · norm_num
  all_goals
    intro z _ _ hz2 hz3 hz4
    have e1 : z - 1 ≠ 0 := sub_ne_zero.2 fun e => hz2 (by simp [e])
    have e2 : z + 1 ≠ 0 := fun e => hz2 (by rw [eq_neg_of_add_eq_zero_left e]; ring)
    have e3 : z * 2 - 1 ≠ 0 := by rwa [mul_comm]
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring,
      show (4 : ℂ) - 2 * z = 2 * (2 - z) by ring]
    try simp only [sub_neg_eq_add]
    field_simp
    ring

/-- Where `dy` vanishes at a ramification point, or `y` is not regular there, nothing qualifies:
the recursion kernel would be no kernel. -/
theorem not_isGenusZeroInvariants_irregular {dy : ℂ → ℂ} (hy : AnalyticAt ℂ dy 0 → dy 0 = 0)
    (σ : ℂ → ℂ → ℂ) (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) :
    ¬ IsGenusZeroInvariants (fun s => 2 * s) dy {0} σ ω := fun h =>
  have h0 := h.1.2.1 0 (Finset.mem_singleton_self 0)
  h0.2 (hy h0.1)

/-- Any two families of invariants of a curve agree in the stable range, off the ramification
points. -/
theorem eq_of_isGenusZeroInvariants {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω ω' : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω)
    (h' : IsGenusZeroInvariants dx dy R σ ω') {g n : ℕ} (hn : 2 ≤ 2 * g + n)
    {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R) : ω g (n + 1) p = ω' g (n + 1) p :=
  h.apply_eq h' (fun _ _ => EventuallyEq.rfl) g n (by omega) p hp fun e => absurd e (by omega)

/-- **Another coordinate** of the projective line: the invariants of one curve in two coordinates,
the first of them `(α s + β) / (γ s + δ)` in terms of the second, are the same differentials, if no
ramification point lies at infinity in one of the two. -/
theorem invariants_mobius {dx dy dx' dy' : ℂ → ℂ} {R R' : Finset ℂ} {σ σ' : ℂ → ℂ → ℂ}
    {ω ω' : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω)
    (h' : IsGenusZeroInvariants dx' dy' R' σ' ω') {α β γ δ : ℂ} (hdet : α * δ - β * γ ≠ 0)
    (hdx : ∀ s, γ * s + δ ≠ 0 →
      dx' s = dx ((α * s + β) / (γ * s + δ)) * ((α * δ - β * γ) / (γ * s + δ) ^ 2))
    (hdy : ∀ s, γ * s + δ ≠ 0 →
      dy' s = dy ((α * s + β) / (γ * s + δ)) * ((α * δ - β * γ) / (γ * s + δ) ^ 2))
    (hR : ∀ a ∈ R, α - γ * a ≠ 0) (hR' : ∀ a ∈ R', γ * a + δ ≠ 0) {g n : ℕ} (hgn : 2 ≤ 2 * g + n)
    {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R') (hpole : ∀ i, γ * p i + δ ≠ 0) :
    ω' g (n + 1) p = (∏ i, (α * δ - β * γ) / (γ * p i + δ) ^ 2) *
      ω g (n + 1) fun i => (α * p i + β) / (γ * p i + δ) := by
  have hd : ∀ s, γ * s + δ ≠ 0 → deriv (FurtherNotions.Recursion.mobius α β γ δ) s =
      (α * δ - β * γ) / (γ * s + δ) ^ 2 := fun s hs =>
    (FurtherNotions.Recursion.hasDerivAt_mobius hs).deriv
  rw [FurtherNotions.Recursion.apply_mobius h h' hdet (fun s hs => (hd s hs).symm ▸ hdx s hs)
    (fun s hs => (hd s hs).symm ▸ hdy s hs) hR hR' g n (by omega) p hp hpole
    fun e => absurd e (by omega), Finset.prod_congr rfl fun i _ => hd (p i) (hpole i)]
  rfl

/-- **Poles of `x`** need not be in `R`: where `dx` has a pole of order two or more, as at a
ramified pole of `x`, and `dy` is holomorphic and not zero, the recursion has no residue. -/
theorem hasResidue_pole_of_x {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω) {a : ℂ} {k : ℕ}
    (hk : 2 ≤ k) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u a) (hua : u a ≠ 0)
    (hdx : ∀ᶠ z in 𝓝[≠] a, dx z = u z / (z - a) ^ k) (ha : a ∉ R) (hdy : AnalyticAt ℂ dy a)
    (hya : dy a ≠ 0) {s : ℂ → ℂ} (hs : AnalyticAt ℂ s a) (hsa : s a = a) (hs' : deriv s a = -1)
    (g : ℕ) {n : ℕ} {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R) (hpa : ∀ i, a ≠ p i) :
    HasResidue (fun z => kernel dx dy (p 0) z (s z) * deriv s z *
      bracket ω g (Fin.tail p) z (s z)) a 0 :=
  FurtherNotions.Recursion.hasResidue_pole h ha hk hu hua hdx hdy hya hs hsa hs' g hp hpa

/-- The stable invariants are analytic in every argument off the ramification points. -/
theorem analyticAt_invariants {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω) {g n : ℕ}
    (hgn : 2 ≤ 2 * g + n) {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R) (j : Fin (n + 1)) :
    AnalyticAt ℂ (fun z => ω g (n + 1) (Function.update p j z)) (p j) :=
  FurtherNotions.Recursion.analyticAt_apply h hgn (fun i => by
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      fun_prop
    · simpa [Function.update_of_ne hi] using analyticAt_const) (by simpa using hp)

/-- The conjugation of `x = (u / (1 - u))²` at `0`. -/
theorem isDeckInvolution_pole :
    IsDeckInvolution (fun u => 2 * u / (1 - u) ^ 3) 0 fun u => u / (2 * u - 1) := by
  have hd : ∀ z : ℂ, 2 * z - 1 ≠ 0 → HasDerivAt (fun u : ℂ => u / (2 * u - 1))
      (-1 / (2 * z - 1) ^ 2) z := fun z hz => by
    refine ((hasDerivAt_id' z).fun_div (((hasDerivAt_id' z).const_mul 2).sub_const 1)
      hz).congr_deriv ?_
    congr 1
    ring
  have hx : HasDerivAt (fun u : ℂ => 2 * u / (1 - u) ^ 3) 2 0 := by
    refine (((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_div
      (((hasDerivAt_id' (0 : ℂ)).const_sub 1).fun_pow 3) (by norm_num)).congr_deriv ?_
    norm_num
  refine ⟨by simp, by fun_prop (disch := norm_num),
    by rw [(hd 0 (by norm_num)).deriv]; norm_num, ?_, by fun_prop (disch := norm_num), by simp,
    by rw [hx.deriv]; norm_num⟩
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 * z - 1 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by norm_num)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by norm_num)
  filter_upwards [h1, h2] with z hz hz'
  have h3 : 1 - z / (2 * z - 1) = -(1 - z) / (2 * z - 1) := by
    rw [eq_div_iff hz, sub_mul, div_mul_cancel₀ _ hz]
    ring
  rw [(hd z hz).deriv, h3]
  field_simp

/-- **A ramified pole**: in the coordinate `u` with `s = u / (1 - u)` the Airy curve `x = s²`,
`y = s` has a pole of order two of `x` at `u = 1`.  Its invariants there are those of the coordinate
`s`: `ω₁,₁` is `ds / (16 s⁴) = (1 - u)² du / (16 u⁴)`. -/
theorem airy_pole_one_one :
    (∃ ω, IsGenusZeroInvariants (fun u => 2 * u / (1 - u) ^ 3) (fun u => 1 / (1 - u) ^ 2) {0}
      (fun _ u => u / (2 * u - 1)) ω) ∧
    ∀ ω, IsGenusZeroInvariants (fun u => 2 * u / (1 - u) ^ 3) (fun u => 1 / (1 - u) ^ 2) {0}
      (fun _ u => u / (2 * u - 1)) ω → ∀ u : ℂ, u ≠ 0 → u ≠ 1 →
        ω 1 1 (fun _ => u) = (1 - u) ^ 2 / (16 * u ^ 4) := by
  have hR : ∀ a : ℂ, a ∈ ({0} : Finset ℂ) ↔ AnalyticAt ℂ (fun u : ℂ => 2 * u / (1 - u) ^ 3) a ∧
      (fun u : ℂ => 2 * u / (1 - u) ^ 3) a = 0 := fun a => by
    rw [Finset.mem_singleton]
    refine ⟨by rintro rfl; exact isDeckInvolution_pole.2.2.2.2.imp_right And.left,
      fun ⟨h1, h2⟩ => ?_⟩
    rcases eq_or_ne a 1 with rfl | ha
    · exfalso
      have hl : Tendsto (fun z : ℂ => 2 * z / (1 - z) ^ 3 * (1 - z) ^ 3) (𝓝[≠] 1)
          (𝓝 (2 * 1 / (1 - 1) ^ 3 * (1 - 1) ^ 3)) :=
        ((h1.continuousAt.mul (by fun_prop)).tendsto).mono_left nhdsWithin_le_nhds
      have hl' : Tendsto (fun z : ℂ => 2 * z / (1 - z) ^ 3 * (1 - z) ^ 3) (𝓝[≠] 1) (𝓝 (2 * 1)) := by
        refine (((show Continuous fun z : ℂ => 2 * z by fun_prop).tendsto 1).mono_left
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 (sub_ne_zero.2 hz.symm))]
      have := tendsto_nhds_unique hl hl'
      norm_num at this
    · simpa [sub_ne_zero.2 ha.symm] using h2
  have hex := isGenusZeroInvariants_pointInvariant (R := {0}) (σ := fun _ u => u / (2 * u - 1))
    (fun a ha => ((hR a).1 ha).1) (dy := fun u : ℂ => 1 / (1 - u) ^ 2)
    (fun a ha => by obtain rfl := Finset.mem_singleton.1 ha; fun_prop (disch := norm_num))
    (fun a ha => by obtain rfl := Finset.mem_singleton.1 ha; exact isDeckInvolution_pole) hR
    (fun a ha => by obtain rfl := Finset.mem_singleton.1 ha; norm_num) fun h => by
      have hc : ContinuousAt (fun w : ℂ => 2 / (w - 1) ^ 3) 0 := by fun_prop (disch := norm_num)
      have := tendsto_nhds_unique ((hc.tendsto.comp tendsto_inv₀_cobounded).congr' ?_) h
      · norm_num at this
      filter_upwards [Bornology.eventually_ne_cobounded 0] with s hs
      rw [Function.comp_apply, show s⁻¹ - 1 = (1 - s) / s by field_simp]
      field_simp
  refine ⟨⟨_, hex⟩, fun ω h u hu hu1 => ?_⟩
  have hu2 : 1 - u ≠ 0 := sub_ne_zero.2 hu1.symm
  have h1 := invariants_mobius Airy.isGenusZeroInvariants h (α := 1) (β := 0) (γ := -1) (δ := 1)
    (by norm_num) (fun s hs => ?_) (fun s hs => ?_) (by simp) (by simp) (g := 1) (n := 0)
    (by norm_num) (p := fun _ => u) (by simpa using hu) fun _ => by
      rwa [neg_one_mul, neg_add_eq_sub]
  · rw [h1, airy_one_one Airy.isGenusZeroInvariants]
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_add, pow_one, neg_one_mul,
        neg_add_eq_sub, one_mul, add_zero, zero_mul, sub_zero, one_mul]
      field_simp
    · rw [neg_one_mul, neg_add_eq_sub]
      simp [hu, hu2]
  · rw [neg_one_mul, neg_add_eq_sub] at *
    field_simp
    ring
  · rw [neg_one_mul, neg_add_eq_sub] at *
    field_simp
    ring

/-! ### Other forms of the recursion -/

/-- On the Airy curve the invariants are the correlation functions of
`TopologicalRecursion.SpectralCurve` times the differentials `dx`. -/
theorem eq_correlator (κ : Matrix (Fin airySpectralCurve.genus) (Fin airySpectralCurve.genus) ℂ)
    {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} σ ω) {g n : ℕ} (hn : 2 ≤ 2 * g + n)
    {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ≠ 0) :
    ω g (n + 1) p = (∏ i, 2 * p i) * airySpectralCurve.correlator κ g n p :=
  EynardOrantin.eq_airyCorrelator κ h g n (by omega) p hp fun e => by omega

section Sphere

open Canon.Models.RiemannSphereOnePoint FurtherTheory
open scoped OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The recursion on a compact Riemann surface gives, on the sphere and in the affine coordinate,
the invariants of genus zero. -/
theorem isGenusZeroInvariants_form {g d : ℕ} {x ℓ : OnePoint ℂ → ℂ}
    {A B : Fin g → ℝ → OnePoint ℂ} (S : EynardOrantin.SpectralCurve x ℓ A B d)
    (h : ∞ ∉ S.ramification) (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0) :
    IsGenusZeroInvariants (fun s => S.du s) (fun s => S.dv s)
      (S.ramification.preimage (↑) OnePoint.coe_injective.injOn) (fun a => S.conj a)
      fun h n p => S.form h n fun i => (p i : OnePoint ℂ) :=
  EynardOrantin.Sphere.isGenusZeroInvariants_form h hv

end Sphere

/-! ### The curve of a torus knot

Here `x = log X` and `y = log Y` with `X = λ^((P - Q) / 2) U^P V^Q`, `Y = U^γ V^δ` at `U = s`,
`V = (1 - λ s) / (1 - s)`, and `λ = l²`. -/

section TorusKnot

open Homfly.TorusKnot FurtherTheory.SpectralCurve

variable {P Q : ℕ} {l : ℂˣ} {γ δ : ℤ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
  {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- **The curve of a torus knot** has, for generic `λ`, two ramification points, conjugations at
them and invariants. -/
theorem exists_torusKnot (hP : 0 < P) (hQ : 0 < Q) (hdet : (P : ℤ) * δ - Q * γ = 1)
    (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) :
    ∃ (R : Finset ℂ) (σ : ℂ → ℂ → ℂ) (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ), R.card = 2 ∧
      IsGenusZeroInvariants (logDeriv (spectralX P Q l))
        (logDeriv fun s => s ^ γ * conifoldV l s ^ δ) R σ ω :=
  FurtherNotions.Recursion.exists_torusKnot hP hQ hdet hl hD

/-- **The ramification points** `q±`, in the coordinate `w / s` with `w = l^(Q / P - 1)`: they are
`w (±√(λ - 1) √((λ - 1) Q² + 2 (λ + 1) P Q + (λ - 1) P²) + (λ - 1) Q + λ P + P) / (2 P)`. -/
theorem torusKnot_ramificationPoints (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1) {dy : ℂ → ℂ}
    (h : IsGenusZeroInvariants (logDeriv (spectralX P Q l)) dy R σ ω) (w : ℂ) {r : ℂ}
    (hr : r ^ 2 = ((l : ℂ) ^ 2 - 1) * (((l : ℂ) ^ 2 - 1) * Q ^ 2 +
      2 * ((l : ℂ) ^ 2 + 1) * Q * P + ((l : ℂ) ^ 2 - 1) * P ^ 2)) :
    R.image (fun s => w / s) =
      {w * (r + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P),
        w * (-r + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P)} :=
  torusKnot_ramification hP hQ hl h hr

end TorusKnot

end TopologicalRecursion.Sanity
