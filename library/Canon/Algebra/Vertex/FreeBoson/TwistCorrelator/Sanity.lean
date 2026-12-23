import Canon.Algebra.Vertex.FreeBoson.Prym.Sanity
import Canon.Algebra.Vertex.FreeBoson.TwistCorrelator
import Canon.Geometry.Manifold.RiemannSurface.Schottky.Sanity
import Canon.Lemmas.ComplementaryLemmas.BranchedCover.PeriodMatrix
import Canon.Lemmas.ComplementaryLemmas.BranchedCover.TorusForm

open Complex Set Matrix MeasureTheory TopologicalRecursion FreeBoson RiemannSurface
open scoped Real ContDiff Manifold Topology

noncomputable section

namespace TwistCorrelatorSanity

open ComplementaryLemmas.BranchedCover (torusForm)

/-- The straight path `s ↦ c s` in `ℂ`. -/
def linePath (c : ℂ) : ℝ → ℂ := fun s => c * s

theorem deriv_linePath (c : ℂ) (t : ℝ) : deriv (linePath c) t = c := by
  have h : HasDerivAt (linePath c) (c * ((1 : ℝ) : ℂ)) t :=
    (hasDerivAt_id' (x := t)).ofReal_comp.const_mul c
  rw [h.deriv, ofReal_one, mul_one]

theorem integralAlong_const_linePath (a c : ℂ) :
    integralAlong (fun _ => a) (linePath c) = a * c := by
  simp only [integralAlong, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, deriv_linePath, intervalIntegral.integral_const, sub_zero, one_smul]

theorem neg_comp_linePath (c : ℂ) : (Neg.neg : ℂ → ℂ) ∘ linePath c = linePath (-c) := by
  funext s; simp [linePath, neg_mul]

theorem prymPeriod_const_linePath (a c : ℂ) :
    prymPeriod (Neg.neg : ℂ → ℂ) (fun _ => a) (linePath c) = 2 * a * c := by
  rw [prymPeriod, neg_comp_linePath, integralAlong_const_linePath, integralAlong_const_linePath]
  ring

theorem chartCoeff_plane (η : ℂ → ℂ) (p : ℂ) : chartCoeff η p = η := by
  funext z
  simp only [chartCoeff, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.id_comp, id_eq, deriv_id, mul_one]

/-- The angular field `φ = arg z` on `ℂ`, `∂φ = (2iz)⁻¹`, winds once around `0`.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem hasWindingAt_arg : HasWindingAt (fun w : ℂ => (2 * I * w)⁻¹) 0 1 := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hb : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have h := circleIntegral.integral_sub_inv_of_mem_ball hb
  simp only [sub_zero] at h
  have he : (fun w : ℂ => (2 * I * w)⁻¹) = fun w => (2 * I)⁻¹ * w⁻¹ := by
    funext w; rw [mul_inv]
  rw [chartCoeff_plane, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, he,
    circleIntegral.integral_const_mul, h]
  have : (2 * I)⁻¹ * (2 * π * I) = (π : ℂ) := by field_simp
  rw [this, ofReal_re, div_self Real.pi_ne_zero]

/-- The zero field winds `0` times around every point of `ℂ`: the degenerate case.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem hasWindingAt_zero (z : ℂ) : HasWindingAt (fun _ : ℂ => (0 : ℂ)) z 0 := by
  refine Filter.Eventually.of_forall fun r => ?_
  rw [chartCoeff_plane]
  simp [circleIntegral]

/-- `V_{1,0}(0)` on the angular field (winding `1 = q - q̄`, value `0`) is `exp 0 = 1`.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem windingVertex_arg_one :
    windingVertex (C := Unit) (fun _ _ => 0) (fun _ w => (2 * I * w)⁻¹) (1, 0) 0 () = 1 := by
  rw [windingVertex, indicator_of_mem (show () ∈ _ from by simpa using hasWindingAt_arg)]
  simp

/-- `V_{0,1}(0)` vanishes on the angular field: it needs winding `q - q̄ = -1`, not `+1`.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem windingVertex_arg_bar :
    windingVertex (C := Unit) (fun _ _ => 0) (fun _ w => (2 * I * w)⁻¹) (0, 1) 0 () = 0 := by
  rw [windingVertex, indicator_of_notMem]
  intro h
  obtain ⟨r, hr, hr'⟩ :=
    ((show HasWindingAt (fun w : ℂ => (2 * I * w)⁻¹) 0 ((0 : ℝ) - 1) from h).and
      hasWindingAt_arg).exists
  rw [hr] at hr'
  norm_num at hr'

/-- The one-point function `⟨V_{1,0}(0)⟩` of the winding path integral concentrated on the
angular field is `1`.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem windingPathIntegral_arg :
    ConformalFieldTheory.nPointFunction (windingPathIntegral (Measure.dirac ())
      (fun (_ : Unit) _ => (0 : ℝ)) fun _ w => (2 * I * w)⁻¹) ![((1 : ℝ), (0 : ℝ))] ![(0 : ℂ)] =
      1 := by
  change ∫ φ : Unit, ∏ j : Fin 1, windingVertex (fun _ _ => 0) (fun _ w => (2 * I * w)⁻¹)
    (![((1 : ℝ), (0 : ℝ))] j) (![(0 : ℂ)] j) φ ∂(Measure.dirac ()) = 1
  rw [integral_dirac, Fin.prod_univ_one]
  exact windingVertex_arg_one

/-- On the constant field `φ = π` (winding `0`), `V_{1,1} = exp[½i(1 + 1)π] = -1`: the insertion is
`exp[½i(q + q̄)φ]`.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem windingVertex_pi :
    windingVertex (C := Unit) (fun _ _ => π) (fun _ _ => 0) (1, 1) (0 : ℂ) () = -1 := by
  rw [windingVertex, indicator_of_mem (show () ∈ _ from by simpa using hasWindingAt_zero 0)]
  convert exp_pi_mul_I using 2
  push_cast; ring

/-- Two insertions at one point demanding different windings `q - q̄ ≠ q' - q̄'` give `0`: a
configuration winds only one way around a point.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem windingPathIntegral_conflict {C : Type} [MeasurableSpace C] (μ : Measure C)
    (field : C → ℂ → ℝ) (dφ : C → ℂ → ℂ) (q q' : ℝ × ℝ) (z : ℂ)
    (h : q.1 - q.2 ≠ q'.1 - q'.2) :
    ConformalFieldTheory.nPointFunction (windingPathIntegral μ field dφ) ![q, q'] ![z, z] = 0 := by
  change ∫ φ, ∏ j : Fin 2, windingVertex field dφ (![q, q'] j) (![z, z] j) φ ∂μ = 0
  have h0 : (fun φ => ∏ j : Fin 2, windingVertex field dφ (![q, q'] j) (![z, z] j) φ) =
      fun _ => 0 := by
    funext φ
    simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, windingVertex]
    by_cases h1 : HasWindingAt (dφ φ) z (q.1 - q.2)
    · have h2 : φ ∉ {φ | HasWindingAt (dφ φ) z (q'.1 - q'.2)} := fun h2 => by
        obtain ⟨r, hr, hr'⟩ := (h1.and h2).exists
        exact h (hr.symm.trans hr')
      rw [indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem (show φ ∉ {φ | HasWindingAt (dφ φ) z (q.1 - q.2)} from h1),
        zero_mul]
  rw [h0, integral_zero]

/-- A one-configuration path integral on `ℂ` with `V_q(y) = exp(q₁ y)`. -/
def expTheory : ConformalFieldTheory.PathIntegral (ℝ × ℝ) ℂ :=
  ⟨Unit, Measure.dirac (), fun q y _ => cexp (q.1 * y)⟩

/-- With `t = -id` and `V_q(y) = exp(q₁ y)`, one insertion `q = (1, 0)` at `x = 1` lifts to `q` at
`1` and `-q` at `-1`: the amplitude is `e · e = e²`.
Catalogue: qt-con-computing-twisted-vertex-operator-correlators-via-the-double. -/
theorem coverCorrelator_exp :
    coverCorrelator expTheory Neg.neg ![((1 : ℝ), (0 : ℝ))] ![(1 : ℂ)] = cexp 2 := by
  change ∫ _ : Unit, ∏ j : Fin (1 + 1),
      cexp (((Fin.append ![((1 : ℝ), (0 : ℝ))] (-![((1 : ℝ), (0 : ℝ))]) j).1 : ℂ) *
        Fin.append ![(1 : ℂ)] (Neg.neg ∘ ![(1 : ℂ)]) j) ∂(Measure.dirac ()) = cexp 2
  rw [integral_dirac, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_univ_one, Pi.neg_apply, Prod.fst_neg,
    Function.comp_apply, cons_val_zero, ofReal_neg, ofReal_one]
  rw [← Complex.exp_add]; congr 1; ring

/-- Choosing the other sheet for every lift (`x ↦ t x`, `q ↦ -q`) leaves `A_t` unchanged.
Catalogue: qt-con-computing-twisted-vertex-operator-correlators-via-the-double. -/
theorem coverCorrelator_swap_sheets {Y : Type*} (P : ConformalFieldTheory.PathIntegral (ℝ × ℝ) Y)
    (t : Y → Y) (ht : Function.Involutive t) {n : ℕ} (q : Fin n → ℝ × ℝ) (x : Fin n → Y) :
    coverCorrelator P t (-q) (t ∘ x) = coverCorrelator P t q x := by
  have h2 : ∀ y, t (t y) = y := ht
  simp only [coverCorrelator, ConformalFieldTheory.nPointFunction]
  congr 1; ext φ
  rw [Fin.prod_univ_add, Fin.prod_univ_add, mul_comm]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_neg, Function.comp_apply, h2]

/-- The twists of the toy orbifold: configuration `false` is untwisted, `true` carries `σ₁` at
`false` and `σ₂` at `true`. -/
def toyTwist (c x : Bool) : Option (Fin 2) := if c then (if x then some 1 else some 0) else none

/-- A two-configuration orbifold on two points, twists `toyTwist`, each of mass `1`. -/
def toyOrbifold : OrbifoldPathIntegral Bool where
  Config := Bool
  measure := Measure.dirac false + Measure.dirac true
  twistAt := toyTwist

/-- On the toy orbifold, `⟨∏ σ_{i_j + 1}(z_j)⟩` counts the configurations twisted at every `z_j`
with label `i_j` and untwisted at every other point.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
theorem toy_twistCorrelator {m : ℕ} (i : Fin m → Fin 2) (z : Fin m → Bool) :
    twistCorrelator toyOrbifold i z =
      (if (∀ j, toyTwist false (z j) = some (i j)) ∧
          ∀ x, (∀ j, z j ≠ x) → toyTwist false x = none then 1 else 0) +
      (if (∀ j, toyTwist true (z j) = some (i j)) ∧
          ∀ x, (∀ j, z j ≠ x) → toyTwist true x = none then 1 else 0) := by
  change (Measure.dirac false + Measure.dirac true : Measure Bool).real {φ : Bool |
    (∀ j, toyTwist φ (z j) = some (i j)) ∧ ∀ x, (∀ j, z j ≠ x) → toyTwist φ x = none} = _
  simp only [Measure.real, Measure.coe_add, Pi.add_apply, Measure.dirac_apply,
    Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> norm_num [ENNReal.toReal_add]

/-- The empty correlator is the mass of the untwisted configurations: `1`.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
theorem twistCorrelator_empty : twistCorrelator toyOrbifold ![] ![] = 1 := by
  rw [toy_twistCorrelator, if_pos (by decide), if_neg (by decide)]; norm_num

/-- `⟨σ₁(false) σ₂(true)⟩ = 1`: exactly the twisted configuration contributes.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
theorem twistCorrelator_toy : twistCorrelator toyOrbifold ![0, 1] ![false, true] = 1 := by
  rw [toy_twistCorrelator, if_neg (by decide), if_pos (by decide)]; norm_num

/-- `⟨σ₂(false) σ₁(true)⟩ = 0`: the labels (fixed points) of the twist fields matter.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
theorem twistCorrelator_toy_swap : twistCorrelator toyOrbifold ![1, 0] ![false, true] = 0 := by
  rw [toy_twistCorrelator, if_neg (by decide), if_neg (by decide)]; norm_num

/-- `⟨σ₁(false)⟩ = 0`: the twisted configuration is also twisted at `true`, where nothing is
inserted.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
theorem twistCorrelator_toy_single : twistCorrelator toyOrbifold ![0] ![false] = 0 := by
  rw [toy_twistCorrelator, if_neg (by decide), if_neg (by decide)]; norm_num

theorem labels_append :
    (Fin.append (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => (1 : Fin 2)) = ![0, 1] := by
  funext j; fin_cases j <;> rfl

theorem points_append (a b : Bool) : Fin.append ![a] ![b] = ![a, b] := by
  funext j; fin_cases j <;> rfl

/-- `A` with `σ₁` at `false` and `σ₂` at `true` is `1`.
Catalogue: qt-not-pure-twist-correlation-function-a-z-k-z-bar-k. -/
theorem pureTwistCorrelator_toy : pureTwistCorrelator toyOrbifold ![false] ![true] = 1 := by
  rw [pureTwistCorrelator, labels_append, points_append false true]
  exact twistCorrelator_toy

/-- `A` with `σ₁` at `true` and `σ₂` at `false` is `0`: the first block carries `σ₁`.
Catalogue: qt-not-pure-twist-correlation-function-a-z-k-z-bar-k. -/
theorem pureTwistCorrelator_toy_swap : pureTwistCorrelator toyOrbifold ![true] ![false] = 0 := by
  rw [pureTwistCorrelator, labels_append, points_append true false, toy_twistCorrelator,
    if_neg (by decide), if_neg (by decide)]
  norm_num

/-- A loop around one `σ₁` and one `σ₂` has charge `1`.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem z2Charge_pair : z2Charge ![0, 1] Finset.univ = 1 := by decide

/-- A loop around two `σ₂`, away from the `σ₁`, has charge `0`.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem z2Charge_outside : z2Charge ![0, 1, 1] {1, 2} = 0 := by decide

/-- (7.64): around an even number of twist fields `#σ₁ ≡ #σ₂ (mod 2)`.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem z2Charge_eq_card_sigma2 {m : ℕ} (i : Fin m → Fin 2) (S : Finset (Fin m))
    (hS : Even S.card) : z2Charge i S = ((S.filter fun j => i j = 1).card : ZMod 2) := by
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun j => i j = 0)
  have hn : (S.filter fun j => ¬ i j = 0) = S.filter fun j => i j = 1 :=
    Finset.filter_congr fun j _ => by rcases Fin.exists_fin_two.mp ⟨i j, rfl⟩ with h | h <;>
      simp [h]
  rw [hn] at hc
  have h2 : ((S.card : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr hS
  rw [← hc, Nat.cast_add] at h2
  rw [z2Charge, eq_neg_of_add_eq_zero_left h2, ZMod.neg_eq_self_mod_two]

/-- A field with `∮ ∂φ dz = 3π` along `C` winds `3` times: it has charge `1`, not `0`.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem hasChargeMonodromy_three :
    HasChargeMonodromy (fun _ : ℂ => ((3 * π : ℝ) : ℂ)) (linePath 1) 1 ∧
      ¬ HasChargeMonodromy (fun _ : ℂ => ((3 * π : ℝ) : ℂ)) (linePath 1) 0 := by
  have hw : fieldWinding (fun _ : ℂ => ((3 * π : ℝ) : ℂ)) (linePath 1) = 3 := by
    rw [fieldWinding, integralAlong_const_linePath, mul_one, ofReal_re]
    field_simp
  refine ⟨⟨3, by rw [hw]; norm_num, by decide⟩, fun ⟨w, h1, h2⟩ => ?_⟩
  rw [hw] at h1
  have : w = 3 := by exact_mod_cast h1.symm
  subst this
  revert h2; decide

/-- Along the unit circle `s ↦ exp(2πis)` the angular form `(2iz)⁻¹` has winding `1`, in the unit
of `HasWindingAt` (compare `hasWindingAt_arg`).
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem fieldWinding_circle :
    fieldWinding (fun w : ℂ => (2 * I * w)⁻¹) (fun s : ℝ => cexp (2 * π * I * s)) = 1 := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ => cexp (2 * π * I * s)) t =
      cexp (2 * π * I * t) * (2 * π * I) := fun t => by
    rw [((hasDerivAt_id' (x := t)).ofReal_comp.const_mul (2 * π * I : ℂ)).cexp.deriv, ofReal_one,
      mul_one]
  have hi : ∀ t : ℝ, (2 * I * cexp (2 * π * I * t))⁻¹ * (cexp (2 * π * I * t) * (2 * π * I)) =
      (π : ℂ) := fun t => by
    have := Complex.exp_ne_zero (2 * π * I * t)
    field_simp
  simp only [fieldWinding, integralAlong, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, hd, hi, intervalIntegral.integral_const, sub_zero, one_smul, ofReal_re]
  exact div_self Real.pi_ne_zero

/-- The zero form has winding `0` along every path: the degenerate case.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem fieldWinding_zero (C : ℝ → ℂ) : fieldWinding (fun _ : ℂ => (0 : ℂ)) C = 0 := by
  simp [fieldWinding, integralAlong]

/-- With `a = 1`, `b = 0` on the one extra cycle, `n_λ = 1` is allowed whatever the handle winding
`n_1` (the windings `m` are `0`, integers).
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem mem_classicalLabels :
    ((0, ![1, 1]) : (Fin (1 + 1) → ℚ) × (Fin (1 + 1) → ℤ)) ∈ classicalLabels 1 ![1] ![0] ∧
      ((0, ![0, 1]) : (Fin (1 + 1) → ℚ) × (Fin (1 + 1) → ℤ)) ∈ classicalLabels 1 ![1] ![0] := by
  refine ⟨⟨fun i => ⟨0, by simp⟩, fun l => ⟨0, by simp⟩, fun l => ?_⟩,
    ⟨fun i => ⟨0, by simp⟩, fun l => ⟨0, by simp⟩, fun l => ?_⟩⟩ <;> fin_cases l <;> decide

/-- With `a = 1`, `b = 0`, `n_λ = 0` is not allowed (even though `m_λ = 1` is an integer).
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem not_mem_classicalLabels :
    ((![1, 1], ![1, 0]) : (Fin (1 + 1) → ℚ) × (Fin (1 + 1) → ℤ)) ∉
      classicalLabels 1 ![1] ![0] := fun h => absurd (h.2.2 0) (by decide)

/-- A winding `m_i` at a handle is an integer: for `g = 1` and no extra cycle (`k = 0`) the label
`m_1 = 1/2`, `n_1 = 0` is not allowed. Printed (p. 134): "m_i, n_i ∈ Z".
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem not_mem_classicalLabels_handle :
    ((![1 / 2], ![0]) : (Fin (1 + 0) → ℚ) × (Fin (1 + 0) → ℤ)) ∉ classicalLabels 1 ![] ![] := by
  intro h
  obtain ⟨c, hc⟩ := h.1 0
  have hc' : (1 / 2 : ℚ) = (c : ℚ) := by simpa using hc
  have h2 : ((2 * c : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h3 : 2 * c = 1 := by exact_mod_cast h2
  omega

/-- With `b = 1` on the one extra cycle the winding `m_λ` lies in `ℤ + ½`: `m_λ = 1/2` is allowed
and `m_λ = 0` is not (`g = 0`, `a = 1`, `n_λ = 1`). Printed (p. 134): "m_λ ∈ Z + ½ b_λ".
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem classicalLabels_half :
    ((![1 / 2], ![1]) : (Fin (0 + 1) → ℚ) × (Fin (0 + 1) → ℤ)) ∈ classicalLabels 0 ![1] ![1] ∧
      ((![0], ![1]) : (Fin (0 + 1) → ℚ) × (Fin (0 + 1) → ℤ)) ∉ classicalLabels 0 ![1] ![1] := by
  have hv : (1 : ZMod 2).val = 1 := by decide
  refine ⟨⟨fun i => i.elim0, fun l => ⟨0, ?_⟩, fun l => ?_⟩, fun h => ?_⟩
  · simp [hv]
  · fin_cases l; decide
  · obtain ⟨c, hc⟩ := h.2.1 0
    have hc' : (0 : ℚ) = (c : ℚ) + 1 / 2 := by simpa [hv] using hc
    have h2 : ((2 * c + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
    have h3 : 2 * c + 1 = 0 := by exact_mod_cast h2
    omega

/-- On `ℂ` with `Π = (i)`, `u(z) = z`, `R = 1`, `a = 1`, `b = 0`: the configuration `m = 0`,
`n_λ = 1` is `φ_cl(z) = 2 Re(-(i/2) π (0 - ī)·z) = π Re z`, so `φ_cl(1) = π`.
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem branchedClassicalField_line :
    branchedClassicalField (g := 0) (Y := ℂ) 1 !![I] (fun z => ![z]) ![1] ![0]
      ⟨(0, ![1]), fun i => i.elim0, fun l => ⟨0, by simp⟩, fun l => by fin_cases l; decide⟩ 1 =
        π := by
  have hP : (!![I] : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ).map im = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have hc : (!![I] : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ).map (starRingEnd ℂ) = !![-I] := by
    ext i j; fin_cases i; fin_cases j; simp
  have key : ∀ w : ℂ, 2 * (-(1 / 2) * I * (π : ℂ) * ((1 : ℝ) : ℂ) * w).re = π * w.im :=
    fun w => by
      have h : -(1 / 2) * I * (π : ℂ) * ((1 : ℝ) : ℂ) * w = ((π / 2 : ℝ) : ℂ) * (-I * w) := by
        push_cast; ring
      rw [h, re_ofReal_mul, neg_mul, Complex.neg_re, I_mul_re, neg_neg]; ring
  simp only [branchedClassicalField, classicalSoliton]
  rw [key, hP, hc, inv_one, Matrix.map_one ofReal ofReal_zero ofReal_one, vecMul_one]
  simp [dotProduct]

/-- With `a = 0`, `b = 0`, the zero label `(m, n) = (0, 0)` gives `φ_cl ≡ 0`, for every `Π` and
`u`: the degenerate case.
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem branchedClassicalField_zero {g k : ℕ} {Y : Type*} (R : ℝ)
    (P : Matrix (Fin (g + k)) (Fin (g + k)) ℂ) (u : Y → Fin (g + k) → ℂ) :
    branchedClassicalField R P u (0 : Fin k → ZMod 2) (0 : Fin k → ZMod 2)
      ⟨(0, 0), fun i => ⟨0, by simp⟩, fun l => ⟨0, by simp⟩, fun l => by simp⟩ = 0 := by
  funext z
  simp [branchedClassicalField, classicalSoliton, ← Pi.zero_def]

/-- The torus double cover of the sphere branched at four twist fields (`g = 0`, `n = 2`), with
`t_* = -1` (the hyperelliptic involution), `H₁(S²) = 0` and `(a, b)·(c, d) = ad - bc` on `ℤ²`:
`A_λ = (1, 0)`, `B_λ = (0, 1)` are a homology basis.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem isBranchedHomologyBasis_torus :
    IsBranchedHomologyBasis (0 : ℤ × ℤ →+ PUnit) (-AddMonoidHom.id _) torusForm ![] ![] ![] ![]
      ![(1, 0)] ![(0, 1)] := by
  refine ⟨PrymSanity.isSymplecticBasis_of_basis _ _ _ (Module.Basis.finTwoProd ℤ) finSumFinEquiv ?_
    ?_ ?_ ?_, fun i => i.elim0, fun i => i.elim0, fun _ => rfl, fun _ => rfl, by decide, by decide⟩
  · have h0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = 0 := rfl
    have h1 : finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = 1 := rfl
    funext i; rcases i with i | i <;> fin_cases i <;> simp [Fin.append, Fin.addCases, h0, h1]
  all_goals intro i j; fin_cases i; fin_cases j; decide

/-- With `t_* = id` the same family is not a branched homology basis: `A_λ` must be reversed.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem not_isBranchedHomologyBasis_id :
    ¬ IsBranchedHomologyBasis (0 : ℤ × ℤ →+ PUnit) (AddMonoidHom.id _) torusForm ![] ![] ![] ![]
      ![(1, 0)] ![(0, 1)] := fun h => absurd (h.tStar_AL 0) (by decide)

/-- The index set of `branchedFamily` for base genus `g` and `k` extra cycle pairs. -/
abbrev BIdx (g k : ℕ) : Type := ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) ⊕ (Fin k ⊕ Fin k)

/-- `t_*` on basis cycles: `A_i ↔ tA_i`, `B_i ↔ tB_i`, `A_λ ↦ -A_λ`, `B_λ ↦ -B_λ`. -/
def coverTImage {g k : ℕ} : BIdx g k → BIdx g k → ℤ
  | Sum.inl j => Pi.single (Sum.inl j.swap) 1
  | Sum.inr j => -Pi.single (Sum.inr j) 1

/-- `π_*` on basis cycles: `A_i, tA_i ↦ A_i`, `B_i, tB_i ↦ B_i`, `A_λ, B_λ ↦ 0`. -/
def coverPiImage {g k : ℕ} : BIdx g k → Fin g ⊕ Fin g → ℤ
  | Sum.inl (Sum.inl j) => Pi.single j 1
  | Sum.inl (Sum.inr j) => Pi.single j 1
  | Sum.inr _ => 0

/-- The sheet interchange `t_*` on `H₁(Σ̃)`. -/
def coverTStar (g k : ℕ) : (BIdx g k → ℤ) →+ (BIdx g k → ℤ) :=
  ((Pi.basisFun ℤ (BIdx g k)).constr ℤ coverTImage).toAddMonoidHom

/-- The projection `π_* : H₁(Σ̃) → H₁(Σ)`. -/
def coverPiStar (g k : ℕ) : (BIdx g k → ℤ) →+ (Fin g ⊕ Fin g → ℤ) :=
  ((Pi.basisFun ℤ (BIdx g k)).constr ℤ coverPiImage).toAddMonoidHom

theorem coverTStar_single {g k : ℕ} (j : BIdx g k) :
    coverTStar g k (Pi.single j 1) = coverTImage j := by
  rw [← Pi.basisFun_apply ℤ]
  exact (Pi.basisFun ℤ (BIdx g k)).constr_basis ℤ _ j

theorem coverPiStar_single {g k : ℕ} (j : BIdx g k) :
    coverPiStar g k (Pi.single j 1) = coverPiImage j := by
  rw [← Pi.basisFun_apply ℤ]
  exact (Pi.basisFun ℤ (BIdx g k)).constr_basis ℤ _ j

/-- The base cycles `A_i`. -/
def baseA (g : ℕ) : Fin g → Fin g ⊕ Fin g → ℤ := fun i => Pi.single (Sum.inl i) 1

/-- The base cycles `B_i`. -/
def baseB (g : ℕ) : Fin g → Fin g ⊕ Fin g → ℤ := fun i => Pi.single (Sum.inr i) 1

/-- The lifts `A'_i`. -/
def coverA (g k : ℕ) : Fin g → BIdx g k → ℤ := fun i => Pi.single (Sum.inl (Sum.inl (Sum.inl i))) 1

/-- The lifts `B'_i`. -/
def coverB (g k : ℕ) : Fin g → BIdx g k → ℤ := fun i => Pi.single (Sum.inl (Sum.inl (Sum.inr i))) 1

/-- The extra cycles `A_λ`. -/
def coverAL (g k : ℕ) : Fin k → BIdx g k → ℤ := fun l => Pi.single (Sum.inr (Sum.inl l)) 1

/-- The extra cycles `B_λ`. -/
def coverBL (g k : ℕ) : Fin k → BIdx g k → ℤ := fun l => Pi.single (Sum.inr (Sum.inr l)) 1

/-- For every `g` and `k`, the family `A_i, B_i, tA_i, tB_i, A_λ, B_λ` of the cover is the standard
basis of `ℤ^{4g + 2k}`, in this order (handles, their `t`-images, then the `λ` cycles).
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem branchedFamily_cover (g k : ℕ) :
    branchedFamily (coverTStar g k) (coverA g k) (coverB g k) (coverAL g k) (coverBL g k) =
      ⇑(Pi.basisFun ℤ (BIdx g k)) := by
  funext j
  rcases j with ((i | i) | (i | i)) | (i | i) <;>
    simp [branchedFamily, coverA, coverB, coverAL, coverBL, coverTStar_single, coverTImage]

end TwistCorrelatorSanity

namespace ComplementaryLemmas.BranchedCover

open TwistCorrelatorSanity

/-- `Fin (g + g + k) ≃ (Fin g ⊕ Fin g) ⊕ Fin k`: the handles, their `t`-images, the extra cycles. -/
def splitIdx (g k : ℕ) : Fin (g + g + k) ≃ (Fin g ⊕ Fin g) ⊕ Fin k :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- The index set `A`-side ⊕ `B`-side of the symplectic condition of `IsBranchedHomologyBasis`,
matched with the index set of `branchedFamily`. -/
def symIdx (g k : ℕ) : Fin (g + g + k) ⊕ Fin (g + g + k) ≃ BIdx g k :=
  (Equiv.sumCongr (splitIdx g k) (splitIdx g k)).trans ((Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumSumSumComm _ _ _ _) (Equiv.refl _)))

/-- The Gram matrix of the standard intersection form of `H₁(Σ̃)`: `[[0, 1], [-1, 0]]` in the order
of `symIdx`, so `A_i · B_i = tA_i · tB_i = A_λ · B_λ = 1`. -/
def coverGram (g k : ℕ) : Matrix (BIdx g k) (BIdx g k) ℤ :=
  (fromBlocks 0 1 (-1) 0 : Matrix (Fin (g + g + k) ⊕ Fin (g + g + k)) _ ℤ).submatrix
    (symIdx g k).symm (symIdx g k).symm

/-- The standard intersection form of `H₁(Σ̃)`. -/
def coverForm (g k : ℕ) : (BIdx g k → ℤ) →+ (BIdx g k → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x ⬝ᵥ coverGram g k *ᵥ y)
    fun y y' => by simp only [mulVec_add, dotProduct_add])
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [add_dotProduct, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]

theorem coverForm_single {g k : ℕ} (i j : BIdx g k) :
    coverForm g k (Pi.single i 1) (Pi.single j 1) = coverGram g k i j := by
  simp only [coverForm, AddMonoidHom.mk'_apply, mulVec_single_one, single_one_dotProduct, col_apply]

theorem elim_eq_comp_symIdx {g k : ℕ} {H' : Type*} [AddCommGroup H'] (tStar : H' →+ H')
    (A' B' : Fin g → H') (AL BL : Fin k → H') :
    Sum.elim (Fin.append (Fin.append A' (tStar ∘ A')) AL)
      (Fin.append (Fin.append B' (tStar ∘ B')) BL) =
        branchedFamily tStar A' B' AL BL ∘ symIdx g k := by
  funext x
  rcases x with j | j <;> induction j using Fin.addCases with
  | left j => induction j using Fin.addCases <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.append_left, Fin.append_right,
        symIdx, splitIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;> rfl
  | right j =>
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.append_right, symIdx,
        splitIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_natAdd]
      rfl

/-- The members `A_i, B_i, tA_i, tB_i, A_λ, B_λ` of a branched homology basis are a `ℤ`-basis.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem exists_basis {g k : ℕ} {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] {piStar : H' →+ H}
    {tStar : H' →+ H'} {ω' : H' →+ H' →+ ℤ} {A B : Fin g → H} {A' B' : Fin g → H'}
    {AL BL : Fin k → H'} (h : IsBranchedHomologyBasis piStar tStar ω' A B A' B' AL BL) :
    ∃ b : Module.Basis _ ℤ H', ⇑b = branchedFamily tStar A' B' AL BL := by
  have h1 := h.isSymplecticBasis.linearIndependent
  have h2 := h.isSymplecticBasis.span_eq_top
  rw [elim_eq_comp_symIdx] at h1 h2
  rw [linearIndependent_equiv] at h1
  rw [EquivLike.range_comp] at h2
  exact ⟨.mk h1 h2.ge, Module.Basis.coe_mk h1 h2.ge⟩

end ComplementaryLemmas.BranchedCover

namespace TwistCorrelatorSanity

open ComplementaryLemmas.BranchedCover

/-- For every base genus `g` and `k + 1` pairs of twist fields, the standard family is a branched
homology basis.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem isBranchedHomologyBasis_cover (g k : ℕ) :
    IsBranchedHomologyBasis (coverPiStar g k) (coverTStar g k) (coverForm g k) (baseA g) (baseB g)
      (coverA g k) (coverB g k) (coverAL g k) (coverBL g k) where
  isSymplecticBasis := by
    have h := elim_eq_comp_symIdx (coverTStar g k) (coverA g k) (coverB g k) (coverAL g k)
      (coverBL g k)
    rw [branchedFamily_cover] at h
    have hA := fun i => congrFun h (Sum.inl i)
    have hB := fun i => congrFun h (Sum.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hA hB
    refine PrymSanity.isSymplecticBasis_of_basis _ _ _ _ (symIdx g k) h ?_ ?_ ?_ <;> intro i j <;>
      simp [hA, hB, coverForm_single, coverGram, one_apply]
  piStar_A i := by simp [coverA, baseA, coverPiStar_single, coverPiImage]
  piStar_B i := by simp [coverB, baseB, coverPiStar_single, coverPiImage]
  piStar_AL l := by simp [coverAL, coverPiStar_single, coverPiImage]
  piStar_BL l := by simp [coverBL, coverPiStar_single, coverPiImage]
  tStar_AL l := by simp [coverAL, coverTStar_single, coverTImage]
  tStar_BL l := by simp [coverBL, coverTStar_single, coverTImage]

/-- The genus-three double cover of a torus branched at four twist fields (`g = 1`, `n = 2`):
`H₁(Σ) = ℤ²`, `H₁(Σ̃) = ℤ⁶`, with basis `A_1, B_1, tA_1, tB_1, A_λ, B_λ`.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem branchedBasisGenusOne :
    IsBranchedHomologyBasis (coverPiStar 1 1) (coverTStar 1 1) (coverForm 1 1) (baseA 1) (baseB 1)
      (coverA 1 1) (coverB 1 1) (coverAL 1 1) (coverBL 1 1) :=
  isBranchedHomologyBasis_cover 1 1

end TwistCorrelatorSanity

namespace ComplementaryLemmas.BranchedCover

open TwistCorrelatorSanity

/-- The sheet interchange preserves the intersection numbers of the cover.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem coverForm_tStar (g k : ℕ) (x y : BIdx g k → ℤ) :
    coverForm g k (coverTStar g k x) (coverTStar g k y) = coverForm g k x y := by
  have h : ((coverForm g k).comp (coverTStar g k)).compl₂ (coverTStar g k) = coverForm g k := by
    ext i j
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.single_apply,
      coverTStar_single, coverForm_single]
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp only [coverTImage, map_neg, AddMonoidHom.neg_apply, neg_neg, coverForm_single] <;>
      rcases i with i | i <;> rcases j with j | j <;>
      simp [coverGram, symIdx, one_apply]
  exact congrArg (fun f => f x y) h

/-- Each `A_λ` meets its `B_λ` positively: on the torus over the sphere `A_λ = (0, 1)`,
`B_λ = (1, 0)` are a `ℤ`-basis with `A_λ · B_λ = -1`, and no branched homology basis.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem not_isBranchedHomologyBasis_swap :
    ¬ IsBranchedHomologyBasis (0 : ℤ × ℤ →+ PUnit) (-AddMonoidHom.id _) torusForm ![] ![] ![] ![]
      ![(0, 1)] ![(1, 0)] := fun h =>
  absurd (h.isSymplecticBasis.pairing_A_B 0 0) (by decide)

/-- The `A`-cycles do not meet: on the genus-two curve over the sphere branched at six points,
`A_1 + B_2`, `A_2`, `B_1`, `B_2` are a `ℤ`-basis reversed by `t_*`, and no branched homology basis.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
theorem not_isBranchedHomologyBasis_crossing :
    ¬ IsBranchedHomologyBasis (coverPiStar 0 2) (coverTStar 0 2) (coverForm 0 2) (baseA 0) (baseB 0)
      (coverA 0 2) (coverB 0 2) (coverAL 0 2 + ![coverBL 0 2 1, 0]) (coverBL 0 2) := fun h => by
  have h1 := h.isSymplecticBasis.pairing_A_A 0 1
  revert h1
  decide

end ComplementaryLemmas.BranchedCover

namespace TwistCorrelatorSanity

/-- On `ℂ` with `t = -id`, `g = 0`, one extra cycle `A_λ = [0, 1]`, `B_λ = [0, i]` and `v = dz`:
the Prym period around `A_λ` is `2` and the period around `B_λ` is `i`, so `Π = (i/2)`.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem branchedPrymPeriodMatrix_line :
    branchedPrymPeriodMatrix (g := 0) (Neg.neg : ℂ → ℂ) ![] ![] ![fun s => 1 * s]
      ![fun s => I * s] ![fun _ => 1] = !![I / 2] := by
  change branchedPrymPeriodMatrix (g := 0) (Neg.neg : ℂ → ℂ) ![] ![] ![linePath 1] ![linePath I]
    ![fun _ => 1] = !![I / 2]
  have hA : (of fun i j : Fin (0 + 1) => prymPeriod (Neg.neg : ℂ → ℂ) (![fun _ => (1 : ℂ)] j)
      (Fin.append ![] ![linePath 1] i)) = !![2] := by
    ext i j; fin_cases i; fin_cases j; simp [prymPeriod_const_linePath, Fin.append, Fin.addCases]
  have hB : (of fun i j : Fin (0 + 1) => Fin.append
      (prymPeriod (Neg.neg : ℂ → ℂ) (![fun _ => (1 : ℂ)] j) ∘ ![])
      (integralAlong (![fun _ => (1 : ℂ)] j) ∘ ![linePath I]) i) = !![I] := by
    ext i j; fin_cases i; fin_cases j
    simp [integralAlong_const_linePath, Fin.append, Fin.addCases]
  have hinv : (!![(2 : ℂ)])⁻¹ = !![1 / 2] := inv_eq_right_inv (by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, of_apply, cons_val_zero, one_apply_eq]
    norm_num)
  rw [branchedPrymPeriodMatrix, hA, hB, hinv]
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  ring

/-- `dz` on `ℂ` with `t = -id` and `A_λ = [0, 1]` has Prym period `2 ≠ 1`: not normalized on the
extra cycle, so not a branched Prym basis.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem not_isBranchedPrymBasis_line :
    ¬ IsBranchedPrymBasis (g := 0) (Neg.neg : ℂ → ℂ) ![] ![linePath 1] ![fun _ => 1] := by
  intro h
  have h0 := h.prymPeriod_A 0 0
  simp only [if_true] at h0
  have : Fin.append (![] : Fin 0 → ℝ → ℂ) ![linePath 1] 0 = linePath 1 := rfl
  rw [this, show (![fun _ => (1 : ℂ)] : Fin (0 + 1) → ℂ → ℂ) 0 = fun _ => 1 from rfl,
    prymPeriod_const_linePath] at h0
  norm_num at h0

/-- With `t = id` on `ℂ` and `g = k = 0`, the empty family is a branched Prym basis: every
`t`-odd form vanishes (`η = -η`). The degenerate positive witness.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem isBranchedPrymBasis_empty :
    IsBranchedPrymBasis (g := 0) (k := 0) (id : ℂ → ℂ) ![] ![] ![] := by
  refine ⟨fun i => Fin.elim0 i, fun η hη => ⟨![], Filter.Eventually.of_forall fun p => ?_⟩,
    fun i => Fin.elim0 i⟩
  have h := hη.2 p
  simp only [pullbackForm, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq, deriv_id, mul_one] at h
  rw [Finset.sum_eq_zero fun i _ => Fin.elim0 i]
  linear_combination h / 2

theorem integralAlong_sq_linePath (v : ℂ → ℂ) (a c : ℂ)
    (hv : ∀ s : ℝ, v (c * s) = a * ((s ^ 2 : ℝ) : ℂ)) :
    integralAlong v (linePath c) = a * c / 3 := by
  simp only [integralAlong, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, deriv_linePath]
  simp only [linePath, hv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_pow]
  push_cast; ring

theorem prymPeriod_sq_linePath (v : ℂ → ℂ) (a c : ℂ)
    (hv : ∀ s : ℝ, v (c * s) = a * ((s ^ 2 : ℝ) : ℂ))
    (hv' : ∀ s : ℝ, v (-c * s) = a * ((s ^ 2 : ℝ) : ℂ)) :
    prymPeriod (Neg.neg : ℂ → ℂ) v (linePath c) = 2 * a * c / 3 := by
  rw [prymPeriod, neg_comp_linePath, integralAlong_sq_linePath v a c hv,
    integralAlong_sq_linePath v a (-c) hv']
  ring

/-- The form `(Re z)² dz`. -/
def reSq : ℂ → ℂ := fun z => (z.re : ℂ) ^ 2

/-- The form `(Im z)² dz`. -/
def imSq : ℂ → ℂ := fun z => (z.im : ℂ) ^ 2

theorem append_one_one {α : Type*} (a b : α) : Fin.append ![a] ![b] = ![a, b] := by
  funext j; fin_cases j <;> rfl

/-- Handles first: on `ℂ` with `t = -id`, `g = k = 1`, `A'_1 = [0, 1]`, `B'_1 = [0, 2]`,
`A_λ = B_λ = [0, i]` and `v = ((Re z)² dz, (Im z)² dz)`, the handle block of `Π` is `8` and the
`λ` block `1/2`; listing the `λ` cycles first would give `diag(1/2, 8)`.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem branchedPrymPeriodMatrix_handles_first :
    branchedPrymPeriodMatrix (g := 1) (k := 1) (Neg.neg : ℂ → ℂ) ![linePath 1] ![linePath 2]
      ![linePath I] ![linePath I] ![reSq, imSq] = !![8, 0; 0, 1 / 2] := by
  have p1 : ∀ r : ℝ, prymPeriod (Neg.neg : ℂ → ℂ) reSq (linePath r) = 2 * r ^ 3 / 3 := fun r => by
    rw [prymPeriod_sq_linePath reSq (r ^ 2) r (fun s => by simp [reSq]; ring)
      (fun s => by simp [reSq]; ring)]
    ring
  have p2 : ∀ r : ℝ, prymPeriod (Neg.neg : ℂ → ℂ) imSq (linePath r) = 0 := fun r => by
    rw [prymPeriod_sq_linePath imSq 0 r (fun s => by simp [imSq]) (fun s => by simp [imSq])]
    ring
  have p3 : prymPeriod (Neg.neg : ℂ → ℂ) reSq (linePath I) = 0 := by
    rw [prymPeriod_sq_linePath reSq 0 I (fun s => by simp [reSq]) (fun s => by simp [reSq])]
    ring
  have p4 : prymPeriod (Neg.neg : ℂ → ℂ) imSq (linePath I) = 2 * I / 3 := by
    rw [prymPeriod_sq_linePath imSq 1 I (fun s => by simp [imSq]) (fun s => by simp [imSq])]
    ring
  have hA : (of fun i j : Fin (1 + 1) => prymPeriod (Neg.neg : ℂ → ℂ) (![reSq, imSq] j)
      (Fin.append ![linePath 1] ![linePath I] i)) = !![2 / 3, 0; 0, 2 * I / 3] := by
    rw [append_one_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p3, p4, show linePath 1 = linePath ((1 : ℝ) : ℂ) by simp, p1, p2]
  have p5 : integralAlong reSq (linePath I) = 0 := by
    rw [integralAlong_sq_linePath reSq 0 I (fun s => by simp [reSq])]; ring
  have p6 : integralAlong imSq (linePath I) = I / 3 := by
    rw [integralAlong_sq_linePath imSq 1 I (fun s => by simp [imSq])]; ring
  have hB : (of fun i j : Fin (1 + 1) => Fin.append
      (prymPeriod (Neg.neg : ℂ → ℂ) (![reSq, imSq] j) ∘ ![linePath 2])
      (integralAlong (![reSq, imSq] j) ∘ ![linePath I]) i) = !![16 / 3, 0; 0, I / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Fin.append, Fin.addCases, p5, p6,
        show linePath 2 = linePath ((2 : ℝ) : ℂ) by simp, p1, p2]
  have hinv : (!![2 / 3, 0; 0, 2 * I / 3] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![3 / 2, 0; 0, 3 / (2 * I)] := inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  rw [branchedPrymPeriodMatrix, hA, hB, hinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  norm_num

section ChartCircle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The circle of radius `r` about `z` in the chart at `z`, run once over `s ∈ [0, 1]`:
`s ↦ ζ⁻¹(ζ(z) + r e^{2πis})`. -/
def chartCircle (z : X) (r : ℝ) : ℝ → X := fun s =>
  (extChartAt 𝓘(ℂ) z).symm (circleMap (extChartAt 𝓘(ℂ) z z) r (2 * π * s))

/-- When the chart circle lies in the chart at `z`, the winding of `dφ` along it is the chart
integral that `HasWindingAt` reads. -/
theorem fieldWinding_chartCircle (dφ : X → ℂ) (z : X) {r : ℝ}
    (hr : ∀ θ, circleMap (extChartAt 𝓘(ℂ) z z) r θ ∈ (extChartAt 𝓘(ℂ) z).target) :
    fieldWinding dφ (chartCircle z r) =
      (circleIntegral (chartCoeff dφ z) (extChartAt 𝓘(ℂ) z z) r).re / π := by
  set c := extChartAt 𝓘(ℂ) z z with hc
  set e := extChartAt 𝓘(ℂ) z with he
  have key : ∀ t : ℝ, dφ (chartCircle z r t) *
      deriv (extChartAt 𝓘(ℂ) (chartCircle z r t) ∘ chartCircle z r) t =
      ((2 * π : ℝ) : ℂ) * (deriv (circleMap c r) (2 * π * t) •
        chartCoeff dφ z (circleMap c r (2 * π * t))) := by
    intro t
    set y := circleMap c r (2 * π * t) with hy
    have hsrc : y ∈ (e.symm.trans (extChartAt 𝓘(ℂ) (e.symm y))).source := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨hr _, mem_extChartAt_source _⟩
    have hT : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) (e.symm y) ∘ e.symm) y := by
      have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ)) (n := ω) (e.symm y) z hsrc
      rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
      exact h.differentiableAt (by simp)
    have hγ : HasDerivAt (fun s : ℝ => circleMap c r (2 * π * s))
        ((2 * π * 1) • (circleMap 0 r (2 * π * t) * I)) t :=
      (hasDerivAt_circleMap c r (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
    have hcomp : HasDerivAt (extChartAt 𝓘(ℂ) (chartCircle z r t) ∘ chartCircle z r)
        (deriv (extChartAt 𝓘(ℂ) (e.symm y) ∘ e.symm) y *
          ((2 * π * 1) • (circleMap 0 r (2 * π * t) * I))) t :=
      hT.hasDerivAt.comp t hγ
    rw [hcomp.deriv, deriv_circleMap, chartCoeff]
    change dφ (e.symm y) * _ = _ * (_ • (dφ (e.symm y) * _))
    simp only [Complex.real_smul, smul_eq_mul, mul_one]
    push_cast
    ring
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  rw [fieldWinding, integralAlong, intervalIntegral.integral_congr fun t _ => key t,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun θ => deriv (circleMap c r) θ • chartCoeff dφ z (circleMap c r θ)) h2π,
    mul_zero, mul_one, Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ h2π,
    ofReal_one, one_mul, circleIntegral]

end ChartCircle

/-- `HasWindingAt` and `fieldWinding` read `dφ` in one unit: `dφ` winds `w` times around `z`
exactly when, on every small circle about `z` in the chart at `z`, its `fieldWinding` is `w`.
So the winding at a point and the winding along a cycle share one normalisation,
`(2π)⁻¹ ∮ dφ`, and a radius `R` enters neither.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
theorem hasWindingAt_iff_fieldWinding_chartCircle {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (dφ : X → ℂ) (z : X) (w : ℝ) :
    HasWindingAt dφ z w ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), fieldWinding dφ (chartCircle z r) = w := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) z)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), fieldWinding dφ (chartCircle z r) =
      (circleIntegral (chartCoeff dφ z) (extChartAt 𝓘(ℂ) z z) r).re / π := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    refine fieldWinding_chartCircle dφ z fun θ => hball ?_
    rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
      abs_of_pos hr.1]
    exact hr.2
  exact Filter.eventually_congr (hev.mono fun r hr => by rw [hr])

end TwistCorrelatorSanity

namespace ComplementaryLemmas.BranchedCover

/-- The insertion is that of the compactified boson: for `(q, q̄)` in the momentum lattice `Γ_R` it
is the same for two branches of a field counted modulo `2πR`.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
theorem windingVertex_eq_of_compactify_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {C : Type} {R : ℝ} (hR : R ≠ 0) {q : ℝ × ℝ} (hq : q ∈ momentumLattice R)
    (φ ψ : C → C(X, ℝ)) (dφ : C → X → ℂ) (h : ∀ c, compactify X R (φ c) = compactify X R (ψ c))
    (z : X) : windingVertex (fun c => φ c) dφ q z = windingVertex (fun c => ψ c) dφ q z := by
  obtain ⟨⟨n, m⟩, rfl⟩ := hq
  refine congrArg (indicator _) (funext fun c => ?_)
  have h1 : ((φ c z : ℝ) : AddCircle (2 * π * R)) = (ψ c z : ℝ) := congrArg (fun f => f z) (h c)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := h1
  rw [zsmul_eq_mul] at hk
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n * k, ?_⟩
  have h2 : (φ c z : ℂ) = ψ c z + k * (2 * π * R) := by
    have h3 : φ c z = ψ c z + k * (2 * π * R) := by linarith
    exact_mod_cast congrArg ofReal h3
  have h3 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR
  rw [h2]
  simp only [momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  field_simp
  ring

/-- For a symmetric `Π` with invertible imaginary part,
`φ_cl = πR (n · Re u + (m - Re Π n) · (Im Π)⁻¹ · Im u)`. -/
theorem classicalSoliton_eq {n : ℕ} {Y : Type*} (R : ℝ) {P : Matrix (Fin n) (Fin n) ℂ}
    (hs : P.IsSymm) (hP : IsUnit (P.map im).det) (u : Y → Fin n → ℂ) (m : Fin n → ℚ)
    (k : Fin n → ℤ) (x : Y) :
    classicalSoliton R P u m k x = π * R * ((fun i => (k i : ℝ)) ⬝ᵥ (fun i => (u x i).re) +
      ((fun i => (m i : ℝ)) - P.map re *ᵥ fun i => (k i : ℝ)) ᵥ* (P.map im)⁻¹ ⬝ᵥ
        fun i => (u x i).im) := by
  have hk : (fun i => (k i : ℝ)) = (P.map im *ᵥ fun i => (k i : ℝ)) ᵥ* (P.map im)⁻¹ := by
    rw [← vecMul_transpose, (hs.map im).eq, vecMul_vecMul, mul_nonsing_inv _ hP, vecMul_one]
  have h1 : ∀ z : ℂ, 2 * (-(1 / 2) * I * π * R * z).re = π * R * z.im := fun z => by
    have : -(1 / 2) * I * π * R * z = ((π * R / 2 : ℝ) : ℂ) * (-I * z) := by push_cast; ring
    rw [this, re_ofReal_mul, neg_mul, Complex.neg_re, I_mul_re, neg_neg]; ring
  rw [classicalSoliton, h1]
  congr 1
  conv_rhs => enter [1, 1]; rw [hk]
  simp only [dotProduct, im_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ((((fun i => (m i : ℂ)) - P.map (starRingEnd ℂ) *ᵥ fun i => (k i : ℂ)) ᵥ*
      ((P.map im)⁻¹.map ofReal)) i) =
      ((((fun i => (m i : ℝ)) - P.map re *ᵥ fun i => (k i : ℝ)) ᵥ* (P.map im)⁻¹) i : ℝ) +
        I * (((P.map im *ᵥ fun i => (k i : ℝ)) ᵥ* (P.map im)⁻¹) i : ℝ) := by
    simp only [vecMul, dotProduct, ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (((fun i => (m i : ℂ)) - P.map (starRingEnd ℂ) *ᵥ fun i => (k i : ℂ)) j) =
        ((((fun i => (m i : ℝ)) - P.map re *ᵥ fun i => (k i : ℝ)) j : ℝ) : ℂ) +
          I * ((P.map im *ᵥ fun i => (k i : ℝ)) j : ℝ) := by
      simp only [Pi.sub_apply, mulVec, dotProduct, map_apply, ofReal_sub, ofReal_sum, ofReal_mul,
        ofReal_ratCast, ofReal_intCast, Finset.mul_sum]
      rw [sub_add, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have h4 : (starRingEnd ℂ) (P j l) = (P j l).re - I * (P j l).im := by
        apply Complex.ext <;> simp
      rw [h4]; ring
    rw [h3, map_apply]; push_cast; ring
  rw [h2]
  simp [add_mul, mul_assoc]
  ring

/-- The labels fit the period matrix: along `A_λ`, where `u` grows by `e_λ`, the classical field
grows by `πRw` with `w ≡ a_λ (mod 2)`, and along `B_λ`, where `u` grows by the Prym period
`2 Π e_λ`, by `πRw` with `w ≡ b_λ (mod 2)`.
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
theorem exists_branchedClassicalField_eq_add {g k : ℕ} {Y : Type*} (R : ℝ)
    {P : Matrix (Fin (g + k)) (Fin (g + k)) ℂ} (hs : P.IsSymm) (hP : IsUnit (P.map im).det)
    (u : Y → Fin (g + k) → ℂ) (a b : Fin k → ZMod 2) (mn : classicalLabels g a b) (l : Fin k)
    {x y : Y} : (u y = u x + Pi.single (Fin.natAdd g l) 1 → ∃ w : ℤ, (w : ZMod 2) = a l ∧
        branchedClassicalField R P u a b mn y = branchedClassicalField R P u a b mn x + π * R * w) ∧
      (u y = u x + 2 • P.col (Fin.natAdd g l) → ∃ w : ℤ, (w : ZMod 2) = b l ∧
        branchedClassicalField R P u a b mn y =
          branchedClassicalField R P u a b mn x + π * R * w) := by
  have key : ∀ c : Fin (g + k) → ℂ, u y = u x + c → branchedClassicalField R P u a b mn y =
      branchedClassicalField R P u a b mn x + π * R * ((fun i => (mn.1.2 i : ℝ)) ⬝ᵥ
        (fun i => (c i).re) + ((fun i => (mn.1.1 i : ℝ)) - P.map re *ᵥ fun i => (mn.1.2 i : ℝ)) ᵥ*
          (P.map im)⁻¹ ⬝ᵥ fun i => (c i).im) := fun c h => by
    rw [branchedClassicalField, classicalSoliton_eq R hs hP, classicalSoliton_eq R hs hP, h]
    have h1 : (fun i => ((u x + c) i).re) = (fun i => (u x i).re) + fun i => (c i).re := rfl
    have h2 : (fun i => ((u x + c) i).im) = (fun i => (u x i).im) + fun i => (c i).im := rfl
    rw [h1, h2, dotProduct_add, dotProduct_add]
    ring
  refine ⟨fun h => ⟨_, mn.2.2.2 l, ?_⟩, fun h => ?_⟩
  · have h1 : (fun i => ((Pi.single (Fin.natAdd g l) 1 : Fin (g + k) → ℂ) i).re) =
        Pi.single (Fin.natAdd g l) 1 := by ext i; simp [Pi.single_apply, apply_ite re]
    have h2 : (fun i => ((Pi.single (Fin.natAdd g l) 1 : Fin (g + k) → ℂ) i).im) = 0 := by
      ext i; simp [Pi.single_apply, apply_ite im]
    rw [key _ h, h1, h2, dotProduct_single_one, dotProduct_zero, add_zero]
  · obtain ⟨c, hc⟩ := mn.2.2.1 l
    refine ⟨2 * c + (b l).val, ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_zmod_val, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
    have h1 : (fun i => ((2 • P.col (Fin.natAdd g l)) i).re) =
        2 • (P.map re *ᵥ Pi.single (Fin.natAdd g l) 1) := by ext i; simp
    have h2 : (fun i => ((2 • P.col (Fin.natAdd g l)) i).im) =
        2 • (P.map im *ᵥ Pi.single (Fin.natAdd g l) 1) := by ext i; simp
    have h3 : (mn.1.1 (Fin.natAdd g l) : ℝ) = c + (b l).val / 2 := by rw [hc]; push_cast; ring
    rw [key _ h, h1, h2, dotProduct_smul, dotProduct_smul, ← dotProduct_mulVec, mulVec_mulVec,
      nonsing_inv_mul _ hP, one_mulVec, sub_dotProduct, dotProduct_single_one,
      dotProduct_single_one, dotProduct_mulVec, ← mulVec_transpose, (hs.map re).eq,
      dotProduct_single_one, h3]
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    ring

/-- The Prym period matrix of a compact double cover is symmetric with positive definite imaginary
part, so it defines a theta function and a Prym variety.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem branchedPrymPeriodMatrix_isSymm_and_posDef {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] {g k : ℕ}
    (hY : Module.finrank ℂ (holomorphicOneForms Y) = g + g + k)
    {t : Y → Y} (ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω t) {A' B' : Fin g → ℝ → Y} {AL BL : Fin k → ℝ → Y}
    (h : IsCanonicalLoopSystem (Fin.append (Fin.append A' fun i => t ∘ A' i) AL)
      (Fin.append (Fin.append B' fun i => t ∘ B' i) BL)) {v : Fin (g + k) → Y → ℂ}
    (hv : IsBranchedPrymBasis t A' AL v) :
    (branchedPrymPeriodMatrix t A' B' AL BL v).IsSymm ∧
      ((branchedPrymPeriodMatrix t A' B' AL BL v).map im).PosDef :=
  isSymm_and_posDef_branchedPrymPeriodMatrix hY ht h hv

section Torus

open QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky

/-- The sheet interchange `z ↦ -z` of the square torus over the sphere. -/
def torusNeg (p : SquareTorus) : SquareTorus := (-p.1, -p.2)

theorem torusNeg_proj (w : ℂ) : torusNeg (proj w) = proj (-w) :=
  Prod.ext (AddCircle.coe_neg 1).symm (AddCircle.coe_neg 1).symm

theorem pullbackForm_torusNeg (η : SquareTorus → ℂ) (p : SquareTorus) :
    pullbackForm torusNeg η p = -η (torusNeg p) := by
  set z := extChartAt 𝓘(ℂ) p p with hz
  have hp : proj z = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  obtain ⟨c, hc⟩ := eventually_chartAt_proj (torusNeg p) (-z) (by
    rw [← torusNeg_proj, hp]; exact mem_chart_source ℂ _)
  have h1 : HasDerivAt
      (extChartAt 𝓘(ℂ) (torusNeg p) ∘ torusNeg ∘ (extChartAt 𝓘(ℂ) p).symm) (-1) z := by
    refine ((hasDerivAt_id z).neg.add_const c).congr_of_eventuallyEq ?_
    filter_upwards [continuous_neg.continuousAt.eventually hc] with w hw
    exact (congrArg (extChartAt 𝓘(ℂ) (torusNeg p)) (torusNeg_proj w)).trans hw
  rw [pullbackForm, h1.deriv, mul_neg_one]

theorem integralAlong_torusLine (c v : ℂ) :
    integralAlong (fun _ : SquareTorus => c) (fun t : ℝ => proj (t * v)) = c * v := by
  have h1 : ∀ t : ℝ, deriv (extChartAt 𝓘(ℂ) (proj (t * v)) ∘ fun t : ℝ => proj (t * v)) t = 1 * v :=
    fun t => (hasDerivAt_extChartAt_proj_comp (φ := fun t : ℝ => (t : ℂ) * v)
      ((hasDerivAt_id' t).ofReal_comp.mul_const v) (mem_chart_source ℂ _)).deriv
  simp only [integralAlong, h1]
  simp

theorem prymPeriod_torusLine (c v : ℂ) :
    prymPeriod torusNeg (fun _ => c) (fun t : ℝ => proj (t * v)) = 2 * c * v := by
  have h : (torusNeg ∘ fun t : ℝ => proj (t * v)) = fun t : ℝ => proj (t * -v) :=
    funext fun t => (torusNeg_proj _).trans (by rw [mul_neg])
  rw [prymPeriod, h, integralAlong_torusLine, integralAlong_torusLine]
  ring

theorem cycleA_eq (i : Fin 1) : cycleA i = fun t : ℝ => proj (t * 1) :=
  funext fun t => by rw [mul_one]; rfl

theorem append_cycleA (i : Fin (0 + 1)) :
    Fin.append (![] : Fin 0 → ℝ → SquareTorus) cycleA i = fun t : ℝ => proj (t * 1) := by
  induction i using Fin.addCases with
  | left i => exact i.elim0
  | right i => rw [Fin.append_right, cycleA_eq]

/-- A real example: on the torus `ℂ / (ℤ + iℤ)`, the double cover of the sphere branched at the four
half-periods with the sheet interchange `z ↦ -z`, the form `dz / 2` is the normalised Prym
differential for `A_λ = [t]`.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem isBranchedPrymBasis_torus :
    IsBranchedPrymBasis (g := 0) (k := 1) torusNeg ![] cycleA fun _ _ => 1 / 2 := by
  have hone : IsFirstKind fun _ : SquareTorus => (1 / 2 : ℂ) := by
    have h : ∀ p, chartCoeff (fun _ : SquareTorus => (1 / 2 : ℂ)) p = fun _ => 1 / 2 :=
      fun p => chartCoeff_eq _ p
    exact ⟨fun p => by rw [h]; exact analyticAt_const.meromorphicAt,
      fun p => by rw [h]; exact analyticAt_const.meromorphicOrderAt_nonneg⟩
  refine ⟨fun _ => ⟨hone, pullbackForm_torusNeg _⟩, fun η hη => ?_, fun i j => ?_⟩
  · obtain ⟨c, hc⟩ := exists_eventuallyEq_const η hη.1
    refine ⟨fun _ => 2 * c, hc.mono fun p hp => ?_⟩
    rw [hp, Finset.sum_const, Finset.card_univ]
    simp
    ring
  · rw [if_pos (Fin.ext (by omega)), append_cycleA, prymPeriod_torusLine]
    norm_num

/-- The Prym period matrix of the torus over the sphere is `(i/2)`, half the ratio `i` of its
periods.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
theorem branchedPrymPeriodMatrix_torus :
    branchedPrymPeriodMatrix (g := 0) (k := 1) torusNeg ![] ![] cycleA cycleB (fun _ _ => 1 / 2) =
      of fun _ _ => I / 2 := by
  have hA : (of fun i _ : Fin (0 + 1) => prymPeriod torusNeg (fun _ => (1 / 2 : ℂ))
      (Fin.append ![] cycleA i)) = 1 := by
    ext i j
    rw [of_apply, append_cycleA, prymPeriod_torusLine, one_apply, if_pos (Fin.ext (by omega))]
    norm_num
  rw [branchedPrymPeriodMatrix, hA, inv_one, mul_one]
  ext i j
  rw [of_apply, of_apply]
  induction i using Fin.addCases with
  | left i => exact i.elim0
  | right i =>
    rw [Fin.append_right, Function.comp_apply]
    exact (integralAlong_torusLine _ _).trans (by ring)

end Torus

end ComplementaryLemmas.BranchedCover
