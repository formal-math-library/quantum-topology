/-
Coordinates near the poles of the slope on the four-torus and near the centres of the caps.
-/
import Canon.Lemmas.CassonGordon.Trefoil.HexSlope
import Canon.Lemmas.CassonGordon.Trefoil.TorusPairs
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Coordinates of the ends and of the caps

The parameters are the points `y` of `ℝ⁴` with `0 < y 0 < 1/8`.  For each residue `j` they cover
an end of the part of the 4-torus where the slope of the second pair is large, by
`Hex.endPoint j`, and a punctured disc times a torus, by `Hex.capPoint j`.  In both, the radial
coordinate is `y 0` and the slope is the inverse of `Hex.slopeParam y`; the two maps have the same
fibres, and for the first pair the circle bounded by the disc is the circle `y 1`.

## Main definitions

* `Knot.CassonGordon.Hex.capRadius`: a radius on which the three pole sections differ.
* `Knot.CassonGordon.Hex.endPoint`, `Knot.CassonGordon.Hex.capPoint`.

## Main results

* `Knot.CassonGordon.Hex.endPoint_eq_iff`, `Knot.CassonGordon.Hex.capPoint_eq_iff`: the fibres.
* `Knot.CassonGordon.Hex.exists_endPoint`, `Knot.CassonGordon.Hex.slope_base_endPoint`: the range.
* `Knot.CassonGordon.Hex.isLocalDiffeomorphAt_endPoint`,
  `Knot.CassonGordon.Hex.isLocalDiffeomorphAt_capPoint`.
-/

open Set Filter Topology Complex Function Metric
open scoped Real PeriodPair Manifold ContDiff
open Manifold (FlatTorus polar)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

theorem turn_iterate_halfPoint_ne {k : ZMod 3} (hk : k ≠ 0) :
    turn^[k.val] halfPoint ≠ halfPoint := by
  intro h
  have h1 : omega ^ k.val = 1 := by
    have h' := wp_turn_iterate k.val halfPoint
    rw [h] at h'
    exact mul_right_cancel₀ wp_halfPoint_ne_zero (h'.symm.trans (one_mul _).symm)
  exact hk (phase_eq_one_iff.1 (Circle.ext (by rw [coe_phase, h1, Circle.coe_one])))

/-- There is a radius on which the sections at the three poles differ. -/
theorem exists_capRadius : ∃ R : ℝ, 0 < R ∧ R ≤ sections.r ∧ ∀ k : ZMod 3, k ≠ 0 →
    ∀ u ∈ ball (0 : ℂ) R,
      turn^[k.val] (classOf (sections.ψ (omega ^ k.val * u))) ≠ classOf (sections.ψ u) := by
  have hψ : ContinuousAt (fun u => classOf (sections.ψ u)) 0 :=
    continuous_classOf.continuousAt.comp
      (sections.analytic_ψ 0 (mem_ball_self sections.r_pos)).continuousAt
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ k : ZMod 3, k ≠ 0 →
      turn^[k.val] (classOf (sections.ψ (omega ^ k.val * u))) ≠ classOf (sections.ψ u) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = 0
    · exact Eventually.of_forall fun u h => absurd hk h
    have hl : Tendsto (fun u : ℂ => omega ^ k.val * u) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (omega ^ k.val)
    have h1 : ContinuousAt
        (fun u => turn^[k.val] (classOf (sections.ψ (omega ^ k.val * u)))) 0 :=
      (continuous_turn.iterate k.val).continuousAt.comp
        (ContinuousAt.comp (g := fun u => classOf (sections.ψ u)) (by simpa using hψ)
          (continuous_const_mul _).continuousAt)
    refine ((h1.prodMk hψ).eventually (isClosed_diagonal.isOpen_compl.mem_nhds ?_)).mono
      fun u hu _ h => hu h
    simpa [sections.ψ_zero, ← classOf_half] using turn_iterate_halfPoint_ne hk
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hev
  exact ⟨min R sections.r, lt_min hR sections.r_pos, min_le_right _ _, fun k hk u hu =>
    hball (ball_subset_ball (min_le_left _ _) hu) k hk⟩

/-- The radius of the ends. -/
def capRadius : ℝ := Classical.choose exists_capRadius

theorem capRadius_pos : 0 < capRadius := (Classical.choose_spec exists_capRadius).1

theorem capRadius_le : capRadius ≤ sections.r := (Classical.choose_spec exists_capRadius).2.1

theorem capRadius_lt_one : capRadius < 1 := capRadius_le.trans_lt sections.r_lt_one

theorem eq_of_poleSection_eq {i j : ZMod 3} {u : ℂ} (hu : ‖u‖ < capRadius)
    (h : turn^[i.val] (classOf (sections.ψ (omega ^ i.val * u))) =
      turn^[j.val] (classOf (sections.ψ (omega ^ j.val * u)))) : i = j := by
  by_contra hne
  refine (Classical.choose_spec exists_capRadius).2.2 (i - j) (sub_ne_zero.2 hne)
    (omega ^ j.val * u) (mem_ball_zero_iff.2
      (by rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul]; exact hu)) ?_
  have e1 : omega ^ (i - j).val * (omega ^ j.val * u) = omega ^ i.val * u := by
    rw [← mul_assoc, ← coe_phase, ← coe_phase, ← Circle.coe_mul, ← phase_add, sub_add_cancel,
      coe_phase]
  rw [e1]
  have h' := congrArg (turn^[(-j).val]) h
  rw [← iterate_add_apply, ← iterate_add_apply, ← turn_iterate_mod ((-j).val + i.val),
    ← turn_iterate_mod ((-j).val + j.val), ← ZMod.val_add, ← ZMod.val_add, neg_add_cancel,
    ← sub_eq_neg_add] at h'
  exact h'

/-- The parameters. -/
def Param : Set (EuclideanSpace ℝ (Fin 4)) := {y | 0 < y 0 ∧ y 0 < 1 / 8}

theorem isOpen_param : IsOpen Param := by
  have h : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := PiLp.continuous_apply 2 _ 0
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem isPreconnected_param : IsPreconnected Param := by
  have h : IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin 4) => y 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ((convex_halfSpace_gt h 0).inter (convex_halfSpace_lt h _)).isPreconnected

/-- The reciprocal of the slope on the ends. -/
def slopeParam (y : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  polar (-(2 * π)) (8 * capRadius * y 0, y 3)

theorem norm_slopeParam {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    ‖slopeParam y‖ = 8 * capRadius * y 0 :=
  Manifold.norm_polar _ (by have := capRadius_pos; have := hy.1; positivity)

theorem norm_slopeParam_lt {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    ‖slopeParam y‖ < capRadius := by
  rw [norm_slopeParam hy]
  nlinarith [capRadius_pos, hy.2]

theorem slopeParam_ne_zero {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    slopeParam y ≠ 0 := by
  rw [← norm_pos_iff, norm_slopeParam hy]
  have := capRadius_pos
  have := hy.1
  positivity

/-- The shift of the time of an end. -/
def shiftVector (j : ZMod 3) : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 0, (j.val : ℝ) / 3]

theorem slopeParam_sub (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) :
    slopeParam (y - shiftVector j) = omega ^ j.val * slopeParam y := by
  have h : ((-(2 * π) * (y 3 - (j.val : ℝ) / 3) : ℝ) : ℂ) * I =
      (j.val : ℂ) * ((2 * π / 3 : ℝ) * I) + ((-(2 * π) * y 3 : ℝ) : ℂ) * I := by
    push_cast
    ring
  simp only [slopeParam, polar, shiftVector, PiLp.sub_apply, Matrix.cons_val, sub_zero]
  rw [h, Complex.exp_add, Complex.exp_nat_mul, omega]
  ring

/-- The end at the first pole, in coordinates. -/
def endLift (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 1 + 2 * y 2, y 2, toComplex.symm (sections.ψ (slopeParam y)) 0,
    toComplex.symm (sections.ψ (slopeParam y)) 1]

/-- The ends. -/
def endPoint (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) : FlatTorus 4 :=
  deck₄ (0, j) (proj (endLift (y - shiftVector j)))

/-- The caps, in coordinates. -/
def capLift (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(j.val : ℝ) / 3 + (polar (2 * π) (y 0, y 1)).re, (polar (2 * π) (y 0, y 1)).im, y 2, y 3]

/-- The caps. -/
def capPoint (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) : FlatTorus 4 := proj (capLift j y)

theorem fibre_endLift (y : EuclideanSpace ℝ (Fin 4)) :
    fibre (d := 2) (proj (endLift y)) = proj (!₂[y 1 + 2 * y 2, y 2] : Plane) := by
  rw [fibre_proj₄]
  rfl

theorem base_endLift (y : EuclideanSpace ℝ (Fin 4)) :
    base (proj (endLift y)) = classOf (sections.ψ (slopeParam y)) := by
  rw [base_proj, classOf]
  exact congrArg proj (PiLp.ext fun i => by fin_cases i <;> rfl)

theorem base_endPoint (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) :
    base (endPoint j y) = turn^[j.val] (classOf (sections.ψ (omega ^ j.val * slopeParam y))) := by
  rw [endPoint, deck₄, base_join₄, base_endLift, slopeParam_sub]
  simp [deck]

theorem fibre_endPoint (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) :
    fibre (d := 2) (endPoint j y) = turn^[j.val] (proj (!₂[y 1 + 2 * y 2, y 2] : Plane)) := by
  rw [endPoint, deck₄, fibre_join₄, fibre_endLift]
  simp [deck, shiftVector]

theorem slope_base_endPoint (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    slope (base (endPoint j y)) = (slopeParam y)⁻¹ := by
  rw [base_endPoint, slope_turn_iterate, slope_classOf, sections.ratio_ψ _ (by
    simpa using (norm_slopeParam_lt hy).trans_le capRadius_le), mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_mul]

theorem slope_base_endPoint_gt (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    capRadius⁻¹ < ‖slope (base (endPoint j y))‖ := by
  rw [slope_base_endPoint j hy, norm_inv]
  exact inv_strictAnti₀ (norm_pos_iff.2 (slopeParam_ne_zero hy)) (norm_slopeParam_lt hy)

theorem turn_iterate_injective (k : ℕ) : Injective (turn^[k]) :=
  (LeftInverse.injective (g := turn ∘ turn) turn_turn_turn).iterate k

/-- The relation of two parameters with the same images. -/
def SameParam (y y' : EuclideanSpace ℝ (Fin 4)) : Prop :=
  y 0 = y' 0 ∧ ∀ i : Fin 4, i ≠ 0 → ∃ n : ℤ, y' i - y i = n

theorem slopeParam_eq_iff {y y' : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) (hy' : y' ∈ Param) :
    slopeParam y = slopeParam y' ↔ y 0 = y' 0 ∧ ∃ n : ℤ, y' 3 - y 3 = n := by
  have hR := capRadius_pos
  rw [slopeParam, slopeParam, Manifold.polar_eq_iff (by have := hy.1; positivity)
    (by have := hy'.1; positivity)]
  refine and_congr ?_ (exists_congr fun n => ?_)
  · exact mul_right_inj' (by positivity)
  · have h2 : (2 * π) ≠ 0 := by positivity
    constructor
    · intro h
      apply mul_left_cancel₀ h2
      linarith
    · intro h
      rw [← h]
      ring

/-- **The fibres of the ends.** -/
theorem endPoint_eq_iff {j j' : ZMod 3} {y y' : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param)
    (hy' : y' ∈ Param) : endPoint j y = endPoint j' y' ↔ j = j' ∧ SameParam y y' := by
  constructor
  · intro h
    have hu : slopeParam y = slopeParam y' := by
      have := congrArg (fun q => slope (base q)) h
      simp only [slope_base_endPoint _ hy, slope_base_endPoint _ hy'] at this
      exact inv_injective this
    have hb := congrArg base h
    rw [base_endPoint, base_endPoint, ← hu] at hb
    obtain rfl := eq_of_poleSection_eq (norm_slopeParam_lt hy) hb
    obtain ⟨h0, n, hn⟩ := (slopeParam_eq_iff hy hy').1 hu
    have hf := congrArg (fibre (d := 2)) h
    rw [fibre_endPoint, fibre_endPoint] at hf
    have hf' := Manifold.FlatTorus.proj_eq_proj_iff.1 (turn_iterate_injective _ hf)
    obtain ⟨a, ha⟩ := hf' 0
    obtain ⟨b, hb'⟩ := hf' 1
    simp only [Matrix.cons_val] at ha hb'
    refine ⟨rfl, h0, fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨a - 2 * b, by push_cast; linarith⟩
    · exact ⟨b, hb'⟩
    · exact ⟨n, hn⟩
  · rintro ⟨rfl, h0, h⟩
    obtain ⟨a, ha⟩ := h 1 (by decide)
    obtain ⟨b, hb⟩ := h 2 (by decide)
    have hu := (slopeParam_eq_iff hy hy').2 ⟨h0, h 3 (by decide)⟩
    rw [← join₄_fibre_base (endPoint j y), ← join₄_fibre_base (endPoint j y'), base_endPoint,
      base_endPoint, fibre_endPoint, fibre_endPoint, hu]
    congr 2
    refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨a + 2 * b, by simp only [Matrix.cons_val, Fin.zero_eta]; push_cast; linarith⟩
    · exact ⟨b, by simp only [Matrix.cons_val, Fin.mk_one]; exact hb⟩

/-- **The fibres of the caps.** -/
theorem capPoint_eq_iff {j j' : ZMod 3} {y y' : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param)
    (hy' : y' ∈ Param) : capPoint j y = capPoint j' y' ↔ j = j' ∧ SameParam y y' := by
  constructor
  · intro h
    have h' := Manifold.FlatTorus.proj_eq_proj_iff.1 h
    set P := polar (2 * π) (y 0, y 1)
    set P' := polar (2 * π) (y' 0, y' 1)
    have hP : ‖P‖ < 1 / 8 := by rw [Manifold.norm_polar _ hy.1.le]; exact hy.2
    have hP' : ‖P'‖ < 1 / 8 := by rw [Manifold.norm_polar _ hy'.1.le]; exact hy'.2
    obtain ⟨a, ha⟩ := h' 0
    obtain ⟨b, hb⟩ := h' 1
    simp only [capLift, Matrix.cons_val] at ha hb
    have hre := abs_re_le_norm P
    have hre' := abs_re_le_norm P'
    have him := abs_im_le_norm P
    have him' := abs_im_le_norm P'
    rw [abs_le] at hre hre' him him'
    obtain rfl : b = 0 := by
      have h1 : (b : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < b := by linarith
      have : b < 1 := by exact_mod_cast h1
      have : -1 < b := by exact_mod_cast h2
      omega
    have hj : 3 * a = (j'.val : ℤ) - j.val := by
      have h1 : ((3 * a - ((j'.val : ℤ) - j.val) : ℤ) : ℝ) < 1 := by push_cast; linarith
      have h2 : (-1 : ℝ) < ((3 * a - ((j'.val : ℤ) - j.val) : ℤ) : ℝ) := by push_cast; linarith
      have : 3 * a - ((j'.val : ℤ) - j.val) < 1 := by exact_mod_cast h1
      have : -1 < 3 * a - ((j'.val : ℤ) - j.val) := by exact_mod_cast h2
      omega
    have := ZMod.val_lt j
    have := ZMod.val_lt j'
    obtain rfl : j = j' := ZMod.val_injective 3 (by omega)
    obtain rfl : a = 0 := by omega
    have hPP : P = P' := Complex.ext (by push_cast at ha; linarith) (by push_cast at hb; linarith)
    obtain ⟨h0, n, hn⟩ := (Manifold.polar_eq_iff hy.1 hy'.1).1 hPP
    refine ⟨rfl, h0, fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · refine ⟨-n, mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) ?_⟩
      push_cast
      simp only [Fin.mk_one] at *
      linarith
    · simpa [capLift] using h' 2
    · simpa [capLift] using h' 3
  · rintro ⟨rfl, h0, h⟩
    obtain ⟨n, hn⟩ := h 1 (by decide)
    have hP : polar (2 * π) (y 0, y 1) = polar (2 * π) (y' 0, y' 1) :=
      (Manifold.polar_eq_iff hy.1 hy'.1).2 ⟨h0, -n, by push_cast; rw [← hn]; ring⟩
    refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨0, by simp [capLift, hP]⟩
    · exact ⟨0, by simp [capLift, hP]⟩
    · simpa [capLift] using h 2 (by decide)
    · simpa [capLift] using h 3 (by decide)

/-- **The ends cover the part of large slope.** -/
theorem exists_endPoint {q : FlatTorus 4} (hq : capRadius⁻¹ < ‖slope (base q)‖) :
    ∃ j, ∃ y ∈ Param, endPoint j y = q := by
  have hR := capRadius_pos
  set s := slope (base q)
  have hs : s ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hR).trans hq)
  obtain ⟨k, hk, hb⟩ := sections.large _ hs ((inv_anti₀ hR capRadius_le).trans_lt hq)
  set j : ZMod 3 := (k : ZMod 3)
  have hj : j.val = k := ZMod.val_natCast_of_lt hk
  obtain ⟨x, hx⟩ := Manifold.FlatTorus.proj_surjective (deck (-(0, j)) (fibre (d := 2) q))
  set y : EuclideanSpace ℝ (Fin 4) :=
    !₂[‖s⁻¹‖ / (8 * capRadius), x 0 - 2 * x 1, x 1, -(arg s⁻¹ / (2 * π))]
  have hlt : ‖s⁻¹‖ < capRadius := by rw [norm_inv]; exact inv_lt_of_inv_lt₀ hR hq
  have hy : y ∈ Param := by
    refine ⟨?_, ?_⟩
    · show 0 < ‖s⁻¹‖ / (8 * capRadius)
      have := norm_pos_iff.2 (inv_ne_zero hs)
      positivity
    · show ‖s⁻¹‖ / (8 * capRadius) < 1 / 8
      rw [div_lt_iff₀ (by positivity)]
      linarith
  have hu : slopeParam y = s⁻¹ := by
    show polar (-(2 * π)) (8 * capRadius * (‖s⁻¹‖ / (8 * capRadius)), -(arg s⁻¹ / (2 * π))) = s⁻¹
    rw [polar, mul_div_cancel₀ _ (by positivity),
      show -(2 * π) * -(arg s⁻¹ / (2 * π)) = arg s⁻¹ by field_simp]
    exact Complex.norm_mul_exp_arg_mul_I _
  refine ⟨j, y, hy, ?_⟩
  rw [← join₄_fibre_base (endPoint j y), ← join₄_fibre_base q, base_endPoint, fibre_endPoint, hu,
    hj, ← div_eq_mul_inv, ← hb]
  congr 1
  have hxy : (!₂[y 1 + 2 * y 2, y 2] : Plane) = x := by
    ext i
    fin_cases i <;> simp [y]
  rw [hxy, hx]
  have := deck_deck (0, j) (-(0, j)) (fibre (d := 2) q)
  rw [add_neg_cancel, deck_zero] at this
  conv_rhs => rw [← this]
  simp [deck, hj]

/-- The rearrangement of the four coordinates into the pairs used by the two maps. -/
def planes (a b c d : Fin 4) (h : Bijective ![a, b, c, d]) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofBijective
    { toFun := fun y => ((y a, y b), (y c, y d))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun y y' e => PiLp.ext fun i => by
      obtain ⟨k, rfl⟩ := h.2 i
      have e1 : ((y a, y b), (y c, y d)) = ((y' a, y' b), (y' c, y' d)) := e
      simp only [Prod.mk.injEq] at e1
      fin_cases k
      exacts [e1.1.1, e1.1.2, e1.2.1, e1.2.2],
    fun p => ⟨WithLp.toLp 2 (![p.1.1, p.1.2, p.2.1, p.2.2] ∘ (Equiv.ofBijective _ h).symm), by
      have hk : ∀ k, (Equiv.ofBijective _ h).symm (![a, b, c, d] k) = k :=
        (Equiv.ofBijective _ h).symm_apply_apply
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      exacts [congrArg ![p.1.1, p.1.2, p.2.1, p.2.2] (hk 0),
        congrArg ![p.1.1, p.1.2, p.2.1, p.2.2] (hk 1),
        congrArg ![p.1.1, p.1.2, p.2.1, p.2.2] (hk 2),
        congrArg ![p.1.1, p.1.2, p.2.1, p.2.2] (hk 3)]⟩⟩

theorem planes_apply (a b c d : Fin 4) (h : Bijective ![a, b, c, d])
    (y : EuclideanSpace ℝ (Fin 4)) : planes a b c d h y = ((y a, y b), (y c, y d)) := rfl

theorem contDiffAt_endLift {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    ContDiffAt ℝ ∞ endLift y := by
  have hu : slopeParam y ∈ ball (0 : ℂ) sections.r := by
    simpa using (norm_slopeParam_lt hy).trans_le capRadius_le
  have h3 : ContDiffAt ℝ ∞ (fun z => toComplex.symm (sections.ψ (slopeParam z))) y :=
    toComplex.symm.contDiff.contDiffAt.comp y
      ((((sections.analytic_ψ _ hu).contDiffAt (n := ∞)).restrict_scalars ℝ).comp y
        ((Manifold.contDiff_polar _).comp (by fun_prop)).contDiffAt)
  have h := contDiffAt_euclidean.1 h3
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z 1 + 2 * z 2) y
    fun_prop
  · show ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z 2) y
    fun_prop
  · exact h 0
  · exact h 1

theorem isLocalDiffeomorphAt_endLift {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ endLift y := by
  have hu : slopeParam y ∈ ball (0 : ℂ) sections.r := by
    simpa using (norm_slopeParam_lt hy).trans_le capRadius_le
  have hψ := sections.analytic_ψ _ hu
  have hne := slopeParam_ne_zero hy
  -- the derivative of the section does not vanish
  have hd : deriv sections.ψ (slopeParam y) ≠ 0 := by
    intro h
    have hw : periods.derivWeierstrassP (sections.ψ (slopeParam y)) ≠ 0 := by
      intro h'
      have := sections.ratio_ψ _ hu
      rw [ratio, h', div_zero] at this
      exact inv_ne_zero hne this.symm
    have h1 := (analyticAt_ratio (.inr hw)).differentiableAt.hasDerivAt.comp _
      hψ.differentiableAt.hasDerivAt
    rw [h, mul_zero] at h1
    have h2 := h1.unique ((hasDerivAt_inv hne).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hu) fun z hz => sections.ratio_ψ z hz))
    exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hne)) h2.symm
  -- the derivative in the rearranged coordinates
  let e := planes 1 2 0 3 (by decide)
  let e' := (planes 0 1 2 3 (by decide)).symm
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let S : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((8 * capRadius) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Q : ℂ →L[ℝ] ℝ × ℝ := ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod
    (EuclideanSpace.proj (𝕜 := ℝ) 1)).comp (toComplex.symm : ℂ →L[ℝ] Plane)
  let G : ℝ × ℝ → ℝ × ℝ := fun p => Q (sections.ψ (polar (-(2 * π)) (S p)))
  let G' : ℝ × ℝ →L[ℝ] ℝ × ℝ := Q.comp ((deriv sections.ψ (slopeParam y) •
    (1 : ℂ →L[ℝ] ℂ)).comp ((Manifold.polarFDeriv (-(2 * π)) (S (y 0, y 3))).comp S))
  have hG : HasFDerivAt G G' (y 0, y 3) :=
    Q.hasFDerivAt.comp _ ((hψ.differentiableAt.hasDerivAt.complexToReal_fderiv
      (x := slopeParam y)).comp (y 0, y 3)
        ((Manifold.hasFDerivAt_polar _ _).comp (y 0, y 3) S.hasFDerivAt))
  have heq : endLift = e' ∘ Prod.map L G ∘ e := by
    funext z
    refine (planes 0 1 2 3 (by decide)).injective ?_
    simp only [e', e, comp_apply, ContinuousLinearEquiv.apply_symm_apply, planes_apply]
    rfl
  have hL : HasFDerivAt (Prod.map L G) (L.prodMap G') (e y) :=
    L.hasFDerivAt.prodMap (e y) hG
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Filter.mem_of_superset (isOpen_param.mem_nhds hy) fun z hz => contDiffAt_endLift hz)
    (f' := (e' : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] _).comp ((L.prodMap G').comp
      (e : EuclideanSpace ℝ (Fin 4) →L[ℝ] _))) ?_ ?_
  · rw [heq]
    exact e'.hasFDerivAt.comp y (hL.comp y e.hasFDerivAt)
  · refine e'.bijective.comp (Bijective.comp (g := ⇑(L.prodMap G'))
      (show Bijective (Prod.map L G') from Bijective.prodMap ?_ ?_) e.bijective)
    · refine bijective_iff_has_inverse.2
        ⟨fun p => (p.1 - 2 * p.2, p.2), fun p => ?_, fun p => ?_⟩ <;> simp [L]
    · have hQ : Bijective Q := by
        have hproj : Bijective fun x : Plane => (x 0, x 1) := by
          refine ⟨fun a b h => PiLp.ext fun i => ?_, fun p => ⟨!₂[p.1, p.2], rfl⟩⟩
          simp only [Prod.mk.injEq] at h
          fin_cases i
          exacts [h.1, h.2]
        exact hproj.comp toComplex.symm.bijective
      have hmul : Bijective fun w : ℂ => deriv sections.ψ (slopeParam y) * w :=
        mulLeft_bijective₀ _ hd
      have hS : Bijective S := by
        have := capRadius_pos
        refine bijective_iff_has_inverse.2
          ⟨fun p => (p.1 / (8 * capRadius), p.2), fun p => ?_, fun p => ?_⟩ <;>
          ext <;> simp [S] <;> field_simp
      have hP : Bijective (Manifold.polarFDeriv (-(2 * π)) (S (y 0, y 3))) := by
        refine Manifold.bijective_polarFDeriv (neg_ne_zero.2 (mul_ne_zero two_ne_zero
          Real.pi_ne_zero)) ?_
        show 8 * capRadius * y 0 ≠ 0
        have := capRadius_pos
        have := hy.1
        positivity
      exact hQ.comp (hmul.comp (hP.comp hS))

theorem contDiff_capLift (j : ZMod 3) : ContDiff ℝ ∞ (capLift j) := by
  have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => polar (2 * π) (z 0, z 1) :=
    (Manifold.contDiff_polar _).comp (by fun_prop)
  have hre := reCLM.contDiff.comp h
  have him := imCLM.contDiff.comp h
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add hre
  · exact him
  · show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z 2
    fun_prop
  · show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z 3
    fun_prop

theorem isLocalDiffeomorphAt_capLift (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Param) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (capLift j) y := by
  let e := planes 0 1 2 3 (by decide)
  let G : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((j.val : ℝ) / 3, 0) + Complex.equivRealProdCLM (polar (2 * π) p)
  let G' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (Manifold.polarFDeriv (2 * π) (y 0, y 1))
  have hG : HasFDerivAt G G' (y 0, y 1) :=
    (Complex.equivRealProdCLM.hasFDerivAt.comp _ (Manifold.hasFDerivAt_polar _ _)).const_add _
  have heq : capLift j = e.symm ∘ Prod.map G id ∘ e := by
    funext z
    refine e.injective ?_
    simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [e, planes_apply, capLift, G]
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun z => (contDiff_capLift j).contDiffAt)
    (f' := (e.symm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] _).comp
      ((G'.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))).comp
        (e : EuclideanSpace ℝ (Fin 4) →L[ℝ] _))) ?_ ?_
  · rw [heq]
    exact e.symm.hasFDerivAt.comp y ((hG.prodMap (e y) (hasFDerivAt_id _)).comp y e.hasFDerivAt)
  · refine e.symm.bijective.comp (Bijective.comp
      (g := ⇑(G'.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) (Bijective.prodMap
      (Complex.equivRealProdCLM.bijective.comp
        (Manifold.bijective_polarFDeriv ?_ hy.1.ne')) bijective_id) e.bijective)
    positivity

/-- **The caps are local diffeomorphisms.** -/
theorem isLocalDiffeomorphAt_capPoint (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Param) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (capPoint j) y :=
  IsLocalDiffeomorphAt.comp (𝓡 4) (FlatTorus 4) (isLocalDiffeomorphAt_capLift j hy)
    (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)

theorem deck₄_deck₄ (g h : Deck) (q : FlatTorus 4) : deck₄ g (deck₄ h q) = deck₄ (g + h) q := by
  simp [deck₄, deck_deck, Prod.mk_add_mk]

theorem deck₄_zero (q : FlatTorus 4) : deck₄ 0 q = q := by
  simp [deck₄, Prod.mk_zero_zero, deck_zero]

theorem isLocalDiffeomorph_deck₄ (g : Deck) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (deck₄ g) :=
  ({ toFun := deck₄ g
     invFun := deck₄ (-g)
     left_inv := fun q => by rw [deck₄_deck₄, neg_add_cancel, deck₄_zero]
     right_inv := fun q => by rw [deck₄_deck₄, add_neg_cancel, deck₄_zero]
     contMDiff_toFun := contMDiff_deck₄ g
     contMDiff_invFun := contMDiff_deck₄ (-g) } :
    FlatTorus 4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ FlatTorus 4).isLocalDiffeomorph

/-- **The ends are local diffeomorphisms.** -/
theorem isLocalDiffeomorphAt_endPoint (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Param) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (endPoint j) y := by
  have hy' : y - shiftVector j ∈ Param := by simpa [Param, shiftVector] using hy
  have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (fun z => z - shiftVector j) y := by
    refine ((Manifold.FlatTorus.euclideanAddLeft
      (-shiftVector j)).isLocalDiffeomorph y).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => (neg_add_eq_sub _ _).symm
  exact IsLocalDiffeomorphAt.comp (𝓡 4) (FlatTorus 4) (IsLocalDiffeomorphAt.comp (𝓡 4)
    (FlatTorus 4) (IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4)) h1
      (isLocalDiffeomorphAt_endLift hy')) (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _))
    (isLocalDiffeomorph_deck₄ _ _)

end Knot.CassonGordon.Hex

end
