/-
The twist of a field along the core of a tube has degree one on a disc across the tube.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EulerStructure.DifferenceClass.NorthSpinor
import Canon.Lemmas.EulerStructure.DifferenceClass.TriangleTurns
import Canon.Lemmas.EulerStructure.Vect.FramedDisc.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The degree of a twist

Twisting the constant field `(-1, 0)` of `ℝ × ℂ` along the line through the origin gives the field
`(cos (π|w|), sin (π|w|) w / |w|)` over the unit disc.  The two agree on the unit circle, and the
difference of their cochains on a triangle round the disc is `1`.  The same holds in every
continuous positive frame of a space with coordinates over the plane.

## Main definitions and results

* `SpinorCocycle.twistSpinor`: the lift of the twisted field to spinors.
* `SpinorCocycle.cochain_twist_sub`: the twist of the constant field.
* `SpinorCocycle.cochain_sub_eq_one`: the twist in a frame.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex PoleDegree EulerVect
  FloerAnalysis.SpinClass
open scoped Real ComplexConjugate

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace SpinorCocycle

/-- A spinor of the vector `(cos (π|w|), sin (π|w|) w / |w|)`. -/
def twistSpinor (w : ℂ) : ℂ × ℂ :=
  ((Real.cos (π / 2 * ‖w‖) : ℂ), ((π / 2 * Real.sinc (π / 2 * ‖w‖) : ℝ) : ℂ) * w)

/-- The spinor depends continuously on the point. -/
theorem continuous_twistSpinor : Continuous twistSpinor :=
  (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (by fun_prop))).prodMk
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop)))).mul continuous_id)

/-- The length of the second coordinate. -/
theorem sinc_mul_norm (w : ℂ) :
    π / 2 * Real.sinc (π / 2 * ‖w‖) * ‖w‖ = Real.sin (π / 2 * ‖w‖) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hπ := Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero (by positivity)]
    field_simp

/-- The spinor is not zero. -/
theorem twistSpinor_ne_zero (w : ℂ) : twistSpinor w ≠ 0 := fun h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℂ × ℂ => ‖p.2‖) h
  simp only [twistSpinor, Prod.fst_zero, Complex.ofReal_eq_zero, norm_mul, Complex.norm_real,
    Prod.snd_zero, norm_zero, Real.norm_eq_abs] at h1 h2
  have h3 : Real.sin (π / 2 * ‖w‖) = 0 := by
    rw [← sinc_mul_norm, ← abs_eq_zero, abs_mul, abs_mul, abs_norm, h2]
  simpa [h1, h3] using Real.sin_sq_add_cos_sq (π / 2 * ‖w‖)

/-- The twisted vectors are the rotated poles of the spinors. -/
theorem spinorRotation_twistSpinor (w : ℂ) : spinorRotation (twistSpinor w) (1, 0) =
    (Real.cos (π * ‖w‖), ((Real.sin (π * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := by
  have h2 : π * ‖w‖ = 2 * (π / 2 * ‖w‖) := by ring
  rw [spinorRotation_apply]
  refine Prod.ext ?_ ?_
  · simp only [twistSpinor, mul_one, mul_zero, map_zero, Complex.zero_re, sub_zero,
      Complex.normSq_eq_norm_sq]
    rw [h2, Real.cos_two_mul', ← sinc_mul_norm]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [twistSpinor]
    · have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      have e : Real.sin (π * ‖w‖) / ‖w‖ =
          2 * (Real.cos (π / 2 * ‖w‖) * (π / 2 * Real.sinc (π / 2 * ‖w‖))) := by
        rw [h2, Real.sin_two_mul, ← sinc_mul_norm]
        field_simp
      rw [e]
      simp only [twistSpinor, Complex.conj_ofReal, map_zero, mul_zero, add_zero, sub_zero]
      push_cast
      ring

/-- On the unit circle the spinor is `(0, w)`. -/
theorem twistSpinor_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : twistSpinor w = (0, w) := by
  have h := sinc_mul_norm w
  simp only [hw, mul_one, Real.sin_pi_div_two] at h
  simp [twistSpinor, hw, h]

/-- On the unit circle the twisted vector is the negative pole. -/
theorem spinorRotation_twistSpinor_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    spinorRotation (twistSpinor w) (1, 0) = (-1, 0) := by
  rw [twistSpinor_of_norm_eq_one hw, spinorRotation_apply]
  simp [Complex.normSq_eq_norm_sq, hw]

/-- The turn along a segment which does not point at `0`. -/
theorem logTurn_segment {a b : ℂ} (h : (b / a).im ≠ 0) :
    logTurn (fun t : stdSimplex ℝ (Fin 2) => (t 0 : ℂ) * a + (t 1 : ℂ) * b)
      (stdSimplex.vertex 0) (stdSimplex.vertex 1) = Complex.arg (b / a) / (2 * π) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have ha : a ≠ 0 := fun h0 => h (by simp [h0])
  have hc : ∀ i : Fin 2, Continuous fun t : stdSimplex ℝ (Fin 2) => (t i : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hs : ∀ t : stdSimplex ℝ (Fin 2), (t 0 : ℂ) + (t 1 : ℂ) * (b / a) ∈ Complex.slitPlane := by
    intro t
    rcases (stdSimplex.zero_le t 1).eq_or_lt with h1 | h1
    · have h0 : t 0 = 1 := by linarith [stdSimplex.add_eq_one t]
      simp [← h1, h0]
    · refine Or.inr ?_
      simp [h1.ne', h]
  rw [logTurn_eq (l := fun t : stdSimplex ℝ (Fin 2) =>
    Complex.log a + Complex.log ((t 0 : ℂ) + (t 1 : ℂ) * (b / a)))
    (continuous_const.add (((hc 0).add ((hc 1).mul continuous_const)).clog hs)) fun t => ?_]
  · simp [stdSimplex.vertex, Complex.log_im]
  · rw [Complex.exp_add, Complex.exp_log ha, Complex.exp_log (Complex.slitPlane_ne_zero (hs t))]
    field_simp

/-- The corners of a triangle round the unit disc. -/
def wideCorner : Fin 3 → ℂ := ![4 * Complex.I, 4 * (-1 - Complex.I), 4]

/-- The sides of the triangle lie outside of the unit disc. -/
theorem one_le_norm_wideCorner {t : stdSimplex ℝ (Fin 3)} (h : ∃ i, t i = 0) :
    1 ≤ ‖affine wideCorner t‖ := by
  have h1 : t 0 + t 1 + t 2 = 1 := by
    rw [← Fin.sum_univ_three (f := fun l => t l)]; exact stdSimplex.sum_eq_one t
  have e : affine wideCorner t = ⟨4 * (t 2 - t 1), 4 * (t 0 - t 1)⟩ := by
    rw [affine_apply, Fin.sum_univ_three]
    apply Complex.ext <;> simp [wideCorner] <;> ring
  rw [← abs_norm, ← one_le_sq_iff_one_le_abs, e, Complex.sq_norm, Complex.normSq_mk]
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · have h2 : t 2 = 1 - t 1 := by linarith [show t 0 = 0 from hi]
    rw [h2, show t 0 = 0 from hi]
    nlinarith [sq_nonneg (5 * t 1 - 2)]
  · have h2 : t 2 = 1 - t 0 := by linarith [show t 1 = 0 from hi]
    rw [h2, show t 1 = 0 from hi]
    nlinarith [sq_nonneg (2 * t 0 - 1)]
  · have h2 : t 0 = 1 - t 1 := by linarith [show t 2 = 0 from hi]
    rw [h2, show t 2 = 0 from hi]
    nlinarith [sq_nonneg (5 * t 1 - 2)]

/-- The point of the unit disc nearest to a point, along its ray. -/
def truncate (w : ℂ) : ℂ := ((max 1 ‖w‖)⁻¹ : ℝ) • w

/-- The points of the disc stay. -/
theorem truncate_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 1) : truncate w = w := by
  simp [truncate, max_eq_left h]

/-- The other points go to the unit circle. -/
theorem norm_truncate {w : ℂ} (h : 1 ≤ ‖w‖) : ‖truncate w‖ = 1 := by
  rw [truncate, max_eq_right h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]

/-- The nearest point depends continuously on the point. -/
theorem continuous_truncate : Continuous truncate :=
  ((continuous_const.max continuous_norm).inv₀ fun _ => (lt_max_of_lt_left one_pos).ne').smul
    continuous_id

/-- **The twist turns once.** -/
theorem cochain_twist_sub {p q : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)}
    (hp : ∀ t, p t = spinorRotation (twistSpinor (truncate (affine wideCorner t))) (1, 0))
    (hq : ∀ t, q t = (-1, 0)) : cochain p idTriangle - cochain q idTriangle = 1 := by
  let y : stdSimplex ℝ (Fin 3) → ℂ := affine wideCorner
  have hy : Continuous y := (affine wideCorner).continuous
  have hm : ∀ t, (0 : ℝ) < max 1 ‖y t‖ := fun t => lt_max_of_lt_left one_pos
  let a : stdSimplex ℝ (Fin 3) → ℂ × ℂ := fun t =>
    (((max 1 ‖y t‖ : ℝ) : ℂ) * (twistSpinor (truncate (y t))).1,
      ((max 1 ‖y t‖ : ℝ) : ℂ) * (twistSpinor (truncate (y t))).2)
  have ha : IsLift p a univ := by
    refine ⟨?_, fun t _ => ?_⟩
    · have h1 := continuous_twistSpinor.comp (continuous_truncate.comp hy)
      have h2 : Continuous fun t => ((max 1 ‖y t‖ : ℝ) : ℂ) := by fun_prop
      exact ((h2.mul h1.fst).prodMk (h2.mul h1.snd)).continuousOn
    · have h0 := twistSpinor_ne_zero (truncate (y t))
      refine ⟨hp t ▸ spinorRotation_north_ne_zero h0, ?_, fun h => h0 ?_⟩
      · rw [hp]
        exact (isSpinor_spinorRotation_north _).mul _
      · have hc : ((max 1 ‖y t‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hm t).ne'
        exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hc)
          ((mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hc)
  have hb : IsLift q (fun _ => (0, 1)) univ := by
    refine ⟨continuousOn_const, fun t _ => ⟨by simp [hq], ?_, by simp⟩⟩
    have h := isSpinor_spinorRotation_north ((0 : ℂ), 1)
    have e : spinorRotation ((0 : ℂ), 1) (1, 0) = (-1, 0) := by simp [spinorRotation_apply]
    rwa [e, ← hq t] at h
  have hside : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → a t = (0, y t) := fun t ht => by
    have h1 : 1 ≤ ‖y t‖ := one_le_norm_wideCorner ht
    simp only [a]
    rw [twistSpinor_of_norm_eq_one (norm_truncate h1), truncate, max_eq_right h1, mul_zero,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
      Complex.ofReal_one, one_mul]
  have hpq : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → p t = q t := fun t ht => by
    rw [hp, hq, spinorRotation_twistSpinor_of_norm_eq_one
      (norm_truncate (one_le_norm_wideCorner ht))]
  have key := cast_cochain_sub ha hb hpq
  have hf : ∀ i : Fin 3, ((wideCorner (i.succAbove 1)) / (wideCorner (i.succAbove 0))).im ≠ 0 →
      logTurn (fun t => spinorFactor (0, 1) (a (stdFace i t))) (stdSimplex.vertex 0)
        (stdSimplex.vertex 1) =
          Complex.arg (wideCorner (i.succAbove 1) / wideCorner (i.succAbove 0)) / (2 * π) := by
    intro i hi
    rw [← logTurn_segment hi]
    congr 1
    funext t
    rw [hside _ ⟨i, stdFace_apply_self i t⟩]
    have h1 := spinorFactor_mul (s := ((0 : ℂ), (1 : ℂ))) (by simp) (y (stdFace i t))
    rw [mul_zero, mul_one] at h1
    rw [h1]
    refine (affine_map wideCorner i.succAbove t).trans ?_
    rw [affine_apply, Fin.sum_univ_two]
    simp
  have e0 : wideCorner ((0 : Fin 3).succAbove 1) / wideCorner ((0 : Fin 3).succAbove 0) =
      ((1 / 2 : ℝ) : ℂ) * (-1 + Complex.I) := by
    rw [show (0 : Fin 3).succAbove 1 = 2 by decide, show (0 : Fin 3).succAbove 0 = 1 by decide,
      div_eq_iff (by simp [wideCorner, Complex.ext_iff])]
    refine Complex.ext ?_ (by simp [wideCorner])
    simp [wideCorner]
    norm_num
  have e1 : wideCorner ((1 : Fin 3).succAbove 1) / wideCorner ((1 : Fin 3).succAbove 0) =
      -Complex.I := by
    rw [show (1 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
      div_eq_iff (by simp [wideCorner])]
    apply Complex.ext <;> simp [wideCorner]
  have e2 : wideCorner ((2 : Fin 3).succAbove 1) / wideCorner ((2 : Fin 3).succAbove 0) =
      -1 + Complex.I := by
    rw [show (2 : Fin 3).succAbove 1 = 1 by decide, show (2 : Fin 3).succAbove 0 = 0 by decide,
      div_eq_iff (by simp [wideCorner])]
    apply Complex.ext <;> simp [wideCorner]
  rw [Fin.sum_univ_three, hf 0 (by rw [e0]; simp), hf 1 (by rw [e1]; simp), hf 2 (by rw [e2]; simp),
    e0, e1, e2, Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I] at key
  have h1 : π / 2 < Complex.arg (-1 + Complex.I) := by
    rw [← not_le, Complex.arg_le_pi_div_two_iff]
    simp
  have h2 := Complex.arg_le_pi (-1 + Complex.I)
  have hπ := Real.pi_pos
  have hval : ((cochain p idTriangle - cochain q idTriangle : ℤ) : ℝ) =
      (2 * Complex.arg (-1 + Complex.I) + π / 2) / (2 * π) := by
    push_cast
    rw [key]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have hl : ((0 : ℤ) : ℝ) < (cochain p idTriangle - cochain q idTriangle : ℤ) := by
    rw [hval, Int.cast_zero]
    exact div_pos (by linarith) (by positivity)
  have hu : ((cochain p idTriangle - cochain q idTriangle : ℤ) : ℝ) < (2 : ℤ) := by
    rw [hval, div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  have := Int.cast_lt.1 hl
  have := Int.cast_lt.1 hu
  omega

/-- **The twist in a frame.**  Let `Φ` be a continuous family of injective linear maps over the
plane, positive at the origin.  If over the unit disc `h` is `Φ (-1, 0)` and `g` is the twisted
vector in `Φ`, and `g` and `h` agree outside, then their cochains differ by `1` on the triangle. -/
theorem cochain_sub_eq_one {g h : C(ℂ, ℝ × ℂ)} (h0 : ∀ y, h y ≠ 0)
    {Φ : ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hΦ : Continuous fun z : ℂ × (ℝ × ℂ) => Φ z.1 z.2)
    (hinj : ∀ y, Function.Injective (Φ y)) (hdet : 0 < LinearMap.det (Φ 0).toLinearMap)
    (hh : ∀ y, ‖y‖ ≤ 1 → h y = Φ y (-1, 0))
    (hg : ∀ y, ‖y‖ ≤ 1 → g y = Φ y (spinorRotation (twistSpinor y) (1, 0)))
    (hgh : ∀ y, 1 ≤ ‖y‖ → g y = h y) :
    cochain (g.comp (affine wideCorner)) idTriangle -
      cochain (h.comp (affine wideCorner)) idTriangle = 1 := by
  let y : C(stdSimplex ℝ (Fin 3), ℂ) := affine wideCorner
  let tw : ℂ → ℝ × ℂ := fun w => spinorRotation (twistSpinor w) (1, 0)
  have htw : Continuous tw := (continuousOn_univ.1
    (continuousOn_spinorRotation continuous_twistSpinor.continuousOn)).clm_apply continuous_const
  have htw0 : ∀ w, tw w ≠ 0 := fun w => spinorRotation_north_ne_zero (twistSpinor_ne_zero w)
  have htr : ∀ w, 1 ≤ ‖w‖ → tw (truncate w) = (-1, 0) := fun w hw =>
    spinorRotation_twistSpinor_of_norm_eq_one (norm_truncate hw)
  have hne : ∀ {A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ}, Function.Injective A → ∀ {x}, x ≠ 0 → A x ≠ 0 :=
    fun hA x hx e => hx (hA (e.trans (map_zero _).symm))
  have hs : Continuous fun z : stdSimplex ℝ (Fin 3) × unitInterval =>
      ((1 - (z.2 : ℝ) : ℝ) : ℂ) * y z.1 := by fun_prop
  have hle : ∀ (s : unitInterval) (w : ℂ), ‖w‖ ≤ 1 → ‖((1 - (s : ℝ) : ℝ) : ℂ) * w‖ ≤ 1 :=
    fun s w hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
      exact mul_le_one₀ (sub_le_self _ s.2.1) (norm_nonneg _) hw
  -- the field is contracted to its value at the centre
  let F' : C(stdSimplex ℝ (Fin 3) × unitInterval, ℝ × ℂ) :=
    ⟨fun z => h (((1 - (z.2 : ℝ) : ℝ) : ℂ) * y z.1), h.continuous.comp hs⟩
  let F : C(stdSimplex ℝ (Fin 3) × unitInterval, ℝ × ℂ) :=
    ⟨fun z => if ‖y z.1‖ ≤ 1 then Φ (((1 - (z.2 : ℝ) : ℝ) : ℂ) * y z.1) (tw (y z.1)) else F' z,
      Continuous.if_le (hΦ.comp (hs.prodMk (htw.comp (by fun_prop)))) F'.continuous (by fun_prop)
        continuous_const fun z hz => by
          rw [show tw (y z.1) = (-1, 0) from spinorRotation_twistSpinor_of_norm_eq_one hz]
          exact (hh _ (hle z.2 _ hz.le)).symm⟩
  have hF' : ∀ z, F' z ≠ 0 := fun z => h0 _
  have hF : ∀ z, F z ≠ 0 := fun z => by
    change (if _ then _ else _) ≠ _
    split_ifs
    · exact hne (hinj _) (htw0 _)
    · exact hF' z
  have hin : ∀ z, ‖y z.1‖ ≤ 1 → F z = Φ (((1 - (z.2 : ℝ) : ℝ) : ℂ) * y z.1) (tw (y z.1)) :=
    fun z hz => if_pos hz
  have hout : ∀ z, 1 ≤ ‖y z.1‖ → F z = F' z := fun z hz => by
    rcases hz.eq_or_lt with h1 | h1
    · rw [hin z h1.symm.le, show tw (y z.1) = (-1, 0) from
        spinorRotation_twistSpinor_of_norm_eq_one h1.symm]
      exact (hh _ (hle z.2 _ h1.symm.le)).symm
    · exact if_neg h1.not_ge
  let q : C(stdSimplex ℝ (Fin 3), ℝ × ℂ) :=
    ⟨fun t => Φ 0 (tw (truncate (y t))),
      (Φ 0).continuous.comp (htw.comp (continuous_truncate.comp y.continuous))⟩
  have e1 := cochain_sub_eq_of_homotopy hF hF'
    (fun t ht s => hout (t, s) (one_le_norm_wideCorner ht)) (p := g.comp y) (p' := h.comp y)
    (q := q) (q' := .const _ (Φ 0 (-1, 0)))
    (fun t => by
      rcases le_total ‖y t‖ 1 with h1 | h1
      · rw [hin (t, 0) h1, ContinuousMap.comp_apply, hg _ h1]
        simp [tw]
      · rw [hout (t, 0) h1, ContinuousMap.comp_apply, hgh _ h1]
        simp [F'])
    (fun t => by simp [F'])
    (fun t => by
      rcases le_total ‖y t‖ 1 with h1 | h1
      · rw [hin (t, 1) h1]
        simp [q, truncate_of_norm_le h1]
      · rw [hout (t, 1) h1]
        simp [q, F', htr _ h1, hh 0])
    (fun t => by simp [F', hh 0])
  -- the frame is joined to the standard one
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := exists_path_of_det_pos (Φ 0) hdet
  have hc : Continuous fun z : stdSimplex ℝ (Fin 3) × unitInterval => γ (1 - (z.2 : ℝ)) :=
    hγ.comp (by fun_prop)
  let r : C(stdSimplex ℝ (Fin 3), ℝ × ℂ) :=
    ⟨fun t => tw (truncate (y t)), htw.comp (continuous_truncate.comp y.continuous)⟩
  have e2 := cochain_sub_eq_of_homotopy
    (F := ⟨fun z => γ (1 - (z.2 : ℝ)) (r z.1), hc.clm_apply (r.continuous.comp continuous_fst)⟩)
    (F' := ⟨fun z => γ (1 - (z.2 : ℝ)) (-1, 0), hc.clm_apply continuous_const⟩)
    (fun z => hne (hγi _) (htw0 _)) (fun z => hne (hγi _) (by simp))
    (fun t ht s => congrArg (γ (1 - (s : ℝ))) (htr _ (one_le_norm_wideCorner ht)))
    (p := q) (p' := .const _ (Φ 0 (-1, 0))) (q := r) (q' := .const _ (-1, 0))
    (fun t => by simp [hγ1, q, r]) (fun t => by simp [hγ1]) (fun t => by simp [hγ0])
    (fun t => by simp [hγ0])
  exact e1.trans (e2.trans (cochain_twist_sub (fun t => rfl) fun t => rfl))

end SpinorCocycle
