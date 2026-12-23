/-
The path of arcs of a Whitney disk read in the coordinates of the strip.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.HeegaardFloer.WhitneyPath
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Subpath

/-!
# Arcs at the times of the strip

The square maps onto the disk so that its point `(σ(T), s)`, with `σ(T) = 1 / (1 + e^{-πT})`, goes
to the point `s + i T` of the strip.  A Whitney disk read on this square is a path of arcs, the
arc at `σ(T)` being the disk at the time `T`; it is homotopic to the path of the disk in the
parametrisation by chords, so it carries the class of the disk.
-/

open Set Topology Filter unitInterval HeegaardFloer Complex Metric
open scoped Real

namespace FloerAnalysis.CPT

/-- The parameter in `[0, 1]` of the time `T` of the strip. -/
noncomputable def timeParam (T : ℝ) : I := unitInterval.sigmoid (π * T)

/-- The value of the parameter. -/
theorem coe_timeParam (T : ℝ) : (timeParam T : ℝ) = (1 + Real.exp (-(π * T)))⁻¹ := rfl

/-- Every parameter strictly between `0` and `1` is that of a time. -/
theorem exists_timeParam_eq {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : ∃ T, timeParam T = t := by
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩
  rw [← Real.range_sigmoid] at ht
  obtain ⟨x, hx⟩ := ht
  refine ⟨x / π, Subtype.ext ?_⟩
  rw [← hx, timeParam, show π * (x / π) = x by field_simp]
  rfl

/-! ### The square over the disk -/

/-- The denominator of the map of the square onto the disk. -/
noncomputable def timeSquareDenom (p : I × I) : ℂ :=
  ((1 - (p.1 : ℝ) : ℝ) : ℂ) * cexp (((π * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I) +
    Complex.I * ((p.1 : ℝ) : ℂ)

/-- The numerator of the map of the square onto the disk. -/
noncomputable def timeSquareNum (p : I × I) : ℂ :=
  -Complex.I * (((1 - (p.1 : ℝ) : ℝ) : ℂ) * cexp (((π * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I) -
    Complex.I * ((p.1 : ℝ) : ℂ))

/-- The denominator does not vanish. -/
theorem timeSquareDenom_ne_zero (p : I × I) : timeSquareDenom p ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [timeSquareDenom, add_im, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im,
    zero_mul, add_zero, I_im, I_re, mul_zero, one_mul, zero_im] at him
  have hs : 0 ≤ Real.sin (π * (p.2 : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.2.2.1)
      (by nlinarith [Real.pi_pos, p.2.2.2])
  have h1 : 0 ≤ 1 - (p.1 : ℝ) := by linarith [p.1.2.2]
  have ht : (p.1 : ℝ) = 0 := by nlinarith [mul_nonneg h1 hs, p.1.2.1]
  simp [timeSquareDenom, ht] at h

/-- The numerator is not larger than the denominator. -/
theorem normSq_timeSquareNum_le (p : I × I) :
    normSq (timeSquareNum p) ≤ normSq (timeSquareDenom p) := by
  have hs : 0 ≤ Real.sin (π * (p.2 : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.2.2.1)
      (by nlinarith [Real.pi_pos, p.2.2.2])
  have h1 : 0 ≤ 1 - (p.1 : ℝ) := by linarith [p.1.2.2]
  rw [timeSquareNum, timeSquareDenom, map_mul, normSq_neg, normSq_I, one_mul]
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, I_re, I_im]
  nlinarith [mul_nonneg (mul_nonneg h1 hs) p.1.2.1]

/-- The map of the square onto the disk that carries `(σ(T), s)` to the point `s + i T` of the
strip. -/
noncomputable def timeSquare : C(I × I, closedBall (0 : ℂ) 1) where
  toFun p := ⟨timeSquareNum p / timeSquareDenom p, mem_closedBall_zero_iff.2 <| by
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    exact Real.sqrt_le_sqrt (normSq_timeSquareNum_le p)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div ?_ ?_ timeSquareDenom_ne_zero) _
    · unfold timeSquareNum
      fun_prop
    · unfold timeSquareDenom
      fun_prop

/-- The value of the map. -/
theorem coe_timeSquare (p : I × I) :
    (timeSquare p : ℂ) = timeSquareNum p / timeSquareDenom p := rfl

/-- The bottom edge goes to `-i`. -/
theorem timeSquare_zero (s : I) : (timeSquare (0, s) : ℂ) = -Complex.I := by
  rw [coe_timeSquare, div_eq_iff (timeSquareDenom_ne_zero _)]
  simp [timeSquareNum, timeSquareDenom]

/-- The top edge goes to `i`. -/
theorem timeSquare_one (s : I) : (timeSquare (1, s) : ℂ) = Complex.I := by
  simp [coe_timeSquare, timeSquareNum, timeSquareDenom]

/-- The two side edges go to the two half circles. -/
theorem timeSquare_side (t : I) :
    (‖(timeSquare (t, 0) : ℂ)‖ = 1 ∧ (timeSquare (t, 0) : ℂ).re ≤ 0) ∧
      ‖(timeSquare (t, 1) : ℂ)‖ = 1 ∧ 0 ≤ (timeSquare (t, 1) : ℂ).re := by
  have h1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have hn : ∀ s : I, (s = 0 ∨ s = 1) → ‖(timeSquare (t, s) : ℂ)‖ = 1 := by
    intro s hs
    rw [coe_timeSquare, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (timeSquareDenom_ne_zero _))]
    rcases hs with rfl | rfl <;>
    · rw [Complex.norm_def, Complex.norm_def]
      congr 1
      simp [timeSquareNum, timeSquareDenom, normSq_apply]
      ring
  refine ⟨⟨hn 0 (Or.inl rfl), ?_⟩, hn 1 (Or.inr rfl), ?_⟩
  · rw [coe_timeSquare, div_re, ← add_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
    simp [timeSquareNum, timeSquareDenom]
    nlinarith [mul_nonneg h1 t.2.1]
  · rw [coe_timeSquare, div_re, ← add_div]
    refine div_nonneg ?_ (normSq_nonneg _)
    simp [timeSquareNum, timeSquareDenom]
    nlinarith [mul_nonneg h1 t.2.1]

/-- **The square is the strip**: `(σ(T), s)` goes to the point `s + i T` of the strip. -/
theorem coe_timeSquare_timeParam (T : ℝ) (s : I) :
    (timeSquare (timeParam T, s) : ℂ) = stripMap ((s : ℝ) + T * Complex.I) := by
  have hE : cexp (π * Complex.I * ((s : ℝ) + T * Complex.I)) =
      ((Real.exp (-(π * T)) : ℝ) : ℂ) * cexp (((π * (s : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (↑π * ↑T : ℂ) * Complex.I_sq
  set x : ℝ := Real.exp (-(π * T)) with hx
  have hx1 : 0 < 1 + x := by positivity
  have hA : (((1 - (timeParam T : ℝ)) : ℝ) : ℂ) = ((x : ℝ) : ℂ) / ((1 + x : ℝ) : ℂ) := by
    rw [coe_timeParam, ← hx, ← Complex.ofReal_div]
    congr 1
    field_simp
    ring
  have hB : ((timeParam T : ℝ) : ℂ) = 1 / ((1 + x : ℝ) : ℂ) := by
    rw [coe_timeParam, ← hx, Complex.ofReal_inv, one_div]
  have hne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx1.ne'
  rw [coe_timeSquare, stripMap, hE, timeSquareNum, timeSquareDenom, hA, hB]
  field_simp

/-! ### Paths of arcs from maps of the square onto the disk -/

/-- A map of the square into the disk that collapses the bottom and top edges to `-i` and `i` and
sends the side edges into the two half circles. -/
structure IsSquareMap (F : C(I × I, closedBall (0 : ℂ) 1)) : Prop where
  zero : ∀ s, (F (0, s) : ℂ) = -Complex.I
  one : ∀ s, (F (1, s) : ℂ) = Complex.I
  left : ∀ t, ‖(F (t, 0) : ℂ)‖ = 1 ∧ (F (t, 0) : ℂ).re ≤ 0
  right : ∀ t, ‖(F (t, 1) : ℂ)‖ = 1 ∧ 0 ≤ (F (t, 1) : ℂ).re

/-- The square of the chords is such a map. -/
theorem isSquareMap_strip : IsSquareMap WhitneyPath.strip :=
  ⟨WhitneyPath.coe_strip_zero, WhitneyPath.coe_strip_one,
    fun t => ⟨WhitneyPath.norm_strip_left t, WhitneyPath.re_strip_left t⟩,
    fun t => ⟨WhitneyPath.norm_strip_right t, WhitneyPath.re_strip_right t⟩⟩

/-- The square of the times is such a map. -/
theorem isSquareMap_timeSquare : IsSquareMap timeSquare :=
  ⟨timeSquare_zero, timeSquare_one, fun t => (timeSquare_side t).1, fun t => (timeSquare_side t).2⟩

variable {X : Type*} [TopologicalSpace X] {Ta Tb : Set X} {x y : X}
  {hx : x ∈ Ta ∩ Tb} {hy : y ∈ Ta ∩ Tb}

/-- A Whitney disk composed with a map of the square, as a path of arcs. -/
noncomputable def squarePath {F : C(I × I, closedBall (0 : ℂ) 1)} (hF : IsSquareMap F)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Ta Tb x y u}) :
    Path (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy) where
  toFun t := ⟨(u.1.comp F).curry t, u.2.2.2.2 _ (hF.left t).1 (hF.left t).2,
    u.2.2.2.1 _ (hF.right t).1 (hF.right t).2⟩
  continuous_toFun := Continuous.subtype_mk (u.1.comp F).curry.continuous _
  source' := Subtype.ext (ContinuousMap.ext fun s => u.2.1 _ (hF.zero s))
  target' := Subtype.ext (ContinuousMap.ext fun s => u.2.2.1 _ (hF.one s))

/-- A point of the unit circle is recovered from its height and the sign of its real part. -/
theorem re_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (z.re ≤ 0 → z.re = -Real.sqrt (1 - z.im ^ 2)) ∧ (0 ≤ z.re → z.re = Real.sqrt (1 - z.im ^ 2)) := by
  have h : 1 - z.im ^ 2 = z.re ^ 2 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at hz
    linarith
  rw [h, Real.sqrt_sq_eq_abs]
  exact ⟨fun h0 => by rw [abs_of_nonpos h0, neg_neg], fun h0 => (abs_of_nonneg h0).symm⟩

/-- **Any two such maps of the square give homotopic paths of arcs.** -/
theorem homotopic_squarePath {F G : C(I × I, closedBall (0 : ℂ) 1)} (hF : IsSquareMap F)
    (hG : IsSquareMap G) (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Ta Tb x y u}) :
    (squarePath (hx := hx) (hy := hy) hF u).Homotopic (squarePath hG u) := by
  set L : I × I × I → ℂ := fun p =>
    ((1 - (p.1 : ℝ) : ℝ) : ℂ) * F p.2 + ((p.1 : ℝ) : ℂ) * G p.2 with hL
  set r : ℝ → ℝ := fun h => Real.sqrt (1 - h ^ 2) with hr
  set K : I × I × I → ℂ := fun p => L p +
    (((1 - (p.2.2 : ℝ)) * (-r (L (p.1, p.2.1, 0)).im - (L (p.1, p.2.1, 0)).re) +
      (p.2.2 : ℝ) * (r (L (p.1, p.2.1, 1)).im - (L (p.1, p.2.1, 1)).re) : ℝ) : ℂ) with hK
  set H : I × I × I → ℂ := fun p => K p / ((max 1 ‖K p‖ : ℝ) : ℂ) with hH
  have hLc : Continuous L := by fun_prop
  have hrc : Continuous r := by fun_prop
  have hKc : Continuous K := by
    simp only [hK]
    fun_prop
  have hHc : Continuous H := hKc.div (by fun_prop) fun p =>
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hH1 : ∀ p, H p ∈ closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, hH, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact div_le_one_of_le₀ (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
  have hfix : ∀ p, ‖K p‖ ≤ 1 → H p = K p := fun p hp => by simp [hH, max_eq_left hp]
  -- on the side edges the maps follow the half circles
  have hside : ∀ τ t : I, (‖H (τ, t, 0)‖ = 1 ∧ (H (τ, t, 0)).re ≤ 0) ∧
      ‖H (τ, t, 1)‖ = 1 ∧ 0 ≤ (H (τ, t, 1)).re := by
    intro τ t
    have hh : ∀ s : I, (L (τ, t, s)).im ^ 2 ≤ 1 := fun s => by
      have h1 : 0 ≤ 1 - (τ : ℝ) := by linarith [τ.2.2]
      have hle : ‖L (τ, t, s)‖ ≤ 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg τ.2.1]
        nlinarith [mem_closedBall_zero_iff.1 (F (t, s)).2, mem_closedBall_zero_iff.1 (G (t, s)).2,
          norm_nonneg ((F (t, s) : ℂ)), norm_nonneg ((G (t, s) : ℂ)), τ.2.1, τ.2.2]
      have := (Complex.abs_im_le_norm (L (τ, t, s))).trans hle
      nlinarith [abs_nonneg (L (τ, t, s)).im, sq_abs (L (τ, t, s)).im]
    have e0 : K (τ, t, 0) = ⟨-r (L (τ, t, 0)).im, (L (τ, t, 0)).im⟩ := by
      apply Complex.ext <;> simp [hK]
    have e1 : K (τ, t, 1) = ⟨r (L (τ, t, 1)).im, (L (τ, t, 1)).im⟩ := by
      apply Complex.ext <;> simp [hK]
    have n0 : ‖K (τ, t, 0)‖ = 1 := by
      rw [e0, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simp only [hr, neg_mul_neg, Real.mul_self_sqrt (sub_nonneg.2 (hh 0))]
      ring
    have n1 : ‖K (τ, t, 1)‖ = 1 := by
      rw [e1, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simp only [hr, Real.mul_self_sqrt (sub_nonneg.2 (hh 1))]
      ring
    rw [hfix _ n0.le, hfix _ n1.le]
    refine ⟨⟨n0, ?_⟩, n1, ?_⟩
    · rw [e0]
      exact neg_nonpos.2 (Real.sqrt_nonneg _)
    · rw [e1]
      exact Real.sqrt_nonneg _
  -- at the ends of the homotopy it is the two given maps
  have hend : ∀ (τ t s : I) (F' : C(I × I, closedBall (0 : ℂ) 1)), IsSquareMap F' →
      (∀ s', L (τ, t, s') = F' (t, s')) → H (τ, t, s) = F' (t, s) := by
    intro τ t s F' hF' hL'
    have e : K (τ, t, s) = F' (t, s) := by
      simp only [hK, hr, hL']
      rw [← (re_eq_of_norm_eq_one (hF'.left t).1).1 (hF'.left t).2,
        ← (re_eq_of_norm_eq_one (hF'.right t).1).2 (hF'.right t).2]
      simp
    rw [hfix _ (e ▸ mem_closedBall_zero_iff.1 (F' (t, s)).2), e]
  have hedge : ∀ (τ t : I) (c : ℂ), c.re = 0 → ‖c‖ = 1 → (∀ s, (F (t, s) : ℂ) = c) →
      (∀ s, (G (t, s) : ℂ) = c) → ∀ s, H (τ, t, s) = c := by
    intro τ t c hc hn hFc hGc s
    have hL' : ∀ s', L (τ, t, s') = c := fun s' => by
      simp only [hL, hFc, hGc]
      push_cast
      ring
    have e : K (τ, t, s) = c := by
      simp only [hK, hr, hL']
      rw [← (re_eq_of_norm_eq_one hn).2 hc.ge, hc]
      simp
    rw [hfix _ (by rw [e, hn]), e]
  let D : C((I × I) × I, X) := ⟨fun p => u.1 ⟨H (p.1.1, p.1.2, p.2), hH1 _⟩,
    u.1.continuous.comp (Continuous.subtype_mk (hHc.comp (by fun_prop)) _)⟩
  refine ⟨{ toFun := fun p => ⟨D.curry p, u.2.2.2.2 _ (hside p.1 p.2).1.1 (hside p.1 p.2).1.2,
              u.2.2.2.1 _ (hside p.1 p.2).2.1 (hside p.1 p.2).2.2⟩
            continuous_toFun := Continuous.subtype_mk D.curry.continuous _
            map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun s => congrArg u.1
              (Subtype.ext (hend 0 t s F hF fun s' => by simp [hL])))
            map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun s => congrArg u.1
              (Subtype.ext (hend 1 t s G hG fun s' => by simp [hL])))
            prop' := ?_ }⟩
  rintro τ t (rfl | rfl)
  · exact Subtype.ext (ContinuousMap.ext fun s => congrArg u.1 (Subtype.ext
      ((hedge τ 0 (-Complex.I) (by simp) (by simp) hF.zero hG.zero s).trans (hF.zero s).symm)))
  · exact Subtype.ext (ContinuousMap.ext fun s => congrArg u.1 (Subtype.ext
      ((hedge τ 1 Complex.I (by simp) (by simp) hF.one hG.one s).trans (hF.one s).symm)))

/-- A Whitney disk read at the times of the strip, as a path of arcs. -/
noncomputable def timePath
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Ta Tb x y u}) :
    Path (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy) :=
  squarePath isSquareMap_timeSquare u

/-- The arc at the parameter of the time `T` is the disk at this time. -/
theorem timePath_timeParam (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Ta Tb x y u})
    (T : ℝ) (s : I) :
    (timePath (hx := hx) (hy := hy) u (timeParam T)).1 s = stripForm u.1 ((s : ℝ), T) := by
  have h : stripMap ((s : ℝ) + T * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    coe_timeSquare_timeParam T s ▸ (timeSquare (timeParam T, s)).2
  rw [stripForm, diskExtension, dif_pos h]
  exact congrArg u.1 (Subtype.ext (coe_timeSquare_timeParam T s))

/-- The class of a disk is that of its path of arcs at the times of the strip. -/
theorem classEquiv_mk (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Ta Tb x y u}) :
    WhitneyPath.classEquiv hx hy (Quot.mk _ u) = Path.Homotopic.Quotient.mk (timePath u) :=
  Path.Homotopic.Quotient.eq.2 (homotopic_squarePath isSquareMap_strip isSquareMap_timeSquare u)

end FloerAnalysis.CPT
