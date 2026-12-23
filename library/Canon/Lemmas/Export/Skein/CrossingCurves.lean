import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Curves that cross, touch, or stop

Examples of systems of curves under tangles: unit circles in the plane, stacked by height, which
cross transversely, touch, or pass three through one point; the circle run with a stop; the
velocities at the double point of the figure eight and at that of the teardrop on the boundary of
the half-plane.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Export.CrossingCurves

/-- Closed vertical bands of one width, as a union of images of strips. -/
theorem bandSet_verticalBand_eq_iUnion {S : Type*} {n : ℕ} (γ : Fin n → ℝ → S)
    (η : Fin n → ℝ → ℝ) (r : ℝ) :
    bandSet (fun i => verticalBand (γ i) (η i) r) =
      ⋃ i, verticalBand (γ i) (η i) r '' (univ ×ˢ Icc (-1) 1) := by
  ext p
  simp only [bandSet, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨i, t, s, hs, rfl⟩
    exact ⟨i, (t, s), ⟨mem_univ _, abs_le.1 hs⟩, rfl⟩
  · rintro ⟨i, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨i, t, s, abs_le.2 hs, rfl⟩

/-- The unit circle with centre `a`. -/
def circle (a : ℂ) (t : ℝ) : ℂ :=
  a + CircleBand.curve t

/-- It is smooth. -/
theorem contMDiff_circle (a : ℂ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (circle a) :=
  contMDiff_iff_contDiff.2 (contDiff_const.add CircleBand.contDiff_curve)

/-- It has period one. -/
theorem periodic_circle (a : ℂ) : Function.Periodic (circle a) 1 := fun t => by
  simp only [circle, CircleBand.periodic_curve t]

/-- Its velocity. -/
theorem mfderiv_circle (a : ℂ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle a) t (1 : ℝ) =
      (CircleBand.curve t * (2 * (Real.pi : ℂ) * Complex.I) : ℂ) := by
  have h : fderiv ℝ (circle a) t 1 = CircleBand.curve t * (2 * (Real.pi : ℂ) * Complex.I) :=
    fderiv_apply_one_eq_deriv.trans ((CircleBand.hasDerivAt_curve t).const_add a).deriv
  rw [mfderiv_eq_fderiv]
  exact h

/-- It is immersed. -/
theorem mfderiv_circle_ne_zero (a : ℂ) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle a) t ≠ 0 := by
  intro h0
  have h := mfderiv_circle a t
  rw [h0] at h
  have h2 : CircleBand.curve t ≠ 0 := fun h => by simpa [h] using CircleBand.norm_curve t
  exact mul_ne_zero (M₀ := ℂ) h2 (by simp [Real.pi_ne_zero]) h.symm

/-- It is run through once. -/
theorem circle_eq_imp {a : ℂ} {t t' : ℝ} (h : circle a t = circle a t') : ∃ k : ℤ, t' = t + k :=
  CircleBand.curve_eq_imp (add_left_cancel h)

/-- It passes through every point at distance one from its centre. -/
theorem exists_circle_eq {a z : ℂ} (h : ‖z - a‖ = 1) : ∃ t, circle a t = z := by
  obtain ⟨t, ht⟩ : z - a ∈ range CircleBand.curve := by rwa [CircleBand.range_curve]
  exact ⟨t, by rw [circle, ht, add_sub_cancel]⟩

/-- Two different circles whose centres are not two apart cross transversely. -/
theorem linearIndependent_circle {a b : ℂ} {s t : ℝ} (e : circle a s = circle b t) (hne : a ≠ b)
    (h2 : ‖a - b‖ ≠ 2) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle a) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle b) t (1 : ℝ)] : Fin 2 → ℂ) := by
  suffices h : LinearIndependent ℝ
      (![CircleBand.curve s * (2 * (Real.pi : ℂ) * Complex.I),
        CircleBand.curve t * (2 * (Real.pi : ℂ) * Complex.I)] : Fin 2 → ℂ) by
    have e1 := mfderiv_circle a s
    have e2 := mfderiv_circle b t
    rw [show (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle a) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle b) t (1 : ℝ)] : Fin 2 → ℂ) = _ from
      congrArg₂ (fun u v : ℂ => (![u, v] : Fin 2 → ℂ)) e1 e2]
    exact h
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  simp only [Complex.real_smul] at hxy
  have h0 : ((x : ℂ) * CircleBand.curve s + y * CircleBand.curve t) *
      (2 * (Real.pi : ℂ) * Complex.I) = 0 := by linear_combination hxy
  have h1 := (mul_eq_zero.1 h0).resolve_right (by simp [Real.pi_ne_zero])
  have hn : |x| = |y| := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h1)
    simpa [CircleBand.norm_curve] using this
  by_cases hx : x = 0
  · exact ⟨hx, abs_eq_zero.1 (by rw [← hn, hx, abs_zero])⟩
  exfalso
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rcases abs_eq_abs.1 hn with rfl | rfl
  · have hq : CircleBand.curve s = -CircleBand.curve t := by
      refine eq_neg_of_add_eq_zero_left (mul_left_cancel₀ hx' ?_)
      linear_combination h1
    apply h2
    have : a - b = 2 * CircleBand.curve t := by
      simp only [circle, hq] at e
      linear_combination e
    rw [this]
    simp [CircleBand.norm_curve]
  · have hy : (y : ℂ) ≠ 0 := fun h => hx' (by push_cast; rw [h, neg_zero])
    have hq : CircleBand.curve s = CircleBand.curve t := by
      refine mul_left_cancel₀ hy ?_
      push_cast at h1
      linear_combination -h1
    exact hne (by simp only [circle, hq, add_left_inj] at e; exact e)

/-- The circles with centres `1` and `-1` have opposite velocities where they touch. -/
theorem not_linearIndependent_touch :
    ∃ s t, circle 1 s = circle (-1) t ∧ ¬ LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle 1) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle (-1)) t (1 : ℝ)] : Fin 2 → ℂ) := by
  obtain ⟨s, hs⟩ := exists_circle_eq (a := 1) (z := 0) (by simp)
  obtain ⟨t, ht⟩ := exists_circle_eq (a := -1) (z := 0) (by simp)
  refine ⟨s, t, hs.trans ht.symm, fun h => ?_⟩
  rw [show (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle 1) s (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circle (-1)) t (1 : ℝ)] : Fin 2 → ℂ) = _ from
    congrArg₂ (fun u v : ℂ => (![u, v] : Fin 2 → ℂ)) (mfderiv_circle 1 s) (mfderiv_circle (-1) t),
    show CircleBand.curve s = -1 by simp only [circle] at hs; linear_combination hs,
    show CircleBand.curve t = 1 by simp only [circle] at ht; linear_combination ht] at h
  exact one_ne_zero (LinearIndependent.pair_iff.1 h 1 1 (by simp)).1

/-- Unit circles with distinct centres, the `i`th at height `3 i`, make a band family. -/
theorem isBandFamily_circles {n : ℕ} (a : Fin n → ℂ) :
    IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      fun i => verticalBand (circle (a i)) (fun _ => 3 * (i : ℝ)) 1 :=
  isBandFamily_verticalBand_const (γ := fun i => circle (a i)) (m := fun i => 3 * (i : ℝ))
    (r := fun _ => 1) (fun _ => one_pos) (fun i => contMDiff_circle _)
    (fun i => periodic_circle _) (fun i t => mfderiv_circle_ne_zero _ t)
    (fun i _ _ h => circle_eq_imp h)
    (fun i j hij _ => by
      rcases lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- The framed link over the circles, as a stated tangle of the thickened plane. -/
def circlesTangle {n : ℕ} (a : Fin n → ℂ) : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ :=
  linkTangle (𝓘(ℝ, ℂ).boundary ℂ) ℤˣ (isBandFamily_circles a)

/-- The circle run with a stop at the parameter one half. -/
def slowed (t : ℝ) : ℝ :=
  t + Real.sin (2 * Real.pi * t) / (2 * Real.pi)

/-- The velocity of the change of parameter. -/
theorem hasDerivAt_slowed (t : ℝ) : HasDerivAt slowed (1 + Real.cos (2 * Real.pi * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
    have := (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [mul_one] at this
    exact (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t this
  have h2 := (hasDerivAt_id t).add (h1.div_const (2 * Real.pi))
  rwa [mul_div_assoc, div_self (by positivity), mul_one] at h2

/-- The change of parameter is increasing. -/
theorem strictMono_slowed : StrictMono slowed := by
  intro a b hab
  have hpi := Real.pi_pos
  have h : |Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)| < 2 * Real.pi * (b - a) := by
    rw [Real.sin_sub_sin]
    have hu : 0 < (2 * Real.pi * b - 2 * Real.pi * a) / 2 := by nlinarith
    calc |2 * Real.sin ((2 * Real.pi * b - 2 * Real.pi * a) / 2) *
          Real.cos ((2 * Real.pi * b + 2 * Real.pi * a) / 2)|
        ≤ 2 * |Real.sin ((2 * Real.pi * b - 2 * Real.pi * a) / 2)| := by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ < 2 * |(2 * Real.pi * b - 2 * Real.pi * a) / 2| :=
          mul_lt_mul_of_pos_left (Real.abs_sin_lt_abs hu.ne') two_pos
      _ = 2 * Real.pi * (b - a) := by rw [abs_of_pos hu]; ring
  have h' := (abs_lt.1 h).1
  have e : slowed b - slowed a =
      (2 * Real.pi * (b - a) + (Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a))) /
        (2 * Real.pi) := by
    unfold slowed
    field_simp
    ring
  have : 0 < slowed b - slowed a := e ▸ div_pos (by linarith) (by positivity)
  linarith

/-- A period of the parameter is a period of its change. -/
theorem slowed_add_int (t : ℝ) (k : ℤ) : slowed (t + k) = slowed t + k := by
  unfold slowed
  rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Real.sin_add_int_mul_two_pi]
  ring

/-- The stopped circle. -/
def stopped (t : ℝ) : ℂ :=
  CircleBand.curve (slowed t)

/-- It is smooth. -/
theorem contDiff_stopped : ContDiff ℝ ∞ stopped :=
  CircleBand.contDiff_curve.comp (by unfold slowed; fun_prop)

/-- It has period one. -/
theorem periodic_stopped : Function.Periodic stopped 1 := fun t => by
  have h := slowed_add_int t 1
  push_cast at h
  simp only [stopped, h, CircleBand.periodic_curve _]

/-- It runs once round the circle. -/
theorem stopped_eq_imp {t t' : ℝ} (h : stopped t = stopped t') : ∃ k : ℤ, t' = t + k := by
  obtain ⟨k, hk⟩ := CircleBand.curve_eq_imp h
  exact ⟨k, strictMono_slowed.injective (by rw [slowed_add_int]; exact hk)⟩

/-- It runs over the whole circle. -/
theorem range_stopped : range stopped = range CircleBand.curve := by
  refine (range_comp_subset_range _ _).antisymm ?_
  rintro _ ⟨u, rfl⟩
  have hc : Continuous slowed := by unfold slowed; fun_prop
  have hb : ∀ t, |slowed t - t| ≤ 1 := fun t => by
    rw [slowed, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      div_le_one (by positivity)]
    linarith [Real.abs_sin_le_one (2 * Real.pi * t), Real.two_le_pi]
  have hu : u ∈ Icc (slowed (u - 1)) (slowed (u + 1)) :=
    ⟨by linarith [(abs_le.1 (hb (u - 1))).2], by linarith [(abs_le.1 (hb (u + 1))).1]⟩
  obtain ⟨t, -, ht⟩ :=
    intermediate_value_Icc (show u - 1 ≤ u + 1 by linarith) hc.continuousOn hu
  exact ⟨t, congrArg CircleBand.curve ht⟩

/-- At one half it stands still. -/
theorem mfderiv_stopped_half : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) stopped (1 / 2) = 0 := by
  have h := (hasDerivAt_slowed (1 / 2))
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h
  have h' := (CircleBand.hasDerivAt_curve (slowed (1 / 2))).scomp (1 / 2 : ℝ) h
  simp only [add_neg_cancel, zero_smul] at h'
  rw [mfderiv_eq_fderiv]
  refine h'.hasFDerivAt.fderiv.trans ?_
  ext
  simp
  rfl

/-- Two parameters of the figure eight over one point are one, or are the two of the origin. -/
theorem figureEight_double {t t' : ℝ} (e : FigureEight.curve t = FigureEight.curve t')
    (hne : ¬ ∃ k : ℤ, t' = t + k) :
    Real.sin (2 * Real.pi * t) = 0 ∧ Real.cos (2 * Real.pi * t) ≠ 0 ∧
      Real.cos (2 * Real.pi * t') = -Real.cos (2 * Real.pi * t) := by
  have e1 : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := congrArg Prod.fst e
  have e2 : Real.sin (4 * Real.pi * t) = Real.sin (4 * Real.pi * t') := congrArg Prod.snd e
  rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring,
    show 4 * Real.pi * t' = 2 * (2 * Real.pi * t') by ring, Real.sin_two_mul, Real.sin_two_mul,
    ← e1] at e2
  have hc : Real.cos (2 * Real.pi * t) ≠ Real.cos (2 * Real.pi * t') := fun hc => hne (by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc e1)
    refine ⟨-k, ?_⟩
    have h1 : t - t' - k = 0 :=
      (mul_eq_zero.1 (show 2 * Real.pi * (t - t' - k) = 0 by linarith)).resolve_left
        (by positivity)
    push_cast
    linarith)
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    by_contra hs
    exact hc (mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) e2)
  have c1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have c2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t')
  rw [← e1, hs] at c2
  rw [hs] at c1
  refine ⟨hs, fun h0 => by rw [h0] at c1; norm_num at c1, ?_⟩
  have h0 : (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * t')) *
      (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * t')) = 0 := by
    linear_combination c1 - c2
  linarith [(mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc)]

/-- The figure eight crosses itself transversely. -/
theorem linearIndependent_figureEight {t t' : ℝ} (e : FigureEight.curve t = FigureEight.curve t')
    (hne : ¬ ∃ k : ℤ, t' = t + k) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) FigureEight.curve t (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) FigureEight.curve t' (1 : ℝ)] : Fin 2 → ℝ × ℝ) := by
  obtain ⟨hs, hc, hc'⟩ := figureEight_double e hne
  have hv : ∀ u, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) FigureEight.curve u (1 : ℝ) =
      ((Real.cos (2 * Real.pi * u) * (2 * Real.pi),
        Real.cos (4 * Real.pi * u) * (4 * Real.pi)) : ℝ × ℝ) := fun u => by
    have h : fderiv ℝ FigureEight.curve u 1 = (Real.cos (2 * Real.pi * u) * (2 * Real.pi),
        Real.cos (4 * Real.pi * u) * (4 * Real.pi)) :=
      fderiv_apply_one_eq_deriv.trans (FigureEight.hasDerivAt_curve u).deriv
    rw [mfderiv_eq_fderiv]
    exact h
  rw [show (![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) FigureEight.curve t (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) FigureEight.curve t' (1 : ℝ)] : Fin 2 → ℝ × ℝ) = _ from
    congrArg₂ (fun u v : ℝ × ℝ => (![u, v] : Fin 2 → ℝ × ℝ)) (hv t) (hv t'),
    LinearIndependent.pair_iff]
  intro x y h
  have h4 : ∀ u, Real.cos (4 * Real.pi * u) = 2 * Real.cos (2 * Real.pi * u) ^ 2 - 1 := fun u => by
    rw [show 4 * Real.pi * u = 2 * (2 * Real.pi * u) by ring, Real.cos_two_mul]
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs] at hsq
  have ha : (x - y) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) = 0 := by
    have := congrArg Prod.fst h
    simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_zero, smul_eq_mul, hc'] at this
    linear_combination this
  have hb : (x + y) * (4 * Real.pi) = 0 := by
    have := congrArg Prod.snd h
    simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul, h4, hc'] at this
    linear_combination this - 2 * 4 * Real.pi * (x + y) * hsq
  have hp := Real.pi_pos
  have := (mul_eq_zero.1 ha).resolve_right (mul_ne_zero hc (by positivity))
  have := (mul_eq_zero.1 hb).resolve_right (by positivity)
  constructor <;> linarith

/-- A coordinate of the velocity of an arch. -/
theorem coord_mfderivWithin_arch {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {t c : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin 2)
    (h : HasDerivWithinAt (fun s => (arch g s).val k) c (Icc 0 1) t) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun p : EuclideanHalfSpace 2 => p.val k) (arch g t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch g) (Icc 0 1) t (1 : ℝ)) = c := by
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have h1 := mfderiv_comp_mfderivWithin (x := t) (Manifold.mdifferentiableAt_halfSpace_coord k _)
    ((contMDiffOn_arch hg).mdifferentiableOn (by simp) t ht) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 := congrArg (fun L => L (1 : ℝ)) h1
  refine h2.symm.trans ?_
  show fderivWithin ℝ (fun s => (arch g s).val k) (Icc 0 1) t 1 = c
  rw [h.hasFDerivWithinAt.fderivWithin hu]
  simp

/-- The two ends of the teardrop leave its double point in independent directions. -/
theorem linearIndependent_teardrop :
    LinearIndependent ℝ
      (![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch teardropCoord) (Icc 0 1) 0 (1 : ℝ),
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch teardropCoord) (Icc 0 1) 1 (1 : ℝ)] :
          Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (arch teardropCoord s).val 0) (1 - 2 * t) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => (arch teardropCoord s).val 1)
        ((1 - 2 * t) * (1 - 2 * t) + t * (1 - t) * -2) (Icc 0 1) t := fun t ht => by
    have a1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have a2 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t :=
      (a1.mul (a1.const_sub 1)).congr_deriv (by ring)
    refine ⟨a2.hasDerivWithinAt.congr (fun s hs => ?_) ?_, ?_⟩
    · simp [arch_val_zero, max_eq_left (mul_nonneg hs.1 (sub_nonneg.2 hs.2))]
    · simp [arch_val_zero, max_eq_left (mul_nonneg ht.1 (sub_nonneg.2 ht.2))]
    · simp only [arch_val_one]
      exact ((a2.mul ((a1.const_mul 2).const_sub 1)).congr_deriv (by ring)).hasDerivWithinAt
  have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
  have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
  refine LinearIndependent.pair_iff.2 fun x y h => ?_
  set v := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch teardropCoord) (Icc 0 1) 0 (1 : ℝ) with hv
  set w := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch teardropCoord) (Icc 0 1) 1 (1 : ℝ) with hw
  have key : ∀ k c c', HasDerivWithinAt (fun s => (arch teardropCoord s).val k) c (Icc 0 1) 0 →
      HasDerivWithinAt (fun s => (arch teardropCoord s).val k) c' (Icc 0 1) 1 →
      x * c + y * c' = 0 := fun k c c' hc hc' => by
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun p : EuclideanHalfSpace 2 => p.val k) (arch teardropCoord 0)
    have ev : L v = c := coord_mfderivWithin_arch contDiff_teardropCoord h0 k hc
    have ew : L w = c' := by
      show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) _ (arch teardropCoord 0) w = c'
      rw [arch_teardropCoord_zero_eq_one]
      exact coord_mfderivWithin_arch contDiff_teardropCoord h1 k hc'
    have e : ∀ p q : EuclideanSpace ℝ (Fin 2), L (x • p + y • q) = x * L p + y * L q := fun p q => by
      simp [map_add, map_smul]
    have := (e v w).symm.trans ((congrArg L h).trans (map_zero L))
    rw [ev, ew] at this
    exact this
  have ea := key 0 _ _ (hd 0 h0).1 (hd 1 h1).1
  have eb := key 1 _ _ (hd 0 h0).2 (hd 1 h1).2
  norm_num at ea eb
  constructor <;> linarith

end Export.CrossingCurves
