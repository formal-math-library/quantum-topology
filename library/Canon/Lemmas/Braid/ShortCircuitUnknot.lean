import Canon.Braid.Box
import Canon.Braid.Geometric
import Canon.Knot.Standard
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.SmoothMotion
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.OneBridge
import Canon.Lemmas.Knot.StandardCurves

/-!
# Trivial knots around trivial braids

An explicit knot that contains a vertical segment: the curve
`t ↦ (h (cos t), 0, -3 sin t)`, where `h c = (1 - c) * smoothTransition (2 - 4 c)` vanishes for
`c ≥ 1/2`. It meets the box of the braids on one strand exactly in the vertical segment from
`(0, 0, 1)` to `(0, 0, 0)`, outside the box it is a planar arc from the bottom of the segment to
its top, and it is isotopic to the unknot. It serves as the knot made of the trivial braid on one
strand and of a closing arc.

More generally, every knot that lies in a plane is trivial, and so is every knot that meets the
box of the braids on `n` strands in the geometric braid of a word of the trivial braid and lies
in the plane of the picture outside the box.

## Main definitions

* `Braid.ShortCircuitWitness.dKnot`: the knot.
* `Braid.ShortCircuitWitness.dKnot_isotopic_unknot`: it is trivial.
* `Braid.ShortCircuitWitness.dKnot_carrier_inter_braidBox`: it meets the box in the segment.
* `Braid.ShortCircuitWitness.dKnot_runs`, `Braid.ShortCircuitWitness.dKnot_not_runs`: how it
  runs outside the box.

## Main results

* `Knot.Link.isotopic_unknot_of_planar`: a knot in the plane of vanishing second coordinate is
  trivial.
* `Braid.isotopic_unknot_of_mk_eq_one`: a knot made of the geometric braid of a word of the
  trivial braid and of planar arcs outside the box is trivial.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Braid

namespace ShortCircuitWitness

open Knot

/-- The first coordinate of the curves of the family, as a function of the parameter `u` of the
family and of `c = cos t`: `(1 - c) * ((1 - u) + u * smoothTransition (2 - 4 c))`. -/
def profile (u c : ℝ) : ℝ := (1 - c) * ((1 - u) + u * Real.smoothTransition (2 - 4 * c))

/-- Where `c ≤ 1/4` the profile is `1 - c`. -/
theorem profile_of_le_quarter (u : ℝ) {c : ℝ} (hc : c ≤ 1 / 4) : profile u c = 1 - c := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- For `u = 1` the profile vanishes where `c ≥ 1/2`. -/
theorem profile_one_of_half_le {c : ℝ} (hc : 1 / 2 ≤ c) : profile 1 c = 0 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- For `u = 0` the profile is `1 - c`. -/
theorem profile_zero (c : ℝ) : profile 0 c = 1 - c := by
  rw [profile]; ring

/-- For `u` in `[0, 1]` and `c ≤ 1` the profile is at most `1 - c`. -/
theorem profile_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : c ≤ 1) :
    profile u c ≤ 1 - c := by
  have h1 := Real.smoothTransition.le_one (2 - 4 * c)
  have h2 : (1 - u) + u * Real.smoothTransition (2 - 4 * c) ≤ 1 := by nlinarith [hu.1, hu.2]
  rw [profile]
  nlinarith

/-- The curves of the family: `t ↦ (profile u (cos t), 0, -3 sin t)`. -/
def dFamily (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[profile u (Real.cos t), 0, -3 * Real.sin t]

theorem dFamily_apply_zero (u t : ℝ) : dFamily u t 0 = profile u (Real.cos t) := rfl

theorem dFamily_apply_one (u t : ℝ) : dFamily u t 1 = 0 := rfl

theorem dFamily_apply_two (u t : ℝ) : dFamily u t 2 = -3 * Real.sin t := rfl

/-- The profile is smooth in both parameters. -/
theorem contDiff_profile : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile p.1 (Real.cos p.2) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 - 4 * Real.cos p.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hc))
  exact (contDiff_const.sub hc).mul ((contDiff_const.sub hu).add (hu.mul hst))

/-- The family is smooth in both parameters. -/
theorem contDiff_dFamily : ContDiff ℝ ∞ fun p : ℝ × ℝ => dFamily p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => -3 * Real.sin p.2 :=
    contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  fin_cases i
  · exact contDiff_profile
  · exact contDiff_const
  · exact hs

/-- Each curve of the family is smooth. -/
theorem contDiff_dFamily_right (u : ℝ) : ContDiff ℝ ∞ (dFamily u) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  have h2 := contDiff_dFamily.comp h
  have e : ((fun p : ℝ × ℝ => dFamily p.1 p.2) ∘ fun t : ℝ => (u, t)) = dFamily u := by
    funext t
    rfl
  rwa [e] at h2

/-- Each curve of the family has period `2π`. -/
theorem periodic_dFamily (u : ℝ) : Function.Periodic (dFamily u) (2 * Real.pi) := by
  intro t
  simp only [dFamily, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For `u` in `[0, 1]` the curve is injective modulo its period. -/
theorem dFamily_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {s t : ℝ}
    (h : dFamily u s = dFamily u t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : profile u (Real.cos s) = profile u (Real.cos t) := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : -3 * Real.sin s = -3 * Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  have hsin : Real.sin s = Real.sin t := by linarith
  refine exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hsin
  have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq t
    rw [hsin] at e1
    linarith
  have key : ∀ c : ℝ, 0 < c → c ≤ 1 → profile u c ≠ profile u (-c) := by
    intro c hc hc1 heq
    have e1 := profile_le hu hc1
    have e2 := profile_of_le_quarter u (c := -c) (by linarith)
    linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hcos | hcos
  · exact hcos
  · by_contra hne
    rcases lt_trichotomy (Real.cos t) 0 with hneg | hzero | hpos
    · refine key (Real.cos s) (by linarith) (Real.cos_le_one s) ?_
      rw [h0, hcos, neg_neg]
    · rw [hcos, hzero] at hne
      simp at hne
    · refine key (Real.cos t) hpos (Real.cos_le_one t) ?_
      rw [← h0, hcos]

/-- The velocity of a curve of the family. -/
theorem hasDerivAt_dFamily (u t : ℝ) :
    HasDerivAt (dFamily u)
      (!₂[deriv (fun s => profile u (Real.cos s)) t, 0, -3 * Real.cos t] :
        EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have hd : Differentiable ℝ fun s => dFamily u s 0 :=
      ((contDiff_euclidean.1 (contDiff_dFamily_right u)) 0).differentiable (by simp)
    exact (hd t).hasDerivAt
  · exact hasDerivAt_const t (0 : ℝ)
  · exact (Real.hasDerivAt_sin t).const_mul (-3)

/-- The velocity of a curve of the family vanishes nowhere. -/
theorem deriv_dFamily_ne_zero (u t : ℝ) : deriv (dFamily u) t ≠ 0 := by
  rw [(hasDerivAt_dFamily u t).deriv]
  intro h
  have h0 : deriv (fun s => profile u (Real.cos s)) t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : -3 * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hcos : Real.cos t = 0 := by linarith
  have hev : (fun s => profile u (Real.cos s)) =ᶠ[nhds t] fun s => 1 - Real.cos s := by
    have hlt : ∀ᶠ s in nhds t, Real.cos s < 1 / 4 :=
      Real.continuous_cos.continuousAt.eventually (gt_mem_nhds (by rw [hcos]; norm_num))
    filter_upwards [hlt] with s hs
    exact profile_of_le_quarter u hs.le
  rw [hev.deriv_eq, ((Real.hasDerivAt_cos t).const_sub 1).deriv] at h0
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The curve of the family at `u = 1`, a knot that contains a vertical segment. -/
def dKnot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => dFamily 1) (fun _ => contDiff_dFamily_right 1)
    (fun _ => periodic_dFamily 1) (fun _ => deriv_dFamily_ne_zero 1)
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      dFamily_injective ⟨zero_le_one, le_rfl⟩ h⟩)

theorem dKnot_apply (i : Fin 1) (t : ℝ) : dKnot i t = dFamily 1 t := rfl

/-- The curve of the family at `u = 0`, an ellipse. -/
def ellipse : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => dFamily 0) (fun _ => contDiff_dFamily_right 0)
    (fun _ => periodic_dFamily 0) (fun _ => deriv_dFamily_ne_zero 0)
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      dFamily_injective ⟨le_rfl, zero_le_one⟩ h⟩)

/-- The ellipse is isotopic to the knot with a vertical segment. -/
theorem ellipse_isotopic_dKnot : ellipse.IsotopicB dKnot :=
  Link.isotopic_of_curveFamily ellipse dKnot (fun u _ => dFamily u) (fun _ => contDiff_dFamily)
    (fun u _ _ => periodic_dFamily u) (fun u _ _ => deriv_dFamily_ne_zero u)
    (fun _ hu i j _ _ h => ⟨Subsingleton.elim i j, dFamily_injective hu h⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- A family of ellipses from the ellipse of the first family to the unit circle of the
horizontal plane. -/
def turn (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - u) - Real.cos (Real.pi * u) * Real.cos t, u * Real.sin t,
    Real.sin (Real.pi * u) * Real.cos t - 3 * (1 - u) * Real.sin t]

/-- The second family is smooth in both parameters. -/
theorem contDiff_turn : ContDiff ℝ ∞ fun p : ℝ × ℝ => turn p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hcu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi * p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul hu)
  have hsu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi * p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul hu)
  fin_cases i
  · exact (contDiff_const.sub hu).sub (hcu.mul hc)
  · exact hu.mul hs
  · exact (hsu.mul hc).sub ((contDiff_const.mul (contDiff_const.sub hu)).mul hs)

/-- Each curve of the second family has period `2π`. -/
theorem periodic_turn (u : ℝ) : Function.Periodic (turn u) (2 * Real.pi) := by
  intro t
  simp only [turn, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a curve of the second family. -/
theorem hasDerivAt_turn (u t : ℝ) :
    HasDerivAt (turn u)
      (!₂[Real.cos (Real.pi * u) * Real.sin t, u * Real.cos t,
        -(Real.sin (Real.pi * u) * Real.sin t) - 3 * (1 - u) * Real.cos t] :
        EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h := ((Real.hasDerivAt_cos t).const_mul (Real.cos (Real.pi * u))).const_sub (1 - u)
    have e : -(Real.cos (Real.pi * u) * -Real.sin t) = Real.cos (Real.pi * u) * Real.sin t := by
      ring
    rw [e] at h
    exact h
  · exact (Real.hasDerivAt_sin t).const_mul u
  · have h := ((Real.hasDerivAt_cos t).const_mul (Real.sin (Real.pi * u))).sub
      ((Real.hasDerivAt_sin t).const_mul (3 * (1 - u)))
    have e : Real.sin (Real.pi * u) * -Real.sin t - 3 * (1 - u) * Real.cos t =
        -(Real.sin (Real.pi * u) * Real.sin t) - 3 * (1 - u) * Real.cos t := by ring
    rw [e] at h
    exact h

/-- For `u` in `[0, 1]` the velocity of a curve of the second family vanishes nowhere. -/
theorem deriv_turn_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (turn u) t ≠ 0 := by
  rw [(hasDerivAt_turn u t).deriv]
  intro h
  have h0 : Real.cos (Real.pi * u) * Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : u * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : -(Real.sin (Real.pi * u) * Real.sin t) - 3 * (1 - u) * Real.cos t = 0 :=
    congrFun (congrArg WithLp.ofLp h) 2
  have e := Real.sin_sq_add_cos_sq t
  have eu := Real.sin_sq_add_cos_sq (Real.pi * u)
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · rw [← hu0] at h0 h2
    simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, neg_zero, sub_zero,
      zero_sub] at h0 h2
    nlinarith
  · have hc : Real.cos t = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact h
    rw [hc] at h2 e
    have hs : Real.sin t ^ 2 = 1 := by linarith
    have ha : Real.cos (Real.pi * u) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · rw [h] at hs; norm_num at hs
    have hb : Real.sin (Real.pi * u) = 0 := by
      have h2' : Real.sin (Real.pi * u) * Real.sin t = 0 := by linarith
      rcases mul_eq_zero.1 h2' with h | h
      · exact h
      · rw [h] at hs; norm_num at hs
    rw [ha, hb] at eu
    norm_num at eu

/-- For `u` in `[0, 1]` a curve of the second family is injective modulo its period. -/
theorem turn_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {s t : ℝ}
    (h : turn u s = turn u t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (1 - u) - Real.cos (Real.pi * u) * Real.cos s =
      (1 - u) - Real.cos (Real.pi * u) * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : u * Real.sin s = u * Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (Real.pi * u) * Real.cos s - 3 * (1 - u) * Real.sin s =
      Real.sin (Real.pi * u) * Real.cos t - 3 * (1 - u) * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 2
  have eu := Real.sin_sq_add_cos_sq (Real.pi * u)
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · rw [← hu0] at h0 h2
    simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, sub_zero,
      zero_sub] at h0 h2
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)
  · have hs : Real.sin s = Real.sin t := mul_left_cancel₀ hu0.ne' h1
    rw [hs] at h2
    have ha : Real.cos (Real.pi * u) * (Real.cos s - Real.cos t) = 0 := by linarith
    have hb : Real.sin (Real.pi * u) * (Real.cos s - Real.cos t) = 0 := by linarith
    have hc : Real.cos s - Real.cos t = 0 := by
      by_contra hne
      have ha' := (mul_eq_zero.1 ha).resolve_right hne
      have hb' := (mul_eq_zero.1 hb).resolve_right hne
      rw [ha', hb'] at eu
      norm_num at eu
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) hs

/-- The ellipse is isotopic to the unknot. -/
theorem ellipse_isotopic_unknot : ellipse.IsotopicB unknot := by
  refine Link.isotopic_of_curveFamily ellipse unknot (fun u _ => turn u) (fun _ => contDiff_turn)
    (fun u _ _ => periodic_turn u) (fun _ hu _ => deriv_turn_ne_zero hu)
    (fun u hu i j _ _ h => ⟨Subsingleton.elim i j, turn_injective hu h⟩) ?_ ?_
  · intro i t
    show turn 0 t = dFamily 0 t
    simp [turn, dFamily, profile_zero]
  · intro i t
    show turn 1 t = unknotCurve t
    simp [turn, unknotCurve]

/-- The knot with a vertical segment is trivial. -/
theorem dKnot_isotopic_unknot : dKnot.IsotopicB unknot :=
  ellipse_isotopic_dKnot.symm.trans ellipse_isotopic_unknot

/-! ### The knot is in short-circuit position -/

/-- The knot with a vertical segment is inside the box of the braids on one strand exactly at the
parameters `t` with `cos t ≥ 1/2` and `-1/3 ≤ sin t ≤ 0`, and there it is on the vertical
segment. -/
theorem dFamily_one_mem_braidBox_iff (t : ℝ) :
    dFamily 1 t ∈ braidBox (2 * 0 + 1) ↔
      1 / 2 ≤ Real.cos t ∧ -1 / 3 ≤ Real.sin t ∧ Real.sin t ≤ 0 := by
  have e := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨-, h2, -, -, h5, h6⟩
    rw [dFamily_apply_zero] at h2
    rw [dFamily_apply_two] at h5 h6
    have hs1 : -1 / 3 ≤ Real.sin t := by linarith
    have hs2 : Real.sin t ≤ 0 := by linarith
    refine ⟨?_, hs1, hs2⟩
    by_contra hc
    rw [not_le] at hc
    have hc' : Real.cos t ≤ -1 / 2 := by
      by_contra hc2
      rw [not_le] at hc2
      nlinarith
    rw [profile_of_le_quarter 1 (by linarith)] at h2
    norm_num at h2
    linarith
  · rintro ⟨hc, hs1, hs2⟩
    have hp : dFamily 1 t 0 = 0 := by rw [dFamily_apply_zero, profile_one_of_half_le hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; norm_num
    · rw [hp]; norm_num
    · rw [dFamily_apply_one]; norm_num
    · rw [dFamily_apply_one]; norm_num
    · rw [dFamily_apply_two]; linarith
    · rw [dFamily_apply_two]; linarith

/-- The knot with a vertical segment meets the box of the braids on one strand exactly in the
geometric braid of the empty word, the vertical segment from `(0, 0, 1)` to `(0, 0, 0)`. -/
theorem dKnot_carrier_inter_braidBox :
    dKnot.carrier ∩ braidBox (2 * 0 + 1) =
      geometricBraid ([] : List (Fin (2 * 0 + 1 - 1) × Bool)) := by
  rw [geometricBraid_nil]
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨hp, hbox⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    rw [dKnot_apply] at hbox ⊢
    obtain ⟨hc, hs1, hs2⟩ := (dFamily_one_mem_braidBox_iff t).1 hbox
    refine ⟨0, 1 + 3 * Real.sin t, by linarith, by linarith, ?_⟩
    rw [dFamily, profile_one_of_half_le hc]
    simp
  · rintro ⟨k, s, hs0, hs1, rfl⟩
    have hk : ((k : ℕ) : ℝ) = 0 := by simp
    have hx1 : -1 ≤ (s - 1) / 3 := by linarith
    have hx2 : (s - 1) / 3 ≤ 1 := by linarith
    have hsin : Real.sin (Real.arcsin ((s - 1) / 3)) = (s - 1) / 3 := Real.sin_arcsin hx1 hx2
    have hcos : 1 / 2 ≤ Real.cos (Real.arcsin ((s - 1) / 3)) := by
      rw [Real.cos_arcsin]
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hval : dFamily 1 (Real.arcsin ((s - 1) / 3)) = !₂[((k : ℕ) : ℝ), 0, 1 - s] := by
      rw [dFamily, profile_one_of_half_le hcos, hsin, hk]
      congr 1
      ext i
      fin_cases i <;> simp
      ring
    refine ⟨Link.mem_carrier.2 ⟨0, Real.arcsin ((s - 1) / 3), hval⟩, ?_⟩
    rw [← hval, dFamily_one_mem_braidBox_iff, hsin]
    exact ⟨hcos, by linarith, by linarith⟩

/-- Every point of the knot with a vertical segment lies in the plane of vanishing second
coordinate. -/
theorem dKnot_apply_one (i : Fin 1) (t : ℝ) : dKnot i t 1 = 0 := rfl

/-- The knot with a vertical segment runs outside the box from the bottom end `(0, 0, 0)` of the
segment to its top end `(0, 0, 1)`: it is at the bottom end at the parameter `0`, at the top end
at the later parameter `2π - arcsin (1/3)`, and in between it does not meet the box. -/
theorem dKnot_runs :
    ∃ s t : ℝ, s < t ∧ dKnot 0 s = !₂[(0 : ℝ), 0, 0] ∧ dKnot 0 t = !₂[(0 : ℝ), 0, 1] ∧
      ∀ u ∈ Set.Ioo s t, dKnot 0 u ∉ braidBox (2 * 0 + 1) := by
  have hα1 : Real.sin (Real.arcsin (1 / 3)) = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hα2 : 1 / 2 ≤ Real.cos (Real.arcsin (1 / 3)) := by
    rw [Real.cos_arcsin]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hα3 : Real.arcsin (1 / 3) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hα4 : 0 ≤ Real.arcsin (1 / 3) := Real.arcsin_nonneg.2 (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨0, 2 * Real.pi - Real.arcsin (1 / 3), by linarith, ?_, ?_, ?_⟩
  · rw [dKnot_apply, dFamily, Real.cos_zero, Real.sin_zero,
      profile_one_of_half_le (by norm_num)]
    simp
  · rw [dKnot_apply, dFamily, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      profile_one_of_half_le hα2, hα1]
    norm_num
  · rintro u ⟨hu0, hu1⟩ hmem
    rw [dKnot_apply, dFamily_one_mem_braidBox_iff] at hmem
    obtain ⟨hc, hs1, hs2⟩ := hmem
    have h1 : Real.pi ≤ u := by
      by_contra hlt
      rw [not_le] at hlt
      linarith [Real.sin_pos_of_pos_of_lt_pi hu0 hlt]
    have h2 : 3 * Real.pi / 2 < u := by
      by_contra hle
      rw [not_lt] at hle
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := u) (by linarith) (by linarith)
      linarith
    have h3 : Real.sin (u - 2 * Real.pi) < Real.sin (-Real.arcsin (1 / 3)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi, Real.sin_neg, hα1] at h3
    linarith

/-- The knot with a vertical segment is at the bottom end `(0, 0, 0)` of the strand exactly at
the parameters that are multiples of `2π`. -/
theorem dFamily_one_eq_bottom {t : ℝ} (h : dFamily 1 t = !₂[(0 : ℝ), 0, 0]) :
    ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = t := by
  have h0 : profile 1 (Real.cos t) = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : -3 * Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hsin : Real.sin t = 0 := by linarith
  have e := Real.sin_sq_add_cos_sq t
  rw [hsin] at e
  have hcos : Real.cos t = 1 ∨ Real.cos t = -1 := by
    have : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hcos with hc | hc
  · exact (Real.cos_eq_one_iff t).1 hc
  · rw [hc, profile_of_le_quarter 1 (by norm_num)] at h0
    norm_num at h0

/-- The knot with a vertical segment does not run outside the box from the bottom end of the
segment back to the bottom end: between two parameters at which it is there it goes once around,
through the segment. -/
theorem dKnot_not_runs :
    ¬ ∃ s t : ℝ, s < t ∧ dKnot 0 s = !₂[(0 : ℝ), 0, 0] ∧ dKnot 0 t = !₂[(0 : ℝ), 0, 0] ∧
      ∀ u ∈ Set.Ioo s t, dKnot 0 u ∉ braidBox (2 * 0 + 1) := by
  rintro ⟨s, t, hst, hs, ht, hout⟩
  rw [dKnot_apply] at hs ht
  obtain ⟨m, rfl⟩ := dFamily_one_eq_bottom hs
  obtain ⟨m', rfl⟩ := dFamily_one_eq_bottom ht
  have hpi := Real.pi_pos
  have hmm : m < m' := by
    have h1 : (m : ℝ) < m' := lt_of_mul_lt_mul_right hst (by positivity)
    exact_mod_cast h1
  have hmm' : ((m + 1 : ℤ) : ℝ) ≤ m' := by exact_mod_cast hmm
  have hα1 : Real.sin (Real.arcsin (1 / 3)) = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hα2 : 1 / 2 ≤ Real.cos (Real.arcsin (1 / 3)) := by
    rw [Real.cos_arcsin]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hα3 : Real.arcsin (1 / 3) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hα4 : 0 < Real.arcsin (1 / 3) := Real.arcsin_pos.2 (by norm_num)
  refine hout (((m + 1 : ℤ) : ℝ) * (2 * Real.pi) - Real.arcsin (1 / 3)) ⟨?_, ?_⟩ ?_
  · push_cast
    nlinarith
  · have : ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) ≤ (m' : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hmm' (by positivity)
    linarith
  · rw [dKnot_apply, dFamily_one_mem_braidBox_iff, Real.cos_int_mul_two_pi_sub,
      Real.sin_int_mul_two_pi_sub, hα1]
    exact ⟨hα2, by norm_num, by norm_num⟩

end ShortCircuitWitness

end Braid

/-! ### Knots in a plane -/

namespace Knot

namespace Link

/-- **Knots in a plane are trivial.** A knot of `ℝ³` that lies in the plane of vanishing second
coordinate is isotopic to the unknot: lifted by `cos t` in the second coordinate, where `t` is
the parameter of the knot, it becomes a knot with one maximum and one minimum in that direction,
which is trivial by `Knot.OneBridge.isotopic_unknot_of_arcs`. -/
theorem isotopic_unknot_of_planar
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ t, K 0 t 1 = 0) : K.IsotopicB unknot := by
  have hπ := Real.pi_pos
  have hy0 : ∀ t, deriv (fun s => K 0 s 1) t = 0 := by
    intro t
    have e : (fun s => K 0 s 1) = fun _ => (0 : ℝ) := funext h
    rw [e]
    exact deriv_const t 0
  -- the lift by the cosine of the parameter
  obtain ⟨K₁, h01, hK₁⟩ := OneBridge.exists_isotopic_of_coordFamily K (fun _ t => K 0 t 0)
    (fun v t => v * Real.cos t) (fun _ t => K 0 t 2)
    ((OneBridge.contDiff_coord K 0).comp contDiff_snd)
    (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd))
    ((OneBridge.contDiff_coord K 2).comp contDiff_snd)
    (fun _ _ => OneBridge.periodic_coord K 0)
    (fun v _ t => by
      show v * Real.cos (t + 2 * Real.pi) = v * Real.cos t
      rw [Real.cos_add_two_pi])
    (fun _ _ => OneBridge.periodic_coord K 2)
    (fun v _ t hX _ => OneBridge.deriv_coord_ne_zero K t hX (hy0 t))
    (fun v _ s t hX _ hZ => OneBridge.injective_coord K hX (by rw [h s, h t]) hZ)
    (fun t => by
      ext j
      fin_cases j
      · rfl
      · simp [h t]
      · rfl)
  -- a quarter turn about the first axis makes the cosine the height
  have ha : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hb : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hab : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hA : Function.Injective (InnerProductGeometry.planeRotation
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) (Real.pi / 2)) :=
    (InnerProductGeometry.planeRotationEquiv _ _ ha hb hab (Real.pi / 2)).injective
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ i t, K₂ i t = InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ)) (Real.pi / 2) (K₁ i t) + 0 :=
    ⟨K₁.mapAffine _ hA 0, fun i t => rfl⟩
  have h12 : K₁.IsotopicB K₂ :=
    isotopic_of_rotation_first_axis_add (Real.pi / 2) 0 fun i t => by
      rw [hK₂, planeRotation_single_one_two]
  have hz : (fun s => K₂ 0 s 2) = fun s => Real.cos s := by
    funext s
    rw [hK₂, planeRotation_single_one_two, hK₁ s]
    simp
  refine (h01.trans h12).trans (OneBridge.isotopic_unknot_of_arcs K₂ (a := Real.pi)
    (b := 2 * Real.pi) (by linarith) (by linarith) ?_ ?_)
  · intro t ht
    rw [hz, Real.deriv_cos]
    have h1 : 0 < Real.sin (t - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    rw [Real.sin_sub_pi] at h1
    linarith
  · intro t ht
    rw [hz, Real.deriv_cos]
    have h1 : 0 < Real.sin (t - 2 * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    rw [Real.sin_sub_two_pi] at h1
    linarith

end Link

end Knot

/-! ### Knots around the trivial braid -/

namespace Braid

/-- **The knot around a trivial braid is trivial.** A knot that meets the box of the braids on `n`
strands exactly in the geometric braid of a word that represents the trivial braid, and lies in
the plane of vanishing second coordinate outside the box, is isotopic to the unknot: it is
isotopic to a knot that meets the box in `n` vertical segments, and this knot lies in a plane. -/
theorem isotopic_unknot_of_mk_eq_one {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0)
    (h : BraidGroup.mk n (FreeGroup.mk w) = 1) : K.IsotopicB Knot.unknot := by
  have h' : BraidGroup.mk n (FreeGroup.mk w) =
      BraidGroup.mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) := by
    rw [h, ← FreeGroup.one_eq_mk, map_one]
  obtain ⟨K', hiso, hbox', hplane', -, -⟩ := exists_isotopic_of_mk_eq hbox hplane h'
  refine hiso.trans (Knot.Link.isotopic_unknot_of_planar K' fun t => ?_)
  have hmem : K' 0 t ∈ K'.carrier := Set.mem_iUnion.2 ⟨0, t, rfl⟩
  by_cases hb : K' 0 t ∈ braidBox n
  · have hp : K' 0 t ∈ geometricBraid ([] : List (Fin (n - 1) × Bool)) := by
      rw [← hbox']
      exact ⟨hmem, hb⟩
    rw [geometricBraid_nil] at hp
    obtain ⟨j, s, -, -, hp⟩ := hp
    rw [hp]
    simp
  · exact hplane' _ hmem hb

end Braid
