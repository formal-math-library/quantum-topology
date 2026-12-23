/-
The tube around the arc of the unit ball, in the cube and in the ball, and its chart.
-/
import Canon.Lemmas.CGP.UnitBall.Profiles
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.RibbonGraph.SpaceOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The tube of the unit ball

The ribbon of the unit ball is drawn in the cube as a cup-shaped arc with both ends on the top
face, and lies in the ball on the diameter of the first axis.  This file builds a tube around
each of the two curves, parametrised by the same domain, and the chart which carries the first
tube onto the second.  Near the two ends the tube of the ball is radial, as the collar of the
ball is.

## Main definitions

* `CGP.UnitBall.tubeDomain`: the common domain of the two tubes.
* `CGP.UnitBall.cubeTube`: the cup-shaped tube in the cube.
* `CGP.UnitBall.ballTube`: the straight tube in the ball.
* `CGP.UnitBall.tubeNhd`, `CGP.UnitBall.tubeChart`: the image of the first tube and the chart
  `ballTube ∘ cubeTube⁻¹` on it, a smooth injective map which preserves orientation.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set

noncomputable section

namespace CGP.UnitBall

/-! ### The tube in the cube -/

/-- The domain of the two tube maps: points `(t, a, b)` with `|t| < 1` and `a² + b² < 1/64`. -/
def tubeDomain : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2}

/-- The tube in the cube: a cup-shaped tube around the curve `t ↦ cubeTube (t, 0, 0)`, which
runs from `(1/4, 1/2, 1)` at `t = 1` down, across and up to `(3/4, 1/2, 1)` at `t = -1`, and
is vertical for `|t| ≥ 1/2`. -/
def cubeTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - (1 / 4 + p.2.2) * bendSide p.1, 1 / 2 + p.2.1,
    1 / 2 + p.1 ^ 2 / 2 - (1 / 4 + p.2.2) * bendCap p.1)

/-- The domain of the tubes is open. -/
theorem isOpen_tubeDomain : IsOpen tubeDomain := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => |p.1| := continuous_abs.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 + p.2.2 ^ 2 :=
    ((continuous_fst.comp continuous_snd).pow 2).add ((continuous_snd.comp continuous_snd).pow 2)
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- The tube in the cube is smooth. -/
theorem contDiff_cubeTube : ContDiff ℝ ∞ cubeTube := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) := contDiff_snd.comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => bendSide p.1) := contDiff_bendSide.comp h1
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => bendCap p.1) := contDiff_bendCap.comp h1
  exact (contDiff_const.sub ((contDiff_const.add h3).mul hs)).prodMk
    ((contDiff_const.add h2).prodMk
      ((contDiff_const.add ((h1.pow 2).div_const 2)).sub ((contDiff_const.add h3).mul hc)))

/-- The side profile vanishes at `0`. -/
theorem bendSide_zero : bendSide 0 = 0 := by
  rw [bendSide_of_abs_le (by norm_num)]
  norm_num

/-- The cap profile is `1` at `0`. -/
theorem bendCap_zero : bendCap 0 = 1 :=
  bendCap_of_abs_le (by norm_num)

/-- The side profile is negative on the negative half-line. -/
theorem bendSide_lt_zero {t : ℝ} (h : t < 0) : bendSide t < 0 := by
  have h1 := bendSide_pos (neg_pos.2 h)
  rw [bendSide_neg] at h1
  linarith

/-- The side profile is positive exactly on the positive half-line. -/
theorem bendSide_pos_iff {t : ℝ} : 0 < bendSide t ↔ 0 < t := by
  refine ⟨fun h => ?_, bendSide_pos⟩
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact absurd (bendSide_lt_zero ht) (not_lt.2 h.le)
  · rw [ht, bendSide_zero] at h
    exact absurd h (lt_irrefl 0)
  · exact ht

/-- The side profile is negative exactly on the negative half-line. -/
theorem bendSide_lt_zero_iff {t : ℝ} : bendSide t < 0 ↔ t < 0 := by
  refine ⟨fun h => ?_, bendSide_lt_zero⟩
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact ht
  · rw [ht, bendSide_zero] at h
    exact absurd h (lt_irrefl 0)
  · exact absurd (bendSide_pos ht) (not_lt.2 h.le)

/-- In the tube domain both transverse coordinates lie strictly between `-1/8` and `1/8`. -/
theorem abs_lt_of_mem_tubeDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (-(1 / 8) < p.2.1 ∧ p.2.1 < 1 / 8) ∧ -(1 / 8) < p.2.2 ∧ p.2.2 < 1 / 8 := by
  have h := hp.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [sq_nonneg p.2.2, sq_nonneg (p.2.1 + 1 / 8)]
  · nlinarith [sq_nonneg p.2.2, sq_nonneg (p.2.1 - 1 / 8)]
  · nlinarith [sq_nonneg p.2.1, sq_nonneg (p.2.2 + 1 / 8)]
  · nlinarith [sq_nonneg p.2.1, sq_nonneg (p.2.2 - 1 / 8)]

/-- On the positive side a smaller `t` cannot give the same first and third coordinates. -/
theorem bend_lt_false {t t' R R' : ℝ} (ht : 0 < t) (htt : t < t') (hR' : 0 < R')
    (h1 : R * bendSide t = R' * bendSide t')
    (h3 : t ^ 2 / 2 - R * bendCap t = t' ^ 2 / 2 - R' * bendCap t') : False := by
  have hs : 0 < bendSide t := bendSide_pos ht
  have hss : bendSide t ≤ bendSide t' :=
    monotoneOn_bendSide (mem_Ici.2 ht.le) (mem_Ici.2 (ht.trans htt).le) htt.le
  have hcc : bendCap t' ≤ bendCap t :=
    antitoneOn_bendCap (mem_Ici.2 ht.le) (mem_Ici.2 (ht.trans htt).le) htt.le
  have hc' : 0 ≤ bendCap t' := bendCap_nonneg t'
  have hRR : R' ≤ R := by
    by_contra hcon
    have hcon' : R < R' := not_le.1 hcon
    nlinarith [mul_pos (sub_pos.2 hcon') hs, mul_nonneg hR'.le (sub_nonneg.2 hss)]
  nlinarith [mul_nonneg (sub_nonneg.2 hRR) (hc'.trans hcc), mul_nonneg hR'.le (sub_nonneg.2 hcc),
    mul_pos (sub_pos.2 htt) (add_pos ht (ht.trans htt))]

/-- On the positive side the first and third coordinates determine `t` and the radius `R`. -/
theorem bend_inj_of_pos {t t' R R' : ℝ} (ht : 0 < t) (ht' : 0 < t') (hR : 0 < R) (hR' : 0 < R')
    (h1 : R * bendSide t = R' * bendSide t')
    (h3 : t ^ 2 / 2 - R * bendCap t = t' ^ 2 / 2 - R' * bendCap t') : t = t' ∧ R = R' := by
  rcases lt_trichotomy t t' with h | h | h
  · exact (bend_lt_false ht h hR' h1 h3).elim
  · subst h
    exact ⟨rfl, mul_right_cancel₀ (bendSide_pos ht).ne' h1⟩
  · exact (bend_lt_false ht' h hR h1.symm h3.symm).elim

/-- The tube in the cube is injective on its domain. -/
theorem injOn_cubeTube : InjOn cubeTube tubeDomain := by
  rintro ⟨t, a, b⟩ hp ⟨t', a', b'⟩ hp' h
  obtain ⟨-, hb, -⟩ := abs_lt_of_mem_tubeDomain hp
  obtain ⟨-, hb', -⟩ := abs_lt_of_mem_tubeDomain hp'
  simp only [cubeTube, Prod.mk.injEq] at h hb hb'
  obtain ⟨h1, h2, h3⟩ := h
  have hR : 0 < 1 / 4 + b := by linarith
  have hR' : 0 < 1 / 4 + b' := by linarith
  have h1' : (1 / 4 + b) * bendSide t = (1 / 4 + b') * bendSide t' := by linarith
  have h3' : t ^ 2 / 2 - (1 / 4 + b) * bendCap t = t' ^ 2 / 2 - (1 / 4 + b') * bendCap t' := by
    linarith
  have ha : a = a' := by linarith
  have key : t = t' ∧ 1 / 4 + b = 1 / 4 + b' := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hs : bendSide t < 0 := bendSide_lt_zero ht
      have ht' : t' < 0 := by
        rw [← bendSide_lt_zero_iff]
        by_contra hcon
        have hcon' : 0 ≤ bendSide t' := not_lt.1 hcon
        nlinarith [mul_neg_of_pos_of_neg hR hs, mul_nonneg hR'.le hcon']
      have e := bend_inj_of_pos (neg_pos.2 ht) (neg_pos.2 ht') hR hR'
        (by rw [bendSide_neg, bendSide_neg]; linarith)
        (by rw [bendCap_neg, bendCap_neg, neg_sq, neg_sq]; exact h3')
      exact ⟨neg_injective e.1, e.2⟩
    · subst ht
      rw [bendSide_zero, mul_zero] at h1'
      have hs' : bendSide t' = 0 := by
        rcases mul_eq_zero.1 h1'.symm with h0 | h0
        · exact absurd h0 hR'.ne'
        · exact h0
      have ht' : t' = 0 := by
        rcases lt_trichotomy t' 0 with h0 | h0 | h0
        · exact absurd hs' (bendSide_lt_zero h0).ne
        · exact h0
        · exact absurd hs' (bendSide_pos h0).ne'
      subst ht'
      rw [bendCap_zero] at h3'
      exact ⟨rfl, by linarith⟩
    · have hs : 0 < bendSide t := bendSide_pos ht
      have ht' : 0 < t' := by
        rw [← bendSide_pos_iff]
        by_contra hcon
        have hcon' : bendSide t' ≤ 0 := not_lt.1 hcon
        nlinarith [mul_pos hR hs, mul_nonneg hR'.le (neg_nonneg.2 hcon')]
      exact bend_inj_of_pos ht ht' hR hR' h1' h3'
  obtain ⟨e1, e2⟩ := key
  have hbb : b = b' := by linarith
  rw [e1, ha, hbb]

/-- The tube in the cube lies in the open cube. -/
theorem cubeTube_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) : cubeTube p ∈ openCube := by
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := abs_lt_of_mem_tubeDomain hp
  obtain ⟨ht1, ht2⟩ := abs_lt.1 hp.1
  obtain ⟨hs1, hs2⟩ := abs_le.1 (abs_bendSide_le_one p.1)
  have hc0 := bendCap_nonneg p.1
  have hc1 := bendCap_le_one p.1
  have hR : 0 < 1 / 4 + p.2.2 := by linarith
  have hx1 := mul_nonneg hR.le (sub_nonneg.2 hs2)
  have hx2 := mul_nonneg hR.le (sub_nonneg.2 hs1)
  have hz1 := mul_nonneg hR.le hc0
  have hz2 := mul_nonneg hR.le (sub_nonneg.2 hc1)
  have ht : 0 < (1 - p.1) * (1 + p.1) := mul_pos (by linarith) (by linarith)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [cubeTube] <;> nlinarith

/-- The derivative of the cube tube along a line is its Fréchet derivative on the direction. -/
theorem hasDerivAt_cubeTube_line (p v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun u : ℝ => cubeTube (p + u • v)) (fderiv ℝ cubeTube p v) 0 := by
  have hf : HasFDerivAt cubeTube (fderiv ℝ cubeTube p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_cubeTube.differentiable (by simp)) p).hasFDerivAt
  have hg : HasDerivAt (fun u : ℝ => p + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact hf.comp_hasDerivAt 0 hg

/-- The derivative of the side profile along a translated parameter. -/
theorem hasDerivAt_bendSide_add (t : ℝ) :
    HasDerivAt (fun u : ℝ => bendSide (t + u)) (deriv bendSide t) 0 := by
  have h : HasDerivAt bendSide (deriv bendSide t) (t + 0) := by
    rw [add_zero]
    exact ((contDiff_bendSide.differentiable (by simp)) t).hasDerivAt
  exact h.comp_const_add t 0

/-- The derivative of the cap profile along a translated parameter. -/
theorem hasDerivAt_bendCap_add (t : ℝ) :
    HasDerivAt (fun u : ℝ => bendCap (t + u)) (deriv bendCap t) 0 := by
  have h : HasDerivAt bendCap (deriv bendCap t) (t + 0) := by
    rw [add_zero]
    exact ((contDiff_bendCap.differentiable (by simp)) t).hasDerivAt
  exact h.comp_const_add t 0

/-- The derivative of the tube in the cube along its axis. -/
theorem fderiv_cubeTube_one (p : ℝ × ℝ × ℝ) :
    fderiv ℝ cubeTube p (1, 0, 0) =
      (-(1 / 4 + p.2.2) * deriv bendSide p.1, 0, p.1 - (1 / 4 + p.2.2) * deriv bendCap p.1) := by
  have e : (fun u : ℝ => cubeTube (p + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) = fun u : ℝ =>
      (1 / 2 - (1 / 4 + p.2.2) * bendSide (p.1 + u), 1 / 2 + p.2.1,
        1 / 2 + (p.1 + u) ^ 2 / 2 - (1 / 4 + p.2.2) * bendCap (p.1 + u)) := by
    funext u
    simp [cubeTube]
  have h := hasDerivAt_cubeTube_line p (1, 0, 0)
  rw [e] at h
  refine h.unique (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
  · have h1 := ((hasDerivAt_bendSide_add p.1).const_mul (1 / 4 + p.2.2)).const_sub (1 / 2)
    exact h1.congr_deriv (by ring)
  · exact hasDerivAt_const _ _
  · have h2 : HasDerivAt (fun u : ℝ => (p.1 + u) ^ 2) (2 * p.1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add p.1).fun_pow 2
    have h1 : HasDerivAt (fun u : ℝ => 1 / 2 + (p.1 + u) ^ 2 / 2 -
        (1 / 4 + p.2.2) * bendCap (p.1 + u))
        (2 * p.1 / 2 - (1 / 4 + p.2.2) * deriv bendCap p.1) 0 :=
      ((h2.div_const 2).const_add (1 / 2)).fun_sub
        ((hasDerivAt_bendCap_add p.1).const_mul (1 / 4 + p.2.2))
    exact h1.congr_deriv (by ring)

/-- The derivative of the tube in the cube in the second direction. -/
theorem fderiv_cubeTube_two (p : ℝ × ℝ × ℝ) : fderiv ℝ cubeTube p (0, 1, 0) = (0, 1, 0) := by
  have e : (fun u : ℝ => cubeTube (p + u • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))) = fun u : ℝ =>
      (1 / 2 - (1 / 4 + p.2.2) * bendSide p.1, 1 / 2 + (p.2.1 + u),
        1 / 2 + p.1 ^ 2 / 2 - (1 / 4 + p.2.2) * bendCap p.1) := by
    funext u
    simp [cubeTube]
  have h := hasDerivAt_cubeTube_line p (0, 1, 0)
  rw [e] at h
  refine h.unique (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
  · exact hasDerivAt_const _ _
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2.1).const_add (1 / 2)
  · exact hasDerivAt_const _ _

/-- The derivative of the tube in the cube in the third direction. -/
theorem fderiv_cubeTube_three (p : ℝ × ℝ × ℝ) :
    fderiv ℝ cubeTube p (0, 0, 1) = (-bendSide p.1, 0, -bendCap p.1) := by
  have e : (fun u : ℝ => cubeTube (p + u • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) = fun u : ℝ =>
      (1 / 2 - (1 / 4 + (p.2.2 + u)) * bendSide p.1, 1 / 2 + p.2.1,
        1 / 2 + p.1 ^ 2 / 2 - (1 / 4 + (p.2.2 + u)) * bendCap p.1) := by
    funext u
    simp [cubeTube]
  have h := hasDerivAt_cubeTube_line p (0, 0, 1)
  rw [e] at h
  have hu : HasDerivAt (fun u : ℝ => 1 / 4 + (p.2.2 + u)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2.2).const_add (1 / 4)
  refine h.unique (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
  · have h1 := (hu.mul_const (bendSide p.1)).const_sub (1 / 2)
    exact h1.congr_deriv (by ring)
  · exact hasDerivAt_const _ _
  · have h1 := (hu.mul_const (bendCap p.1)).const_sub (1 / 2 + p.1 ^ 2 / 2)
    exact h1.congr_deriv (by ring)

/-- The tube in the cube has positive Jacobian on its domain. -/
theorem det3_fderiv_cubeTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ cubeTube p (1, 0, 0)) (fderiv ℝ cubeTube p (0, 1, 0))
      (fderiv ℝ cubeTube p (0, 0, 1)) := by
  obtain ⟨-, hb, -⟩ := abs_lt_of_mem_tubeDomain hp
  have hR : 0 < 1 / 4 + p.2.2 := by linarith
  have h := bend_det_pos p.1 hR
  rw [fderiv_cubeTube_one, fderiv_cubeTube_two, fderiv_cubeTube_three]
  simp only [det3]
  nlinarith

/-! ### The tube in the ball -/

/-- The tube in the ball, around the diameter `t ↦ (t, 0, 0)`: it is the radial map
`(t, a, b) ↦ |t| (± √(1 - a² - b²), a, b)` for `|t| ≥ 1/4`. -/
def ballTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), ballScale p.1 * p.2.1, ballScale p.1 * p.2.2)

/-- On the tube domain the quantity under the square root of `ballTube` is positive. -/
theorem one_sub_sq_sub_sq_pos_of_mem_tubeDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2 := by
  have h : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
  norm_num at h
  linarith

/-- The scale of the tube in the ball is positive. -/
theorem ballScale_pos (t : ℝ) : 0 < ballScale t :=
  lt_of_lt_of_le (by norm_num) (one_eighth_le_ballScale t)

/-- The tube in the ball is smooth on its domain. -/
theorem contDiffOn_ballTube : ContDiffOn ℝ ∞ ballTube tubeDomain := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ballScale p.1 := contDiff_ballScale.comp h1
  have hr : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2)) tubeDomain :=
    ((contDiff_const.sub (h2.pow 2)).sub (h3.pow 2)).contDiffOn.sqrt
      fun p hp => (one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp).ne'
  exact (h1.contDiffOn.mul hr).prodMk ((hB.mul h2).contDiffOn.prodMk (hB.mul h3).contDiffOn)

/-- Two points with the same image under `ballTube` cannot have `|p.1| < |q.1|`. -/
theorem abs_fst_le_of_ballTube_eq {p q : ℝ × ℝ × ℝ} (hq : q ∈ tubeDomain)
    (h : ballTube p = ballTube q) (hpq : |p.1| ≤ |q.1|) : |q.1| ≤ |p.1| := by
  have hwq := one_sub_sq_sub_sq_pos_of_mem_tubeDomain hq
  have hBp := ballScale_pos p.1
  have hev : ∀ t : ℝ, ballScale |t| = ballScale t := fun t => by
    rcases abs_choice t with h | h <;> rw [h]
    exact ballScale_neg t
  have hB : ballScale p.1 ≤ ballScale q.1 := by
    rw [← hev p.1, ← hev q.1]
    exact monotoneOn_ballScale (mem_Ici.2 (abs_nonneg p.1)) (mem_Ici.2 (abs_nonneg q.1)) hpq
  have h1 : p.1 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) =
      q.1 * Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) := congrArg Prod.fst h
  have h2 : ballScale p.1 * p.2.1 = ballScale q.1 * q.2.1 := congrArg (fun x => x.2.1) h
  have h3 : ballScale p.1 * p.2.2 = ballScale q.1 * q.2.2 := congrArg (fun x => x.2.2) h
  -- the second point is at least as close to the axis
  have hρ : q.2.1 ^ 2 + q.2.2 ^ 2 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by
    have e : ballScale p.1 ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) =
        ballScale q.1 ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) := by
      calc ballScale p.1 ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2)
          = (ballScale p.1 * p.2.1) ^ 2 + (ballScale p.1 * p.2.2) ^ 2 := by ring
        _ = (ballScale q.1 * q.2.1) ^ 2 + (ballScale q.1 * q.2.2) ^ 2 := by rw [h2, h3]
        _ = ballScale q.1 ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) := by ring
    have hsq : ballScale p.1 ^ 2 ≤ ballScale q.1 ^ 2 := pow_le_pow_left₀ hBp.le hB 2
    have hle : ballScale p.1 ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) ≤
        ballScale p.1 ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
      rw [e]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    exact le_of_mul_le_mul_left hle (by positivity)
  have hw : Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) ≤ Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have habs : |p.1| * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) =
      |q.1| * Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) := by
    have h' := congrArg abs h1
    rwa [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)] at h'
  have hle : |q.1| * Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) ≤
      |p.1| * Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) := by
    rw [← habs]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  exact le_of_mul_le_mul_right hle (Real.sqrt_pos.2 hwq)

/-- The tube in the ball is injective on its domain. -/
theorem injOn_ballTube : InjOn ballTube tubeDomain := by
  intro p hp q hq h
  have habs : |p.1| = |q.1| := by
    rcases le_total |p.1| |q.1| with hpq | hpq
    · exact le_antisymm hpq (abs_fst_le_of_ballTube_eq hq h hpq)
    · exact le_antisymm (abs_fst_le_of_ballTube_eq hp h.symm hpq) hpq
  have hev : ∀ t : ℝ, ballScale |t| = ballScale t := fun t => by
    rcases abs_choice t with h | h <;> rw [h]
    exact ballScale_neg t
  have hB : ballScale q.1 = ballScale p.1 := by
    rw [← hev p.1, ← hev q.1, habs]
  have hBp := ballScale_pos p.1
  have h1 : p.1 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) =
      q.1 * Real.sqrt (1 - q.2.1 ^ 2 - q.2.2 ^ 2) := congrArg Prod.fst h
  have h2 : ballScale p.1 * p.2.1 = ballScale q.1 * q.2.1 := congrArg (fun x => x.2.1) h
  have h3 : ballScale p.1 * p.2.2 = ballScale q.1 * q.2.2 := congrArg (fun x => x.2.2) h
  rw [hB] at h2 h3
  have ha : p.2.1 = q.2.1 := mul_left_cancel₀ hBp.ne' h2
  have hb : p.2.2 = q.2.2 := mul_left_cancel₀ hBp.ne' h3
  rw [← ha, ← hb] at h1
  have ht : p.1 = q.1 :=
    mul_right_cancel₀ (Real.sqrt_pos.2 (one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp)).ne' h1
  exact Prod.ext ht (Prod.ext ha hb)

/-- The tube in the ball lies in the open unit ball. -/
theorem ballTube_mem_ball {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (ballTube p).1 ^ 2 + (ballTube p).2.1 ^ 2 + (ballTube p).2.2 ^ 2 < 1 := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp
  have ht : p.1 ^ 2 < 1 := by
    have h := abs_lt.1 hp.1
    nlinarith
  have key : (ballTube p).1 ^ 2 + (ballTube p).2.1 ^ 2 + (ballTube p).2.2 ^ 2 =
      p.1 ^ 2 * (1 - p.2.1 ^ 2 - p.2.2 ^ 2) + ballScale p.1 ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
    simp only [ballTube]
    rw [mul_pow, Real.sq_sqrt hw.le]
    ring
  rw [key]
  rcases le_total (1 / 4) |p.1| with h | h
  · -- the radial part: the norm is `|t|`
    rw [ballScale_of_le_abs h, sq_abs]
    have e : p.1 ^ 2 * (1 - p.2.1 ^ 2 - p.2.2 ^ 2) + p.1 ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) =
        p.1 ^ 2 := by ring
    rw [e]
    exact ht
  · -- the middle part: both `|t|` and the scale are at most `1/4`
    have hB := ballScale_le_of_abs_le h
    have hB0 := (ballScale_pos p.1).le
    have hB2 : ballScale p.1 ^ 2 ≤ 1 / 16 := by nlinarith
    have ht2 : p.1 ^ 2 ≤ 1 / 16 := by
      have h' := abs_le.1 h
      nlinarith
    have hρ : 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ht2 hw.le, mul_le_mul_of_nonneg_right hB2 hρ]

/-- The tube in the ball is the identity on the first axis. -/
theorem ballTube_axis (t : ℝ) : ballTube (t, 0, 0) = (t, 0, 0) := by
  simp [ballTube]

/-- Near its positive end, the tube in the ball is radial. -/
theorem ballTube_of_ge {p : ℝ × ℝ × ℝ} (h : 1 / 4 ≤ p.1) :
    ballTube p = p.1 • (Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), p.2.1, p.2.2) := by
  have h0 : 0 ≤ p.1 := by linarith
  have hB : ballScale p.1 = p.1 := by
    rw [ballScale_of_le_abs (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
  simp only [ballTube, hB, Prod.smul_mk, smul_eq_mul]

/-- Near its negative end, the tube in the ball is radial. -/
theorem ballTube_of_le {p : ℝ × ℝ × ℝ} (h : p.1 ≤ -1 / 4) :
    ballTube p = (-p.1) • (-Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), p.2.1, p.2.2) := by
  have h0 : p.1 ≤ 0 := by linarith
  have hB : ballScale p.1 = -p.1 := by
    rw [ballScale_of_le_abs (by rw [abs_of_nonpos h0]; linarith), abs_of_nonpos h0]
  simp only [ballTube, hB, Prod.smul_mk, smul_eq_mul, neg_mul_neg]

/-- The tube in the ball is differentiable at the points `(t, a, b)` with `a² + b² < 1`. -/
theorem differentiableAt_ballTube {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2) :
    DifferentiableAt ℝ ballTube p := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.1) p := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.2) p :=
    differentiableAt_snd.comp p differentiableAt_snd
  have hB : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => ballScale p.1) p :=
    (contDiff_ballScale.differentiable (by simp)).differentiableAt.comp p h1
  have hr : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2)) p :=
    (((differentiableAt_const 1).sub (h2.pow 2)).sub (h3.pow 2)).sqrt hp.ne'
  exact (h1.mul hr).prodMk ((hB.mul h2).prodMk (hB.mul h3))

/-- The derivative of `ballTube` along a vector is its derivative along the line. -/
theorem fderiv_ballTube_eq_of_hasDerivAt {p v d : ℝ × ℝ × ℝ}
    (hp : 0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2)
    (h : HasDerivAt (fun s : ℝ => ballTube (p + s • v)) d 0) : fderiv ℝ ballTube p v = d := by
  have hf : HasFDerivAt ballTube (fderiv ℝ ballTube p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (differentiableAt_ballTube hp).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hc : HasDerivAt (ballTube ∘ fun s : ℝ => p + s • v) (fderiv ℝ ballTube p v) 0 :=
    hf.comp_hasDerivAt (0 : ℝ) hl
  exact hc.unique h

/-- The derivative of the tube in the ball in the direction of the axis. -/
theorem fderiv_ballTube_one {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2) :
    fderiv ℝ ballTube p (1, 0, 0) =
      (Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), deriv ballScale p.1 * p.2.1,
        deriv ballScale p.1 * p.2.2) := by
  refine fderiv_ballTube_eq_of_hasDerivAt hp ?_
  have hB : HasDerivAt (fun s : ℝ => ballScale (p.1 + s)) (deriv ballScale p.1) 0 := by
    have h : HasDerivAt ballScale (deriv ballScale (p.1 + 0)) (p.1 + 0) :=
      (contDiff_ballScale.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa using h.comp_const_add p.1 0
  have h1 : HasDerivAt (fun s : ℝ => (p.1 + s) * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2))
      (Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.1).mul_const
      (Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2))
  have h := h1.prodMk ((hB.mul_const p.2.1).prodMk (hB.mul_const p.2.2))
  convert h using 1
  funext s
  simp [ballTube]

/-- The derivative of the tube in the ball in the first direction across the tube. -/
theorem fderiv_ballTube_two {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2) :
    fderiv ℝ ballTube p (0, 1, 0) =
      (-(p.1 * p.2.1) / Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), ballScale p.1, 0) := by
  refine fderiv_ballTube_eq_of_hasDerivAt hp ?_
  have hw : Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have ha : HasDerivAt (fun s : ℝ => p.2.1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.2.1
  have hq : HasDerivAt (fun s : ℝ => 1 - (p.2.1 + s) ^ 2 - p.2.2 ^ 2) (-(2 * p.2.1)) 0 := by
    have h := ((ha.pow 2).const_sub 1).sub_const (p.2.2 ^ 2)
    simpa using h
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 - (p.2.1 + s) ^ 2 - p.2.2 ^ 2))
      (-(2 * p.2.1) / (2 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2))) 0 := by
    have h := hq.sqrt (by simpa using hp.ne')
    simpa using h
  have h := (hr.const_mul p.1).prodMk
    ((ha.const_mul (ballScale p.1)).prodMk (hasDerivAt_const (0 : ℝ) (ballScale p.1 * p.2.2)))
  convert h using 1
  · funext s
    simp [ballTube]
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show -(p.1 * p.2.1) / Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) =
        p.1 * (-(2 * p.2.1) / (2 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2)))
      field_simp
    · show ballScale p.1 = ballScale p.1 * 1
      ring

/-- The derivative of the tube in the ball in the second direction across the tube. -/
theorem fderiv_ballTube_three {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2) :
    fderiv ℝ ballTube p (0, 0, 1) =
      (-(p.1 * p.2.2) / Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), 0, ballScale p.1) := by
  refine fderiv_ballTube_eq_of_hasDerivAt hp ?_
  have hw : Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hb : HasDerivAt (fun s : ℝ => p.2.2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.2.2
  have hq : HasDerivAt (fun s : ℝ => 1 - p.2.1 ^ 2 - (p.2.2 + s) ^ 2) (-(2 * p.2.2)) 0 := by
    have h := (hb.pow 2).const_sub (1 - p.2.1 ^ 2)
    simpa using h
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 - p.2.1 ^ 2 - (p.2.2 + s) ^ 2))
      (-(2 * p.2.2) / (2 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2))) 0 := by
    have h := hq.sqrt (by simpa using hp.ne')
    simpa using h
  have h := (hr.const_mul p.1).prodMk
    ((hasDerivAt_const (0 : ℝ) (ballScale p.1 * p.2.1)).prodMk (hb.const_mul (ballScale p.1)))
  convert h using 1
  · funext s
    simp [ballTube]
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show -(p.1 * p.2.2) / Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) =
        p.1 * (-(2 * p.2.2) / (2 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2)))
      field_simp
    · show ballScale p.1 = ballScale p.1 * 1
      ring

/-- On the first axis, the derivative of the tube in the ball fixes the first vector. -/
theorem fderiv_ballTube_axis_one (t : ℝ) : fderiv ℝ ballTube (t, 0, 0) (1, 0, 0) = (1, 0, 0) := by
  rw [fderiv_ballTube_one (by norm_num)]
  simp

/-- On the first axis, the derivative of the tube in the ball scales the second vector. -/
theorem fderiv_ballTube_axis_two (t : ℝ) :
    fderiv ℝ ballTube (t, 0, 0) (0, 1, 0) = (0, ballScale t, 0) := by
  rw [fderiv_ballTube_two (by norm_num)]
  simp

/-- The tube in the ball has positive Jacobian on its domain. -/
theorem det3_fderiv_ballTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ ballTube p (1, 0, 0)) (fderiv ℝ ballTube p (0, 1, 0))
      (fderiv ℝ ballTube p (0, 0, 1)) := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp
  rw [fderiv_ballTube_one hw, fderiv_ballTube_two hw, fderiv_ballTube_three hw]
  have hw0 : 0 < Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) := Real.sqrt_pos.2 hw
  have hB := ballScale_pos p.1
  have hd := mul_deriv_ballScale_nonneg p.1
  have key : det3 (Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), deriv ballScale p.1 * p.2.1,
        deriv ballScale p.1 * p.2.2)
      (-(p.1 * p.2.1) / Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), ballScale p.1, 0)
      (-(p.1 * p.2.2) / Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), 0, ballScale p.1) =
      Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) * ballScale p.1 ^ 2 +
        p.1 * deriv ballScale p.1 * ballScale p.1 * (p.2.1 ^ 2 + p.2.2 ^ 2) /
          Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) := by
    unfold det3
    field_simp
    ring
  rw [key]
  have h1 : 0 < Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) * ballScale p.1 ^ 2 := by positivity
  have h2 : 0 ≤ p.1 * deriv ballScale p.1 * ballScale p.1 * (p.2.1 ^ 2 + p.2.2 ^ 2) /
      Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hd hB.le) (by positivity)) hw0.le
  linarith

/-! ### The chart of the tube -/

/-- The image of the tube in the cube. -/
def tubeNhd : Set (ℝ × ℝ × ℝ) :=
  cubeTube '' tubeDomain

/-- The chart of the tube: the tube of the cube onto the tube of the ball. -/
def tubeChart (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ballTube (Function.invFunOn cubeTube tubeDomain q)

/-- On the tube, the chosen inverse of the cube tube undoes the cube tube. -/
theorem invFunOn_cubeTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    Function.invFunOn cubeTube tubeDomain (cubeTube p) = p :=
  injOn_cubeTube.leftInvOn_invFunOn hp

/-- The chart of the tube carries the tube in the cube to the tube in the ball. -/
theorem tubeChart_cubeTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    tubeChart (cubeTube p) = ballTube p := by
  rw [tubeChart, invFunOn_cubeTube hp]

/-- The derivative of the cube tube at a point of the tube domain, as a linear equivalence. -/
def cubeTubeEquiv {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ cubeTube p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (injective_of_det3_pos _ (det3_fderiv_cubeTube_pos hp))).toContinuousLinearEquiv

/-- The linear equivalence `cubeTubeEquiv` is the derivative of the cube tube. -/
theorem coe_cubeTubeEquiv {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (cubeTubeEquiv hp : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ cubeTube p :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The cube tube is strictly differentiable on the tube domain, with invertible derivative. -/
theorem hasStrictFDerivAt_cubeTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    HasStrictFDerivAt cubeTube (cubeTubeEquiv hp : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := by
  rw [coe_cubeTubeEquiv hp]
  exact contDiff_cubeTube.contDiffAt.hasStrictFDerivAt (by simp)

/-- The image of the tube in the cube is open. -/
theorem isOpen_tubeNhd : IsOpen tubeNhd := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← (hasStrictFDerivAt_cubeTube hp).map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (isOpen_tubeDomain.mem_nhds hp)

/-- The chosen inverse of the cube tube is smooth at every point of the tube. -/
theorem contDiffAt_invFunOn_cubeTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContDiffAt ℝ ∞ (Function.invFunOn cubeTube tubeDomain) (cubeTube p) := by
  have hs := hasStrictFDerivAt_cubeTube hp
  have hg : ContDiffAt ℝ ∞ (hs.localInverse cubeTube (cubeTubeEquiv hp) p) (cubeTube p) :=
    contDiff_cubeTube.contDiffAt.to_localInverse hs.hasFDerivAt (by simp)
  have hmem : ∀ᶠ q in 𝓝 (cubeTube p), hs.localInverse cubeTube (cubeTubeEquiv hp) p q ∈
      tubeDomain := by
    have hc := hs.localInverse_continuousAt
    have hpt : hs.localInverse cubeTube (cubeTubeEquiv hp) p (cubeTube p) = p :=
      hs.localInverse_apply_image
    exact hc (by rw [hpt]; exact isOpen_tubeDomain.mem_nhds hp)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hmem, hs.eventually_right_inverse] with q hq hq'
  conv_lhs => rw [← hq']
  exact invFunOn_cubeTube hq

/-- The chart of the tube is smooth at every point of the tube. -/
theorem contDiffAt_tubeChart {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContDiffAt ℝ ∞ tubeChart (cubeTube p) := by
  have hb : ContDiffAt ℝ ∞ ballTube (Function.invFunOn cubeTube tubeDomain (cubeTube p)) := by
    rw [invFunOn_cubeTube hp]
    exact contDiffOn_ballTube.contDiffAt (isOpen_tubeDomain.mem_nhds hp)
  exact hb.comp (cubeTube p) (contDiffAt_invFunOn_cubeTube hp)

/-- The chart of the tube is smooth. -/
theorem contDiffOn_tubeChart : ContDiffOn ℝ ∞ tubeChart tubeNhd := by
  rintro _ ⟨p, hp, rfl⟩
  exact (contDiffAt_tubeChart hp).contDiffWithinAt

/-- The chart of the tube is injective. -/
theorem injOn_tubeChart : InjOn tubeChart tubeNhd := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
  rw [tubeChart_cubeTube hp, tubeChart_cubeTube hp'] at h
  rw [injOn_ballTube hp hp' h]

/-- The chart of the tube takes its values in the open unit ball. -/
theorem tubeChart_mem_ball {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    (tubeChart q).1 ^ 2 + (tubeChart q).2.1 ^ 2 + (tubeChart q).2.2 ^ 2 < 1 := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [tubeChart_cubeTube hp]
  exact ballTube_mem_ball hp

/-- The chain rule along the tube. -/
theorem fderiv_tubeChart_comp {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ tubeChart (cubeTube p) (fderiv ℝ cubeTube p v) = fderiv ℝ ballTube p v := by
  have hcomp : fderiv ℝ (tubeChart ∘ cubeTube) p =
      (fderiv ℝ tubeChart (cubeTube p)).comp (fderiv ℝ cubeTube p) :=
    fderiv_comp p ((contDiffAt_tubeChart hp).differentiableAt (by simp))
      (contDiff_cubeTube.contDiffAt.differentiableAt (by simp))
  have heq : tubeChart ∘ cubeTube =ᶠ[𝓝 p] ballTube := by
    filter_upwards [isOpen_tubeDomain.mem_nhds hp] with p' hp'
    exact tubeChart_cubeTube hp'
  rw [← heq.fderiv_eq, hcomp]
  rfl

/-- The determinant of three vectors of space with respect to the standard basis is `det3`. -/
theorem det_spaceCoord_eq_det3 (v : Fin 3 → ℝ × ℝ × ℝ) :
    (Module.Basis.ofEquivFun spaceCoord).det v = det3 (v 0) (v 1) (v 2) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, spaceCoord,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, det3, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The vectors of the standard basis of space. -/
theorem ofEquivFun_spaceCoord_apply :
    (Module.Basis.ofEquivFun spaceCoord) 0 = (1, 0, 0) ∧
      (Module.Basis.ofEquivFun spaceCoord) 1 = (0, 1, 0) ∧
      (Module.Basis.ofEquivFun spaceCoord) 2 = (0, 0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Module.Basis.coe_ofEquivFun, spaceCoord]

/-- The derivative of the chart of the tube has positive determinant. -/
theorem det3_fderiv_tubeChart_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ tubeChart (cubeTube p) (1, 0, 0))
      (fderiv ℝ tubeChart (cubeTube p) (0, 1, 0)) (fderiv ℝ tubeChart (cubeTube p) (0, 0, 1)) := by
  have h := det3_map (fderiv ℝ tubeChart (cubeTube p)) (fderiv ℝ cubeTube p (1, 0, 0))
    (fderiv ℝ cubeTube p (0, 1, 0)) (fderiv ℝ cubeTube p (0, 0, 1))
  rw [fderiv_tubeChart_comp hp, fderiv_tubeChart_comp hp, fderiv_tubeChart_comp hp] at h
  have hb := det3_fderiv_ballTube_pos hp
  rw [h] at hb
  exact (mul_pos_iff_of_pos_right (det3_fderiv_cubeTube_pos hp)).1 hb

/-- The chart of the tube preserves the orientation of space. -/
theorem preservesAt_tubeChart {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) tubeChart q := by
  obtain ⟨p, hp, rfl⟩ := hq
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) tubeChart (cubeTube p)
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ tubeChart (cubeTube p) ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ tubeChart (cubeTube p) ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at h
  refine lt_of_lt_of_eq (det3_fderiv_tubeChart_pos hp) ?_
  exact h.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun.symm)

end CGP.UnitBall
