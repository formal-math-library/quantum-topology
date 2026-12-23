/-
A strand that turns once around the last strand of a closed braid shrinks to a ring around it.
-/
import Canon.Lemmas.BareCurves.Tube.RingRoom
import Canon.Lemmas.Braid.MeridianStrand.Dip
import Canon.Lemmas.Homfly.Satellite.CableTube
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.Oval

/-!
# The shrinking strand

The last strand of a closed braid dips at the angle `0` through the tilted circle of a new strand.
This circle shrinks, without meeting another strand, to a ring in the tube around the last strand.

## Main definitions

* `BareCurves.shrinkX`, `BareCurves.shrinkZ`: the coordinates of the shrinking circle.

## Main results

* `BareCurves.isTubularFamily_cableTube`: the tubes around the strands of a closed braid.
* `BareCurves.fderiv_cableTube_ring`: the differential of the tube along the ring.
* `BareCurves.oval_ne_strand`: the shrinking circle never meets another strand.
-/

noncomputable section

namespace BareCurves

open Homfly hiding thickening
open AnnulusLoop Braid Function Homfly.Annulus Manifold Set SkeinCount
open Braid.ClosedBraid Braid.MeridianStrand
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ}

/-- The tubes around the squashed strands of a loop follow the vertical field. -/
theorem isTubularFamily_cableTube {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hc : IsConfLoop π r z) {f : Fin m → Fin n} {K : Knot.FramedLink R3 m}
    (hK : ∀ c t, K.toFun c t = cyl (squashPos r z (f c) (minimalPeriod π (f c) * t))
      (minimalPeriod π (f c) * t)) (hK' : K.IsBlackboard) {ε : ℝ} (hε : 0 < ε)
    (hE : IsEmbeddingFamily (fun _ => region) univ
      fun c => cableTube (minimalPeriod π (f c)) (squashPos r z (f c)) ε) :
    IsTubularFamily K fun c => cableTube (minimalPeriod π (f c)) (squashPos r z (f c)) ε := by
  refine ⟨hE, fun c t => ⟨?_, ε, 0, hε, ?_⟩⟩
  all_goals have hper := squashPos_add_period hc (f c)
  all_goals beta_reduce
  · rw [cableTube_cyl hper (by norm_num), hK]
    simp
  · rw [fderiv_cableTube_vertical (contDiff_squashPos hc (f c)) hper (by norm_num), zero_smul,
      add_zero, zero_pow two_ne_zero, add_zero, div_one, hK']
    congr 1
    ext j
    fin_cases j <;> simp [vertical]

/-- The differential of a tube at the angle `0`, where its strand runs horizontally around the
axis. -/
theorem fderiv_cableTube_ring {P : ℝ → ℝ × ℝ} {ε : ℝ} (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ φ, P (φ + (1 : ℕ) * (2 * Real.pi)) = P φ) (h0 : deriv P 0 = 0) {r : ℝ} (hr : 0 < r)
    (h a b : ℝ) : fderiv ℝ (cableTube 1 P ε) (cyl (r, h) 0) !₂[0, a, b] =
      !₂[0, a / r * ((P 0).1 + ε * (r - 3 / 2)), b * (ε / (1 + h ^ 2))] := by
  have hG := ((contDiffAt_cableTube (ε := ε) hPs hP (p := cyl (r, h) 0)
    (by rw [axisDist_cyl hr.le]; exact hr)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasDerivAt (fun s => cyl (r, h) s) !₂[0, r, 0] 0 := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [cyl]
    exacts [by simpa using (Real.hasDerivAt_cos 0).const_mul r,
      by simpa using (Real.hasDerivAt_sin 0).const_mul r, hasDerivAt_const _ _]
  have hP0 : HasDerivAt P 0 0 := h0 ▸ (hPs.differentiable (by simp) 0).hasDerivAt
  have hP1 : HasDerivAt (fun s => (P s).1 + ε * (r - 3 / 2)) 0 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP0).add_const _
  have hP2 : HasDerivAt (fun s => (P s).2) 0 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP0
  have hQ : HasDerivAt (fun s => cyl ((P s).1 + ε * (r - 3 / 2), (P s).2 + ε * Real.arctan h) s)
      !₂[0, (P 0).1 + ε * (r - 3 / 2), 0] 0 := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [cyl]
    exacts [by simpa using hP1.fun_mul (Real.hasDerivAt_cos 0),
      by simpa using hP1.fun_mul (Real.hasDerivAt_sin 0), hP2]
  have h1 := (hG.comp_hasDerivAt (0 : ℝ) hc).unique (hQ.congr_of_eventuallyEq
    (.of_forall fun s => by
      have := cableTube_cyl (ε := ε) hP hr h s
      simpa using this))
  have h2 := fderiv_cableTube_vertical (ε := ε) hPs hP hr h 0
  have e : (!₂[0, a, b] : R3) = (a / r) • !₂[0, r, 0] + b • vertical := by
    ext i
    fin_cases i <;> simp [vertical, hr.ne']
  rw [e, map_add, map_smul, map_smul, h1, h2]
  ext i
  fin_cases i <;> simp [vertical]

/-- The first coordinate of the new strand, shrunk by the share `s` to the ring. -/
def shrinkX (R ε s x : ℝ) : ℝ :=
  (1 - s) * (7 / 4 * x) + s * (5 / 3 + ε / 2 * unitSlope (R * x))

/-- The last coordinate of the new strand, shrunk by the share `s` to the ring. -/
def shrinkZ (R ε s y : ℝ) : ℝ :=
  (1 - s) * y + s * (ε * Real.arctan (R * y))

section Shrink

variable {R ε s : ℝ} (hR : 0 < R) (hε : 0 < ε) (hs : s ∈ Icc (0 : ℝ) 1)
include hR hε hs

/-- The first coordinate grows. -/
theorem deriv_shrinkX_pos (x : ℝ) : 0 < deriv (shrinkX R ε s) x := by
  have h : HasDerivAt (fun x : ℝ => R * x) R x := by simpa using (hasDerivAt_id' x).const_mul R
  have hd : HasDerivAt (shrinkX R ε s) ((1 - s) * (7 / 4) +
      s * (ε / 2 * ((1 + (R * x) ^ 2)⁻¹ * (√(1 + (R * x) ^ 2))⁻¹ * R))) x := by
    have h1 := ((hasDerivAt_id' x).const_mul (7 / 4 : ℝ)).const_mul (1 - s)
    have h2 := ((((hasDerivAt_unitSlope _).comp x h).const_mul (ε / 2)).const_add
      (5 / 3 : ℝ)).const_mul s
    exact (h1.fun_add h2).congr_deriv (by ring)
  rw [hd.deriv]
  rcases hs.2.lt_or_eq with h1 | h1
  · have := hs.1
    have : 0 < (1 - s) * (7 / 4) := by linarith
    positivity
  · subst h1
    have : 0 < ε / 2 * ((1 + (R * x) ^ 2)⁻¹ * (√(1 + (R * x) ^ 2))⁻¹ * R) := by positivity
    linarith

/-- The last coordinate grows. -/
theorem deriv_shrinkZ_pos (y : ℝ) : 0 < deriv (shrinkZ R ε s) y := by
  have h : HasDerivAt (fun x : ℝ => R * x) R y := by simpa using (hasDerivAt_id' y).const_mul R
  have hd : HasDerivAt (shrinkZ R ε s) ((1 - s) + s * (ε * (1 / (1 + (R * y) ^ 2) * R))) y := by
    have h1 := (hasDerivAt_id' y).const_mul (1 - s)
    have h2 := (((Real.hasDerivAt_arctan _).comp y h).const_mul ε).const_mul s
    exact (h1.fun_add h2).congr_deriv (by ring)
  rw [hd.deriv]
  rcases hs.2.lt_or_eq with h1 | h1
  · have := hs.1
    have : 0 < 1 - s := by linarith
    positivity
  · subst h1
    have : 0 < ε * (1 / (1 + (R * y) ^ 2) * R) := by positivity
    linarith

variable (hε1 : ε ≤ 1 / 6) (u : List (Fin (n + 1 - 1) × Bool))
  (hlast : strandPerm u (Fin.last n) = Fin.last n)
include hε1 hlast

/-- **The shrinking strand** never meets another strand. -/
theorem oval_ne_strand (a : Fin (n + 1)) (θ t : ℝ) :
    Knot.oval (shrinkX R ε s) (shrinkZ R ε s) ((1 - s) * (7 / 4)) t ≠
      cyl (squashPos (radius u) (height u true) a.castSucc θ) θ := by
  intro h
  have hx := congrArg (fun x : R3 => x 0) h
  have hy := congrArg (fun x : R3 => x 1) h
  have hz := congrArg (fun x : R3 => x 2) h
  simp only [cyl_apply_zero, cyl_apply_one, cyl_apply_two, squashPos] at hx hy hz
  simp [Knot.oval] at hx hy hz
  have hpos : 0 < radius u a.castSucc θ := radiusAt_pos u _ _
  set Q := squash (radius u a.castSucc θ) with hQ
  have hU : ∀ x, |unitSlope x| ≤ 1 := fun x => by
    rw [← sq_le_one_iff_abs_le_one, unitSlope_sq]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hQ3 : Q ≤ squash 3 := by
    have e : Q = (1 - s) * (7 / 4) * (Real.cos t * Real.cos θ + Real.sin t * Real.sin θ) +
        s * ((5 / 3 + ε / 2 * unitSlope (R * Real.cos t)) * Real.cos θ) := by
      rw [shrinkX] at hx
      linear_combination (-Q) * Real.cos_sq_add_sin_sq θ - Real.cos θ * hx - Real.sin θ * hy
    have e1 : Real.cos t * Real.cos θ + Real.sin t * Real.sin θ ≤ 1 := by
      rw [← Real.cos_sub]; exact Real.cos_le_one _
    have e2 : (5 / 3 + ε / 2 * unitSlope (R * Real.cos t)) * Real.cos θ ≤ 7 / 4 := by
      obtain ⟨a1, a2⟩ := abs_le.1 (hU (R * Real.cos t))
      have a3 : 0 ≤ 5 / 3 + ε / 2 * unitSlope (R * Real.cos t) := by nlinarith
      have a4 : 5 / 3 + ε / 2 * unitSlope (R * Real.cos t) ≤ 7 / 4 := by nlinarith
      exact (mul_le_of_le_one_right a3 (Real.cos_le_one θ)).trans a4
    have := mul_le_mul_of_nonneg_left e1 (by linarith [hs.2] : (0 : ℝ) ≤ (1 - s) * (7 / 4))
    have := mul_le_mul_of_nonneg_left e2 hs.1
    norm_num [squash]
    linarith
  have hR3 : radius u a.castSucc θ ≤ 3 := by
    by_contra hlt
    exact absurd hQ3 (squash_lt_squash (by norm_num) (not_le.1 hlt)).not_ge
  have hRe := radius_castSucc u hlast a θ
  have hr := one_le_oldRadius u a (θ + centre u)
  obtain rfl : a = Fin.last n := by
    by_contra ha
    rw [if_neg ha] at hRe
    linarith
  rw [if_pos rfl] at hRe
  have hb : bump (halfWidth u) θ ≠ 0 := fun hb => by rw [hb] at hRe; linarith
  obtain ⟨hr1, hz0⟩ := oldRadius_last_of_bump u hlast (θ := θ + centre u) (by simpa using hb)
  rw [height_castSucc, hz0] at hz
  have hsin : Real.sin t = 0 := by
    have h0 : shrinkZ R ε s 0 = 0 := by simp [shrinkZ]
    exact (strictMono_of_deriv_pos (deriv_shrinkZ_pos hR hε hs)).injective
      ((neg_eq_zero.1 hz).trans h0.symm)
  have hQ0 : Q ≠ 0 := (zero_lt_one.trans (one_lt_squash hpos)).ne'
  have hθ : Real.sin θ = 0 := by simpa [hsin, hQ0] using hy.symm
  have hS : 0 < ε / 2 * unitSlope R := mul_pos (by linarith) (div_pos hR (by positivity))
  have hS' : unitSlope (-R) = -unitSlope R := by simp [unitSlope, neg_div]
  rcases Real.sin_eq_zero_iff_cos_eq.1 hθ with hc | hc
  · rw [bump_of_cos_eq_one (halfWidth_pos u) (halfWidth_le_pi u) hc, hr1] at hRe
    rw [hc, mul_one, hQ, hRe] at hx
    norm_num [squash] at hx
    rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with ht | ht <;> rw [ht, shrinkX] at hx
    all_goals have hsS := mul_nonneg hs.1 hS.le
    · rw [mul_one, mul_one] at hx
      obtain rfl : s = 1 := le_antisymm hs.2 (by nlinarith)
      linarith
    · rw [mul_neg_one, mul_neg_one, hS', mul_neg] at hx
      obtain rfl : s = 1 := le_antisymm hs.2 (by nlinarith)
      linarith
  · exact hb (bump_of_cos_eq_neg_one hc)

end Shrink

end BareCurves
