/-
The lines at the root of a node, straightened in three passes across the layers.
-/
import Canon.Lemmas.Clasper.RootedSlab.RootLoop
import Canon.Lemmas.Clasper.RootedSlab.RootRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The lines at the root across the layers

The surgery on the edge at a node carries the lines through the hole of the far end, once bent,
to parallels of the core at slot `0`.  When that ring has the height of the wave of the layers,
the parallels cross the layers in three short arcs.  An isotopy supported near these arcs, away
from the cores and bands at the slots `1` and `2`, turns them into vertical segments.

## Main definitions and results

* `Clasper.RootedSlab.windowRegion`, `capRegion`: where the straightening happens and where it
  leaves the lines.
* `Clasper.RootedSlab.rootPass`, `rootTime`: the feet of the segments and the parameters.
* `Clasper.RootedSlab.exists_rootLines`: the straightening.
-/

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one monotone_step
  hasDerivAt_step deriv_step_nonneg)

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-! ### The height along the ring -/

/-- The height on the wave of a point of the ring where `circleSine` is `u`. -/
def passHeight (u : ℝ) : ℝ := u / 4 + 4 * (2 * step (-(1 / 10)) (1 / 10) u - 1)

/-- The value of `circleSine` at which the wave has a given height. -/
def passInverse : ℝ → ℝ := invFun passHeight

/-- The height on the wave increases at rate at least `1/4`. -/
theorem hasDerivAt_passHeight (u : ℝ) :
    HasDerivAt passHeight (1 / 4 + 8 * deriv (step (-(1 / 10)) (1 / 10)) u) u := by
  have h := ((hasDerivAt_id' u).div_const 4).add
    ((((hasDerivAt_step (-(1 / 10)) (1 / 10) u).const_mul 2).sub_const 1).const_mul 4)
  exact h.congr_deriv (by ring)

/-- The height on the wave has positive derivative. -/
theorem deriv_passHeight_pos (u : ℝ) : 0 < deriv passHeight u := by
  rw [(hasDerivAt_passHeight u).deriv]
  linarith [deriv_step_nonneg (show (-(1 / 10) : ℝ) < 1 / 10 by norm_num) u]

/-- The height on the wave is smooth. -/
theorem contDiff_passHeight : ContDiff ℝ ∞ passHeight :=
  (contDiff_id.div_const 4).add
    (contDiff_const.mul ((contDiff_const.mul (contDiff_step _ _)).sub contDiff_const))

/-- The height on the wave has a smooth inverse. -/
theorem passInverse_spec :
    ContDiff ℝ ∞ passInverse ∧ (∀ h, passHeight (passInverse h) = h) ∧
      ∀ u, passInverse (passHeight u) = u := by
  have htop := SmoothReparam.tendsto_atTop_of_eq_affine (φ := passHeight) (b := 1 / 10)
    (α := 1 / 4) (β := 4) (by norm_num) fun t ht => by
      rw [passHeight, step_of_ge (by norm_num) ht]
      ring
  have hbot := SmoothReparam.tendsto_atBot_of_eq_affine (φ := passHeight) (a := -(1 / 10))
    (α := 1 / 4) (β := -4) (by norm_num) fun t ht => by
      rw [passHeight, step_of_le (by norm_num) ht]
      ring
  set e := SmoothReparam.homeomorph passHeight contDiff_passHeight deriv_passHeight_pos htop hbot
  have hinj : Injective passHeight := (strictMono_of_deriv_pos deriv_passHeight_pos).injective
  have heq : passInverse = e.symm := funext fun h => by
    obtain ⟨u, rfl⟩ : ∃ u, passHeight u = h := ⟨e.symm h, e.apply_symm_apply h⟩
    rw [passInverse, leftInverse_invFun hinj u]
    exact (e.symm_apply_apply u).symm
  refine ⟨heq ▸ SmoothReparam.contDiff_homeomorph_symm contDiff_passHeight deriv_passHeight_pos
    htop hbot, fun h => ?_, leftInverse_invFun hinj⟩
  rw [heq]
  exact e.apply_symm_apply h

/-- Heights less than `4` are taken where the sine is less than `1/10`. -/
theorem abs_lt_of_passHeight {u : ℝ} (h : |passHeight u| < 4) : |u| < 1 / 10 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [abs_lt]
  constructor
  · by_contra hc
    rw [passHeight, step_of_le (by norm_num) (not_lt.1 hc)] at h1
    linarith
  · by_contra hc
    rw [passHeight, step_of_ge (by norm_num) (not_lt.1 hc)] at h2
    linarith

/-! ### The three passes -/

/-- The sign of a pass: `-1` for the middle one. -/
def passSign (k : Fin 3) : ℝ := if k = 1 then -1 else 1

/-- The angle of a pass where the sine is `u`. -/
def passAngle (k : Fin 3) (u : ℝ) : ℝ :=
  ((k : ℕ) + 2 : ℝ) * Real.pi / 3 - passSign k * (Real.arcsin u / 3)

/-- The point of the plane at the angle `t` on the parallel of the loop numbered `X`. -/
def loopArc (X t : ℝ) : ℂ :=
  1 + ((2 + loopRadius X / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

/-- The foot of the vertical segment of a pass. -/
def rootPass (k : Fin 3) (X : ℝ) : ℂ := loopArc X (((k : ℕ) + 2 : ℝ) * Real.pi / 3)

/-- The point of the line numbered `X` which goes to the height `r` of a pass. -/
def rootTime (k : Fin 3) (X r : ℝ) : ℝ :=
  -(loopRadius X * Real.sin (passAngle k (passInverse r))) / 100

/-- The arcsine of a number at most `1/5` in absolute value. -/
theorem abs_arcsin_le {u b : ℝ} (hu : |u| ≤ b) (hb : b ≤ 1) :
    |Real.arcsin u| ≤ Real.pi / 2 * b := by
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hπ := Real.pi_pos
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ b → Real.arcsin v ≤ Real.pi / 2 * b := fun v h0 h1 => by
    have h := Real.mul_le_sin (Real.arcsin_nonneg.2 h0) (Real.arcsin_le_pi_div_two v)
    rw [Real.sin_arcsin (by linarith) (by linarith)] at h
    have h' := mul_le_mul_of_nonneg_left h hπ.le
    field_simp at h'
    nlinarith
  rw [abs_le]
  rcases le_total 0 u with h0 | h0
  · exact ⟨by nlinarith [Real.arcsin_nonneg.2 h0, abs_nonneg u], key u h0 u2⟩
  · have := key (-u) (by linarith) (by linarith)
    rw [Real.arcsin_neg] at this
    exact ⟨by linarith, by nlinarith [Real.arcsin_nonpos.2 h0, abs_nonneg u]⟩

/-- The sign of a pass squares to one. -/
theorem abs_passSign (k : Fin 3) : |passSign k| = 1 := by
  unfold passSign
  split_ifs <;> simp

/-- A pass stays within `1/18` of the angle of its foot. -/
theorem abs_passAngle_sub {u : ℝ} (hu : |u| ≤ 1 / 10) (k : Fin 3) :
    |passAngle k u - ((k : ℕ) + 2 : ℝ) * Real.pi / 3| ≤ 1 / 18 := by
  rw [passAngle, sub_sub_cancel_left, abs_neg, abs_mul, abs_passSign, one_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [abs_arcsin_le hu (by norm_num), Real.pi_lt_d4]

/-- A pass is within `π/3 + 1/18` of the far side of the ring. -/
theorem abs_passAngle_sub_pi {u : ℝ} (hu : |u| ≤ 1 / 10) (k : Fin 3) :
    |passAngle k u - Real.pi| ≤ Real.pi / 3 + 1 / 18 := by
  have h := abs_le.1 (abs_passAngle_sub hu k)
  have hπ := Real.pi_pos
  have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

/-- Near the far side of the ring the cosine is at most `-39/100`. -/
theorem cos_le_of_near_pi {t : ℝ} (ht : |t - Real.pi| ≤ Real.pi / 3 + 1 / 18) :
    Real.cos t ≤ -(39 / 100) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := t - Real.pi)
  rw [Real.cos_sub_pi] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h2
  nlinarith [Real.pi_lt_d4, Real.pi_pos]

/-- The sine of three times the angle of a pass. -/
theorem sin_three_passAngle {u : ℝ} (hu : |u| ≤ 1) (k : Fin 3) :
    Real.sin (3 * passAngle k u) = -u := by
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have ha := Real.sin_arcsin u1 u2
  have e : 3 * passAngle k u = ((k : ℕ) + 2 : ℕ) * Real.pi - passSign k * Real.arcsin u := by
    rw [passAngle]
    push_cast
    ring
  rw [e, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  fin_cases k <;> norm_num [passSign, Real.sin_neg, ha]

/-- Where the sine of three times an angle is small and its cosine at most `1/3`, the angle is on
one of the passes. -/
theorem exists_pass {t : ℝ} (h1 : -Real.pi < t) (h2 : t ≤ Real.pi)
    (hs : |Real.sin (3 * t)| < 1 / 10) (hc : Real.cos t ≤ 1 / 3) :
    ∃ k : Fin 3, Real.cos t = Real.cos (passAngle k (-Real.sin (3 * t))) ∧
      Real.sin t = Real.sin (passAngle k (-Real.sin (3 * t))) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  set n : ℤ := ⌊3 * t / Real.pi + 1 / 2⌋ with hn
  have f1 := mul_le_mul_of_nonneg_right (Int.floor_le (3 * t / Real.pi + 1 / 2)) hπ.le
  have f2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (3 * t / Real.pi + 1 / 2)) hπ
  rw [add_mul, div_mul_cancel₀ _ hπ.ne', ← hn] at f1 f2
  set e : ℝ := 3 * t - n * Real.pi with he
  have hsin : Real.sin (3 * t) = (-1) ^ n * Real.sin e := by
    rw [show 3 * t = e + n * Real.pi by rw [he]; ring, Real.sin_add_int_mul_pi]
  have he' : e = Real.arcsin (Real.sin e) :=
    (Real.arcsin_sin (by linarith) (by linarith)).symm
  have hse : |Real.sin e| < 1 / 10 := by
    rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at hs
    exact hs
  have heb : |e| ≤ Real.pi / 20 := by
    rw [he']
    linarith [abs_arcsin_le hse.le (by norm_num)]
  obtain ⟨e1, e2⟩ := abs_le.1 heb
  have hn1 : -3 ≤ n := by
    by_contra hcon
    have : (n : ℝ) ≤ -4 := by exact_mod_cast (show n ≤ -4 by omega)
    nlinarith
  have hn2 : n ≤ 3 := by
    by_contra hcon
    have : (4 : ℝ) ≤ n := by exact_mod_cast (show (4 : ℤ) ≤ n by omega)
    nlinarith
  have hmid : |t| ≤ Real.pi / 3 + 1 / 18 → False := fun ht => by
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h3
    nlinarith
  interval_cases n
  · refine ⟨1, ?_⟩
    have e3 : passAngle 1 (-Real.sin (3 * t)) = t + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hsin]
      norm_num [passAngle, passSign, ← he']
      push_cast at he
      linarith
    rw [e3, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · refine ⟨2, ?_⟩
    have e3 : passAngle 2 (-Real.sin (3 * t)) = t + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hsin]
      norm_num [passAngle, passSign, Real.arcsin_neg, ← he', (by decide : (2 : Fin 3) ≠ 1)]
      push_cast at he
      linarith
    rw [e3, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · exact (hmid (by rw [abs_le]; constructor <;> push_cast at he <;> linarith)).elim
  · exact (hmid (by rw [abs_le]; constructor <;> push_cast at he <;> linarith)).elim
  · exact (hmid (by rw [abs_le]; constructor <;> push_cast at he <;> linarith)).elim
  · refine ⟨0, ?_⟩
    have e3 : passAngle 0 (-Real.sin (3 * t)) = t := by
      rw [hsin]
      norm_num [passAngle, passSign, Real.arcsin_neg, ← he', (by decide : (2 : Fin 3) ≠ 1)]
      push_cast at he
      linarith
    rw [e3]
    exact ⟨rfl, rfl⟩
  · refine ⟨1, ?_⟩
    have e3 : passAngle 1 (-Real.sin (3 * t)) = t := by
      rw [hsin]
      norm_num [passAngle, passSign, ← he']
      push_cast at he
      linarith
    rw [e3]
    exact ⟨rfl, rfl⟩

/-! ### The loops on the ring -/

/-- The left half of a loop is a half circle. -/
theorem loopPoint_arc {X t : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2))
    (ht : |t - Real.pi| ≤ Real.pi / 3 + 1 / 18) :
    loopPoint X (loopRadius X * Real.sin t) =
      ((loopRadius X : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  obtain ⟨r1, r2⟩ := loopRadius_bounds (X := X) ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hc := cos_le_of_near_pi ht
  have hsc := Real.sin_sq_add_cos_sq t
  have hs : Real.sin t ^ 2 ≤ (39 / 40) ^ 2 := by nlinarith
  set r := loopRadius X with hr
  have hy : (r * Real.sin t) ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := by
    rw [mul_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (by linarith) r2 2) hs (sq_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hb : loopBlend X (r * Real.sin t) = 1 := by
    rw [loopBlend, ← hr, mul_pow, mul_comm, mul_div_assoc, div_self (by positivity), mul_one,
      step_of_le (by norm_num) hs, sub_zero]
  have ho : loopOpen (r * Real.sin t) = 1 := by
    rw [loopOpen, step_of_le (by norm_num) (hy.trans (by norm_num)), sub_zero]
  have hroot : √(r ^ 2 - (r * Real.sin t) ^ 2) = r * -Real.cos t := by
    rw [show r ^ 2 - (r * Real.sin t) ^ 2 = (r * -Real.cos t) ^ 2 by
      linear_combination (-(r ^ 2)) * hsc]
    exact Real.sqrt_sq (by nlinarith)
  have hG : loopGraph X (r * Real.sin t) = 4 + r * Real.cos t := by
    rw [loopGraph, loopInner, ho, hb, ← hr, hroot]
    ring
  refine Complex.ext ?_ ?_
  · show slideRe (loopGraph X (r * Real.sin t)) (r * Real.sin t) = _
    rw [hG, slideRe, slideWeight_of_le (by linarith), slideEta_of_mem
      (by nlinarith [Real.neg_one_le_cos t]) (by nlinarith), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    ring
  · show r * Real.sin t = _
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- A point of a loop well to the left of the core lies on the half circle. -/
theorem norm_loopPoint {X y : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2))
    (h : (loopPoint X y).re ≤ -(3 / 10) * ‖loopPoint X y‖) (hne : loopPoint X y ≠ 0) :
    ‖loopPoint X y‖ = loopRadius X := by
  have hX' : X ∈ Icc (29 / 10 : ℝ) (18 / 5) := ⟨by linarith [hX.1], by linarith [hX.2]⟩
  obtain ⟨r1, r2⟩ := loopRadius_bounds hX'
  obtain ⟨i1, i2⟩ := loopInner_bounds hX' y
  obtain ⟨o, o'⟩ := loopOpen_mem y
  set r := loopRadius X with hr
  have hneg : slideRe (loopGraph X y) y < 0 := lt_of_le_of_lt h (by
    have := norm_pos_iff.2 hne
    linarith)
  have hG0 : 3 ≤ loopGraph X y := by unfold loopGraph; nlinarith [hX.1, hX.2]
  have hy : y ^ 2 < 81 / 40000 := by
    by_contra hc
    rw [slideRe_of_sq_ge _ (not_lt.1 hc)] at hneg
    linarith
  have ho : loopOpen y = 1 := by
    rw [loopOpen, step_of_le (by norm_num) (by linarith), sub_zero]
  have hG : loopGraph X y = loopInner X y := by rw [loopGraph, ho]; ring
  have hlow : loopInner X y < 21 / 5 := by
    by_contra hc
    have h1 := slideEta_strongMono (21 / 5) (loopInner X y) (not_lt.1 hc)
    rw [slideEta_of_mem (X := 21 / 5) (by norm_num) le_rfl] at h1
    rw [hG, slideRe] at hneg
    nlinarith [slideWeight_nonneg y, slideWeight_le_one y]
  have hb : loopBlend X y ≠ 0 := fun hb => by
    rw [loopInner, hb] at hlow
    linarith [hX.1]
  have hyr := abs_lt.1 (abs_lt_of_loopBlend (by linarith) hb)
  have hy2 : y ^ 2 ≤ r ^ 2 := by nlinarith
  set s := √(r ^ 2 - y ^ 2) with hs
  have hs2 : s ^ 2 = r ^ 2 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hre : (loopPoint X y).re = loopInner X y - 4 := by
    show slideRe (loopGraph X y) y = _
    rw [hG, slideRe, slideWeight_of_le (by nlinarith), slideEta_of_mem (by linarith) hlow.le]
    ring
  have hnorm : ‖loopPoint X y‖ ^ 2 = (loopPoint X y).re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show _ * _ + y * y = _
    ring
  by_cases hb1 : loopBlend X y = 1
  · have hre' : (loopPoint X y).re = -s := by
      rw [hre, loopInner, hb1, ← hr, ← hs]
      ring
    rw [hre'] at hnorm
    exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 (by linarith)
  · exfalso
    have hbig : (39 / 40 : ℝ) ^ 2 * r ^ 2 < y ^ 2 := by
      by_contra hc
      refine hb1 ?_
      rw [loopBlend, ← hr, step_of_le (by norm_num), sub_zero]
      rw [div_le_iff₀ (by positivity)]
      exact not_lt.1 hc
    obtain ⟨b, b'⟩ := loopBlend_mem X y
    have hge : -s ≤ (loopPoint X y).re := by
      rw [hre, loopInner, ← hr, ← hs]
      nlinarith [mul_nonneg (sub_nonneg.2 b')
        (show 0 ≤ 22 / 5 + (X - 3) / 10 - (4 - s) by linarith [hX.1])]
    have h5 : 3 / 10 * ‖loopPoint X y‖ ≤ s := by linarith
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    rw [hs2, mul_pow] at h6
    nlinarith [sq_nonneg (loopPoint X y).re]

/-- A point of the ring next to the core has the sine of its angle. -/
theorem circleSine_stdTube (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    circleSine (stdTube (t, (ρ : ℂ))).2 = -Real.sin (3 * t) := by
  have hR : 0 < 2 + ρ / 20 := by linarith
  have e : (stdTube (t, (ρ : ℂ))).2 - 1 =
      ((2 + ρ / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    simp [stdTube]
  have e3 : Complex.exp ((t : ℂ) * Complex.I) ^ 3 =
      Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [circleSine, e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR.le, mul_pow, ← Complex.ofReal_pow, e3, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  field_simp

/-- The height of a point of the ring next to the core. -/
theorem stdTube_ofReal (t ρ : ℝ) :
    stdTube (t, (ρ : ℂ)) =
      (-(Real.sin (3 * t) / 4),
        1 + ((2 + ρ / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  simp [stdTube]

/-! ### The straightening -/

/-- Where the straightening happens: next to the ring of slot `0`, on its far side, at the
heights of the layers, away from the other two cores. -/
def windowRegion : Set (ℝ × ℂ) :=
  {p | |p.1| < 4 ∧ 39 / 20 < ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ < 41 / 20 ∧ (p.2 - 1).re < -(1 / 2) ∧
    |circleSine p.2| < 2 / 5}

/-- Where the straightened lines are to the left of `33/20`: next to the ring of slot `0`, below
the layers only where `circleSine` is less than `2/5`, above them only where it is more than
`-2/5`. -/
def capRegion : Set (ℝ × ℂ) :=
  {p | 39 / 20 ≤ ‖p.2 - 1‖ ∧ ‖p.2 - 1‖ ≤ 103 / 50 ∧ |p.1| ≤ 17 / 4 ∧
    (p.1 < -(7 / 2) → circleSine p.2 < 2 / 5) ∧ (7 / 2 < p.1 → -(2 / 5) < circleSine p.2)}

/-- The straightening keeps away from the circles and bands of the slots `1` and `2`. -/
theorem notMem_windowRegion {k : Fin 3} (hk : k ≠ 0) {p : ℝ × ℂ}
    (h : ringAt k p.2 ≠ 0 ∨ slotCoord k p.2 ∈ band) : p ∉ windowRegion := by
  rintro ⟨-, w1, w2, -, w4⟩
  have h0 : ringAt 0 p.2 = 1 := by
    have e1 := pow_le_pow_left₀ (by norm_num) w1.le 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) w2.le 2
    rw [Complex.sq_norm] at e1 e2
    rw [ringAt, ringWeight, conj_slotDir_mul_cancel, slotCoord_zero,
      step_of_ge (by norm_num) (le_trans (by norm_num) e1),
      step_of_le (by norm_num) (e2.trans (by norm_num))]
    norm_num
  have hne : ringAt 0 p.2 ≠ 0 := by rw [h0]; exact one_ne_zero
  obtain ⟨s1, s2⟩ := abs_lt.1 w4
  rcases h with h | h
  · fin_cases k
    · exact hk rfl
    · linarith [circleSine_ge hne h]
    · linarith [circleSine_le hne h]
  · exact hne (ringAt_eq_zero_of_bandAt hk.symm (by rw [bandAt_eq_one h]; exact one_ne_zero))

/-- The cut-off of the straightening in the plane, with the sign of its turn. -/
def turnCut (ζ : ℂ) : ℝ :=
  step ((1955 / 1000) ^ 2) ((199 / 100) ^ 2) (Complex.normSq (ζ - 1)) *
    (1 - step ((201 / 100) ^ 2) ((2045 / 1000) ^ 2) (Complex.normSq (ζ - 1))) *
    (1 - step ((16 / 100) ^ 2) ((35 / 100) ^ 2) (circleSine ζ ^ 2)) *
    (1 - step (-(7 / 10)) (-(3 / 5)) (ζ - 1).re) *
    (if -(3 / 2) < (ζ - 1).re then 1 else -1)

/-- The angle by which the straightening turns about the axis of the ring. -/
def turnAngle (p : ℝ × ℂ) : ℝ :=
  step (-(39 / 10)) (-(37 / 10)) p.1 * (1 - step (37 / 10) (39 / 10) p.1) *
    (Real.arcsin (passInverse p.1) / 3) * turnCut p.2

/-- The support of the straightening in the plane. -/
def turnSupport : Set ℂ :=
  {ζ | 1955 / 1000 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 2045 / 1000 ∧ (ζ - 1).re ≤ -(3 / 5) ∧
    |circleSine ζ| ≤ 35 / 100}

/-- The support of the straightening in the plane is compact. -/
theorem isCompact_turnSupport : IsCompact turnSupport := by
  have hn : Continuous fun ζ : ℂ => ‖ζ - 1‖ := (continuous_id.sub continuous_const).norm
  set S₀ : Set ℂ :=
    {ζ | 1955 / 1000 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ ≤ 2045 / 1000 ∧ (ζ - 1).re ≤ -(3 / 5)}
  have h0 : IsClosed S₀ := (isClosed_le continuous_const hn).inter
    ((isClosed_le hn continuous_const).inter (isClosed_le (Complex.continuous_re.comp
      (continuous_id.sub continuous_const)) continuous_const))
  have hc : ContinuousOn (fun ζ => |circleSine ζ|) S₀ := fun ζ hζ =>
    ((contDiffAt_circleSine fun h => by
      obtain ⟨h1, -⟩ := hζ
      rw [h, sub_self, norm_zero] at h1
      norm_num at h1).continuousAt.abs).continuousWithinAt
  have he : turnSupport = S₀ ∩ (fun ζ => |circleSine ζ|) ⁻¹' Iic (35 / 100) :=
    Set.ext fun ζ => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
  refine Metric.isCompact_of_isClosed_isBounded
    (he ▸ hc.preimage_isClosed_of_isClosed h0 isClosed_Iic)
    ((Metric.isBounded_closedBall (x := (1 : ℂ)) (r := 3)).subset fun ζ hζ => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith [hζ.2.1]

/-- The cut-off vanishes outside its support. -/
theorem turnCut_of_notMem {ζ : ℂ} (h : ζ ∉ turnSupport) : turnCut ζ = 0 := by
  by_contra hne
  refine h ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    refine hne ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (not_le.1 hc).le 2
    rw [Complex.sq_norm] at h2
    rw [turnCut, step_of_le (by norm_num) h2]
    ring
  · by_contra hc
    refine hne ?_
    have h2 := pow_le_pow_left₀ (by norm_num) (not_le.1 hc).le 2
    rw [Complex.sq_norm] at h2
    rw [turnCut, step_of_ge (a := (201 / 100 : ℝ) ^ 2) (by norm_num) h2]
    ring
  · by_contra hc
    refine hne ?_
    rw [turnCut, step_of_ge (a := -(7 / 10 : ℝ)) (by norm_num) (not_le.1 hc).le]
    ring
  · by_contra hc
    refine hne ?_
    have h2 := pow_le_pow_left₀ (by norm_num) (not_le.1 hc).le 2
    rw [sq_abs] at h2
    rw [turnCut, step_of_ge (a := (16 / 100 : ℝ) ^ 2) (by norm_num) h2]
    ring

/-- Where the two signs of the turn meet the cut-off is zero. -/
theorem notMem_turnSupport_of_re {ζ : ℂ} (h : (ζ - 1).re = -(3 / 2)) : ζ ∉ turnSupport := by
  rintro ⟨h1, h2, -, h4⟩
  set a := (ζ - 1).re
  set b := (ζ - 1).im
  have e : ((ζ - 1) ^ 3).im = b * (3 * a ^ 2 - b ^ 2) := by
    simp only [a, b, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  have hn : ‖ζ - 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have n1 := pow_le_pow_left₀ (by norm_num) h1 2
  have n2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have n3 : ‖ζ - 1‖ ^ 3 ≤ 9 := (pow_le_pow_left₀ (norm_nonneg _) h2 3).trans (by norm_num)
  rw [hn, h] at n1 n2
  have hb : (6 / 5 : ℝ) ≤ |b| := by
    by_contra hc
    have := pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hc).le 2
    rw [sq_abs] at this
    linarith
  rw [circleSine, e, abs_div, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3),
    div_le_iff₀ (pow_pos (by linarith) 3), h,
    abs_of_nonneg (show (0 : ℝ) ≤ 3 * (-(3 / 2)) ^ 2 - b ^ 2 by linarith)] at h4
  nlinarith [mul_le_mul hb (show (4 : ℝ) ≤ 3 * (-(3 / 2)) ^ 2 - b ^ 2 by linarith) (by norm_num)
    (abs_nonneg b)]

/-- The cut-off of the straightening in the plane is smooth. -/
theorem contDiff_turnCut : ContDiff ℝ ∞ turnCut := by
  refine contDiff_iff_contDiffAt.2 fun ζ => ?_
  by_cases hz : ζ ∈ turnSupport
  · have hne : (ζ - 1).re ≠ -(3 / 2) := fun h => notMem_turnSupport_of_re h hz
    have h1 : ζ ≠ 1 := fun h => by
      obtain ⟨h1, -⟩ := hz
      rw [h, sub_self, norm_zero] at h1
      norm_num at h1
    have hd : ContDiff ℝ ∞ fun ζ : ℂ => ζ - 1 := contDiff_id.sub contDiff_const
    have hre : ContDiff ℝ ∞ fun ζ : ℂ => (ζ - 1).re := Complex.reCLM.contDiff.comp hd
    have hq : ContDiff ℝ ∞ fun ζ : ℂ => Complex.normSq (ζ - 1) := by
      simp only [Complex.normSq_apply]
      exact (hre.mul hre).add
        ((Complex.imCLM.contDiff.comp hd).mul (Complex.imCLM.contDiff.comp hd))
    have hs : ContDiffAt ℝ ∞ (fun z : ℂ => if -(3 / 2) < (z - 1).re then (1 : ℝ) else -1) ζ := by
      rcases lt_or_gt_of_ne hne with h | h
      · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hre.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with z hz
        exact if_neg (not_lt.2 (le_of_lt hz))
      · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hre.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with z hz
        exact if_pos hz
    exact (((((contDiff_step _ _).comp hq).mul (contDiff_const.sub
      ((contDiff_step _ _).comp hq))).contDiffAt.mul (contDiffAt_const.sub
        ((contDiff_step _ _).contDiffAt.comp ζ ((contDiffAt_circleSine h1).pow 2)))).mul
          (contDiff_const.sub ((contDiff_step _ _).comp hre)).contDiffAt).mul hs
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isCompact_turnSupport.isClosed.isOpen_compl.mem_nhds hz] with z hz
    exact turnCut_of_notMem hz

/-- The angle of the straightening is smooth. -/
theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle := by
  obtain ⟨hs, hinv, -⟩ := passInverse_spec
  have hh : ContDiff ℝ ∞ fun h : ℝ => step (-(39 / 10)) (-(37 / 10)) h *
      (1 - step (37 / 10) (39 / 10) h) * (Real.arcsin (passInverse h) / 3) := by
    refine contDiff_iff_contDiffAt.2 fun h => ?_
    by_cases hh : |h| < 4
    · have hu := abs_lt.1 (abs_lt_of_passHeight (u := passInverse h) (by rwa [hinv]))
      exact (((contDiff_step _ _).mul (contDiff_const.sub (contDiff_step _ _))).contDiffAt).mul
        (((Real.contDiffAt_arcsin (x := passInverse h) (by linarith) (by linarith)).comp h
          hs.contDiffAt).div_const 3)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show (39 / 10 : ℝ) < |h| by linarith [not_lt.1 hh])] with z hz
      rcases lt_abs.1 (show (39 / 10 : ℝ) < |z| from hz) with hz | hz
      · rw [step_of_ge (a := (37 / 10 : ℝ)) (by norm_num) hz.le]
        ring
      · rw [step_of_le (a := -(39 / 10 : ℝ)) (by norm_num) (by linarith)]
        ring
  exact (hh.comp contDiff_fst).mul (contDiff_turnCut.comp contDiff_snd)

/-- The angle vanishes outside the heights up to `39/10` over the support. -/
theorem turnAngle_of_notMem {p : ℝ × ℂ}
    (h : p ∉ Icc (-(39 / 10) : ℝ) (39 / 10) ×ˢ turnSupport) : turnAngle p = 0 := by
  rw [mem_prod, not_and_or] at h
  rcases h with h | h
  · rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [turnAngle, step_of_le (a := -(39 / 10 : ℝ)) (by norm_num) h.le]
      ring
    · rw [turnAngle, step_of_ge (a := (37 / 10 : ℝ)) (by norm_num) h.le]
      ring
  · rw [turnAngle, turnCut_of_notMem h, mul_zero]

/-- Points of the parallels on the way of a pass have the full angle of the pass. -/
theorem turnAngle_track {X u l : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) (hu : |u| ≤ 1 / 10)
    (hh : |passHeight u| ≤ 18 / 5) (hl : l ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    turnAngle (passHeight u, loopArc X (passAngle k u + l * (passSign k * (Real.arcsin u / 3)))) =
      passSign k * (Real.arcsin u / 3) := by
  obtain ⟨-, -, hinv⟩ := passInverse_spec
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  set t := passAngle k u + l * (passSign k * (Real.arcsin u / 3)) with ht
  obtain ⟨r1, r2⟩ := loopRadius_bounds (X := X) ⟨by linarith [hX.1], by linarith [hX.2]⟩
  set R := 2 + loopRadius X / 20 with hRdef
  have hR : 2 ≤ R ∧ R ≤ 201 / 100 := ⟨by linarith, by linarith⟩
  have hz : loopArc X t - 1 = (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    simp [loopArc, hRdef]
  have hn : Complex.normSq (loopArc X t - 1) = R ^ 2 := by
    rw [← Complex.sq_norm, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hre : (loopArc X t - 1).re = R * Real.cos t := by
    rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have ha := abs_arcsin_le hu (by norm_num)
  have hπ4 := Real.pi_lt_d4
  have hd : |t - ((k : ℕ) + 2 : ℝ) * Real.pi / 3| ≤ Real.pi / 60 := by
    have e : t - ((k : ℕ) + 2 : ℝ) * Real.pi / 3 =
        -((1 - l) * (passSign k * (Real.arcsin u / 3))) := by
      rw [ht, passAngle]
      ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_passSign, one_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (by linarith [hl.2] : 0 ≤ 1 - l)]
    refine (mul_le_of_le_one_left (by positivity) (by linarith [hl.1])).trans ?_
    linarith
  obtain ⟨c1, c2⟩ := abs_le.1 ((Real.abs_cos_sub_cos_le t _).trans hd)
  have hsine : circleSine (loopArc X t) ^ 2 ≤ (16 / 100) ^ 2 := by
    have e : loopArc X t = (stdTube (t, ((loopRadius X : ℝ) : ℂ))).2 := by
      rw [stdTube_ofReal]
      rfl
    rw [e, circleSine_stdTube t (by linarith), neg_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have e3 : 3 * t = 3 * (t - ((k : ℕ) + 2 : ℝ) * Real.pi / 3) +
        (((k : ℕ) + 2 : ℕ) : ℤ) * Real.pi := by
      push_cast
      ring
    rw [e3, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hcut : turnCut (loopArc X t) = passSign k := by
    rw [turnCut, hn, step_of_ge (by norm_num) (by nlinarith),
      step_of_le (by norm_num) (by nlinarith),
      step_of_le (by norm_num) hsine]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · have e : Real.cos ((((0 : Fin 3) : ℕ) + 2 : ℝ) * Real.pi / 3) = -(1 / 2) := by
        rw [show (((0 : Fin 3) : ℕ) + 2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by simp; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [e] at c1 c2
      rw [hre, step_of_le (by norm_num) (by nlinarith), if_pos (by nlinarith)]
      simp [passSign]
    · have e : Real.cos ((((1 : Fin 3) : ℕ) + 2 : ℝ) * Real.pi / 3) = -1 := by
        rw [show (((1 : Fin 3) : ℕ) + 2 : ℝ) * Real.pi / 3 = Real.pi by simp; ring, Real.cos_pi]
      rw [e] at c1 c2
      rw [hre, step_of_le (by norm_num) (by nlinarith), if_neg (by nlinarith)]
      simp [passSign]
    · have e : Real.cos ((((2 : Fin 3) : ℕ) + 2 : ℝ) * Real.pi / 3) = -(1 / 2) := by
        rw [show (((2 : Fin 3) : ℕ) + 2 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by simp; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]
      rw [e] at c1 c2
      rw [hre, step_of_le (by norm_num) (by nlinarith), if_pos (by nlinarith)]
      simp [passSign]
  rw [turnAngle, hinv, hcut, step_of_ge (by norm_num) (by linarith),
    step_of_le (by norm_num) (by linarith)]
  ring

/-- **The straightening.**  An isotopy which keeps the heights, supported where the straightening
happens, takes every pass up to the height `18/5` to the vertical segment over its foot. -/
theorem exists_straighten :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ windowRegion ∧
      (∀ t p, (ψ.toFun t p).1 = p.1) ∧
      ∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ u : ℝ, |u| ≤ 1 / 10 → |passHeight u| ≤ 18 / 5 → ∀ k : Fin 3,
        ψ.toFun 1 (passHeight u, loopArc X (passAngle k u)) = (passHeight u, rootPass k X) := by
  set D : ℝ × ℝ × ℂ → ℝ × ℂ := fun q =>
    (0, (q.2.2 - 1) * (Complex.exp (((q.1 * turnAngle q.2 : ℝ) : ℂ) * Complex.I) - 1)) with hD
  set S : Set (ℝ × ℂ) := Icc (-(39 / 10) : ℝ) (39 / 10) ×ˢ turnSupport with hS
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_turnSupport
  have hDs : ContDiff ℝ ∞ D := contDiff_const.prodMk ((contDiff_snd.snd.sub contDiff_const).mul
    (((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
      (contDiff_turnAngle.comp contDiff_snd))).mul contDiff_const).cexp.sub contDiff_const))
  have hout : ∀ c, ∀ x ∉ S, D (c, x) = 0 := fun c x hx => by
    simp [hD, turnAngle_of_notMem hx]
  -- for a small multiple of the angle the displacement is a contraction
  set F : ℝ × ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
    fun q => (fderiv ℝ D q).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) with hF
  have hfd : ∀ c x, fderiv ℝ (fun y => D (c, y)) x = F (c, x) := fun c x =>
    ((hDs.differentiable (by simp) (c, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right c x)).fderiv
  have hFc : Continuous F := (hDs.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c ∈ Icc (-δ) δ, ∀ x, ‖F (c, x)‖ ≤ 1 / 2 := by
    have hzero : ∀ x, F (0, x) = 0 := fun x => by
      rw [← hfd, show (fun y => D (0, y)) = fun _ => (0 : ℝ × ℂ) from funext fun y => by simp [hD]]
      exact fderiv_const_apply 0
    have hnhd : {q : ℝ × ℝ × ℂ | ‖F q‖ < 1 / 2} ∈ 𝓝ˢ ({(0 : ℝ)} ×ˢ S) := by
      rw [(isOpen_lt hFc.norm continuous_const).mem_nhdsSet]
      rintro ⟨c, x⟩ ⟨hc, -⟩
      obtain rfl : c = 0 := hc
      show ‖F (0, x)‖ < 1 / 2
      rw [hzero, norm_zero]
      norm_num
    obtain ⟨U, V, hU, -, hU0, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton hSc
      isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hnhd)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 (hU0 rfl)
    refine ⟨δ / 2, by linarith, fun c hc x => ?_⟩
    by_cases hx : x ∈ S
    · have hcU : c ∈ U := hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        linarith [abs_le.2 hc])
      have hlt := interior_subset (hUV (show (c, x) ∈ U ×ˢ V from ⟨hcU, hSV hx⟩))
      exact le_of_lt hlt
    · have hev : (fun y => D (c, y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hout c y hy
      rw [← hfd, hev.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hcN : ∀ t, Real.smoothTransition t / N ∈ Icc (-δ) δ := fun t => by
    have h0 := div_nonneg (Real.smoothTransition.nonneg t) hN0.le
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ hN0]
    have := (div_lt_iff₀ hδ).1 hN
    nlinarith [Real.smoothTransition.le_one t]
  obtain ⟨φ, hφS, hφ⟩ := SupportedIsotopy.exists_ofDisplacement
    (g := fun q : ℝ × ℝ × ℂ => D (Real.smoothTransition q.1 / N, q.2))
    (hDs.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).div_const _).prodMk
      contDiff_snd)) hSc
    (fun x => by simp [hD, Real.smoothTransition.zero]) (fun t x hx => hout _ x hx)
    (fun t x => (congrArg norm (hfd (Real.smoothTransition t / N) x)).trans_le
      (hsmall _ (hcN t) x))
  have hφ1 : ∀ t p, (φ.toFun t p).1 = p.1 := fun t p => by simp [hφ, hD]
  have hφsub : φ.support ⊆ windowRegion := by
    rw [hφS]
    rintro p ⟨⟨a, b⟩, c, d, e, f⟩
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  -- repeating the small turn
  have key : ∀ j : ℕ, j ≤ N → ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      ψ.support ⊆ windowRegion ∧ (∀ t p, (ψ.toFun t p).1 = p.1) ∧
      ∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ u : ℝ, |u| ≤ 1 / 10 → |passHeight u| ≤ 18 / 5 → ∀ k : Fin 3,
        ψ.toFun 1 (passHeight u, loopArc X (passAngle k u)) = (passHeight u,
          loopArc X (passAngle k u + (j / N : ℝ) * (passSign k * (Real.arcsin u / 3)))) := by
    intro j hj
    induction j with
    | zero => exact ⟨φ.reparam (s := fun _ => 0) contDiff_const rfl, by simpa using hφsub,
        fun t p => by simp [hφ1], fun X _ u _ _ k => by simp [φ.map_zero]⟩
    | succ j ih =>
      obtain ⟨ψ, hψS, hψ1, hψ⟩ := ih (by omega)
      refine ⟨ψ.trans φ, by simpa using union_subset hψS hφsub,
        fun t p => by simp [hφ1, hψ1], fun X hX u hu hh k => ?_⟩
      have hjN : (j / N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one hN0]
        exact_mod_cast (by omega : j ≤ N)⟩
      rw [SupportedIsotopy.trans_toFun, hψ X hX u hu hh k, hφ, Real.smoothTransition.one]
      simp only [hD, turnAngle_track hX hu hh hjN k]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, loopArc, add_sub_cancel_left]
      rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
  obtain ⟨ψ, hψS, hψ1, hψ⟩ := key N le_rfl
  refine ⟨ψ, hψS, hψ1, fun X hX u hu hh k => ?_⟩
  rw [hψ X hX u hu hh k, div_self hN0.ne', rootPass, passAngle]
  ring_nf

/-- **The lines at the root of a node across the layers.**  The lines numbered between `3` and
`7/2` through the hole of the far end are bent by `P`, and then, after the surgery and any motion
`g` along the vertical lines which gives the ring of slot `0` the height of the wave, straightened
by `ψ`.  In the heights up to `7/2` to the left of `33/20` they are then exactly three vertical
segments each, gone through in turn; on the far side of the ring they follow the parallel with
their radius.  All their points to the left of `33/20` lie in `capRegion`. -/
theorem exists_rootLines :
    ∃ P ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      (P.support ⊆ stdFlip false '' tubeRegion ∧ Disjoint P.support claspCores ∧
        ∀ p ∈ P.support, claspSurgery p ∈ tubeRegion ∨ 2 < (claspSurgery p).2.re) ∧
      ψ.support ⊆ windowRegion ∧ (∀ t p, (ψ.toFun t p).1 = p.1) ∧
      (∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ t : ℝ, |t - Real.pi| ≤ Real.pi / 3 + 1 / 18 →
        claspSurgery (P.toFun 1 (-(loopRadius X * Real.sin t) / 100, loopFoot X)) =
          stdTube (t, ((loopRadius X : ℝ) : ℂ))) ∧
      ∀ g : ℝ × ℂ → ℝ × ℂ, (∀ p, (g p).2 = p.2) →
        (∀ q ∈ tubeRegion, g q = (q.1 + waveHeight (1 / 10) q.2, q.2)) →
        ∀ X ∈ Icc (3 : ℝ) (7 / 2),
          (∀ h, (ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X))))).2.re ≤ 33 / 20 →
            |(ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X))))).1| ≤ 7 / 2 →
            ∃ k, (ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X))))).2 = rootPass k X ∧
              h = rootTime k X (ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X))))).1) ∧
          (∀ k r, |r| ≤ 18 / 5 →
            ψ.toFun 1 (g (claspSurgery (P.toFun 1 (rootTime k X r, loopFoot X)))) =
              (r, rootPass k X)) ∧
          ∀ h, (ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X))))).2.re ≤ 33 / 20 →
            ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X)))) ∈ capRegion := by
  obtain ⟨P, hP1, hP2, hP3, hP⟩ := exists_loopIsotopy
  obtain ⟨ψ, hψS, hψ1, hψ⟩ := exists_straighten
  obtain ⟨-, hinv, hinv'⟩ := passInverse_spec
  have hrad : ∀ X ∈ Icc (3 : ℝ) (7 / 2), 7 / 500 ≤ loopRadius X ∧ loopRadius X ≤ 21 / 1000 :=
    fun X hX => loopRadius_bounds ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hloop : ∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ y, |y| < 1 / 20 →
      claspSurgery (P.toFun 1 (-y / 100, loopFoot X)) = claspXi (0, loopPoint X y) := by
    intro X hX y hy
    have := (hP X hX (-y / 100)).1 (by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100)]; linarith)
    rw [this]
    congr 3
    ring
  have harc : ∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ t : ℝ, |t - Real.pi| ≤ Real.pi / 3 + 1 / 18 →
      claspSurgery (P.toFun 1 (-(loopRadius X * Real.sin t) / 100, loopFoot X)) =
        stdTube (t, ((loopRadius X : ℝ) : ℂ)) := by
    intro X hX t ht
    obtain ⟨r1, r2⟩ := hrad X hX
    have hy : |loopRadius X * Real.sin t| < 1 / 20 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < loopRadius X)]
      nlinarith [Real.abs_sin_le_one t]
    rw [hloop X hX _ hy, loopPoint_arc hX ht]
    have hn : ‖((loopRadius X : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = loopRadius X := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [claspXi_eq_polar (by show ‖_‖ < _; rw [hn]; linarith),
      claspPolar_mul_exp (by linarith)]
    simp
  refine ⟨P, ψ, ⟨hP1, hP2, hP3⟩, hψS, hψ1, harc, fun g hg2 hgtube X hX => ?_⟩
  obtain ⟨r1, r2⟩ := hrad X hX
  have hgarc : ∀ t (ρ : ℝ), 0 ≤ ρ → ρ ≤ 21 / 20 → g (stdTube (t, (ρ : ℂ))) =
      (passHeight (-Real.sin (3 * t)),
        1 + ((2 + ρ / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    intro t ρ hρ hρ'
    rw [hgtube _ (stdTube_mem_tubeRegion t (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ])),
      waveHeight, circleSine_stdTube t hρ, stdTube_ofReal]
    refine Prod.ext ?_ rfl
    show -(Real.sin (3 * t) / 4) + _ = passHeight _
    rw [passHeight]
    ring
  have main : ∀ h, (ψ.toFun 1 (g (claspSurgery (P.toFun 1 (h, loopFoot X))))).2.re ≤ 33 / 20 →
      ((0 : ℝ), loopPoint X (-(100 * h))) ∈ claspDom ∧ |h| < 1 / 2000 ∧
        (g (claspSurgery (P.toFun 1 (h, loopFoot X)))).2.re ≤ 33 / 20 ∧
        ‖loopPoint X (-(100 * h))‖ < 21 / 20 ∧
        g (claspSurgery (P.toFun 1 (h, loopFoot X))) =
          (passHeight (-Real.sin (3 * Complex.arg (loopPoint X (-(100 * h))))),
            1 + ((2 + ‖loopPoint X (-(100 * h))‖ / 20 : ℝ) : ℂ) *
              Complex.exp (((loopPoint X (-(100 * h))).arg : ℂ) * Complex.I)) := by
    intro h hc1
    set w := g (claspSurgery (P.toFun 1 (h, loopFoot X))) with hw
    have hw2 : w.2.re ≤ 33 / 20 := by
      by_cases hm : w ∈ ψ.support
      · have := (hψS hm).2.2.2.1
        rw [Complex.sub_re, Complex.one_re] at this
        linarith
      · rwa [ψ.fixed 1 w hm] at hc1
    have hh : |h| < 1 / 2000 := by
      by_contra hcon
      have e := congrArg Complex.re ((hg2 (claspSurgery (P.toFun 1 (h, loopFoot X)))).trans
        (congrArg Prod.snd ((hP X hX h).2 (not_lt.1 hcon))))
      rw [← hw, loopFoot, Complex.ofReal_re] at e
      linarith [hX.1, hX.2]
    set y := -(100 * h) with hy
    set J := loopPoint X y with hJ
    have hsrc := (hP X hX h).1 hh
    rw [← hy, ← hJ] at hsrc
    have hw2' : (claspXi (0, J)).2.re ≤ 33 / 20 := by rwa [hw, hsrc, hg2] at hw2
    -- the point of the line has come to the polar part of the coordinates
    have hX' : X ∈ Icc (29 / 10 : ℝ) (18 / 5) := ⟨by linarith [hX.1], by linarith [hX.2]⟩
    have hyb : |y| < 1 / 20 := by
      rw [hy, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      linarith
    obtain ⟨i1, i2⟩ := loopInner_bounds hX' y
    obtain ⟨o, o'⟩ := loopOpen_mem y
    have hd := claspXi_loop (X := loopGraph X y) (y := y)
      (by unfold loopGraph; nlinarith [hX.1, hX.2])
      (by unfold loopGraph; nlinarith [hX.1, hX.2]) hyb
    have h4 : (⟨loopGraph X y, y⟩ : ℂ) ≠ 4 := fun h4 => by
      have e1 : loopGraph X y = 4 := congrArg Complex.re h4
      have e2 : y = 0 := congrArg Complex.im h4
      rw [loopGraph, loopInner, loopOpen, loopBlend, e2,
        step_of_le (by norm_num) (by norm_num), step_of_le (by norm_num) (by norm_num),
        show loopRadius X ^ 2 - (0 : ℝ) ^ 2 = loopRadius X ^ 2 by ring,
        Real.sqrt_sq (by linarith)] at e1
      linarith
    have hdom := claspSlide_mem_claspDom (p := ((0 : ℝ), (⟨loopGraph X y, y⟩ : ℂ))) hd.1.2 h4
    have hJe : (claspSlide ((0 : ℝ), (⟨loopGraph X y, y⟩ : ℂ))).2 = J :=
      Complex.ext (by simp [claspSlide_snd_re, hJ, loopPoint]) (by simp [hJ, loopPoint])
    have hJd : ((0 : ℝ), J) ∈ claspDom := by
      rw [← hJe]
      exact hdom
    have hn : ‖J‖ < 21 / 20 := by
      by_contra hn
      have hs := mem_claspSector_of_le_norm (p := ((0 : ℝ), J)) hJd.2 (not_lt.1 hn)
      rw [claspXi_eq_bridge hs] at hw2'
      linarith [two_lt_claspBridge_snd_re hs]
    set t := Complex.arg J with ht
    have hpol : claspXi (0, J) = stdTube (t, ((‖J‖ : ℝ) : ℂ)) := by
      rw [claspXi_eq_polar hn]
      simp [claspPolar, ht]
    have hwe : w = (passHeight (-Real.sin (3 * t)),
        1 + ((2 + ‖J‖ / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      rw [hw, hsrc, hpol, hgarc t _ (norm_nonneg J) hn.le]
    exact ⟨hJd, hh, hw2, hn, hwe⟩
  refine ⟨fun h hc1 hc2 => ?_, fun k r hr => ?_, fun h hc1 => ?_⟩
  · obtain ⟨hJd, hh, hw2, hn, hwe⟩ := main h hc1
    set w := g (claspSurgery (P.toFun 1 (h, loopFoot X))) with hw
    have hw1 : |w.1| ≤ 7 / 2 := by rw [← hψ1 1 w]; exact hc2
    set y := -(100 * h) with hy
    set J := loopPoint X y with hJ
    set t := Complex.arg J with ht
    have hu : |(-Real.sin (3 * t))| < 1 / 10 := abs_lt_of_passHeight (by
      have : w.1 = passHeight (-Real.sin (3 * t)) := by rw [hwe]
      rw [← this]
      linarith)
    have hcos : Real.cos t ≤ 1 / 3 := by
      have e := congrArg (fun q : ℝ × ℂ => q.2.re) hwe
      simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re] at e
      by_contra hcon
      nlinarith [norm_nonneg J]
    obtain ⟨k, hk1, hk2⟩ := exists_pass (Complex.neg_pi_lt_arg J) (Complex.arg_le_pi J)
      (by rwa [abs_neg] at hu) hcos
    set u := -Real.sin (3 * t) with hu'
    have hcos' := cos_le_of_near_pi (abs_passAngle_sub_pi hu.le k)
    have hre : J.re = ‖J‖ * Real.cos t := by rw [Complex.norm_mul_cos_arg]
    have him : J.im = ‖J‖ * Real.sin t := by rw [Complex.norm_mul_sin_arg]
    have hr : ‖J‖ = loopRadius X := norm_loopPoint hX
      (by rw [← hJ, hre, hk1]; nlinarith [norm_nonneg J]) hJd.1
    have hexp : Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp ((passAngle k u : ℂ) * Complex.I) := Complex.ext
      (by rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hk1])
      (by rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hk2])
    have hwu : w = (passHeight u, loopArc X (passAngle k u)) := by
      rw [hwe, hr, hexp]
      rfl
    have hhu : |passHeight u| ≤ 18 / 5 := by
      have : w.1 = passHeight u := by rw [hwu]
      rw [← this]
      linarith
    have hfin : ψ.toFun 1 w = (passHeight u, rootPass k X) := by
      rw [hwu, hψ X hX u hu.le hhu k]
    refine ⟨k, by rw [hfin], ?_⟩
    rw [hfin, rootTime, hinv', ← hk2]
    have e : y = loopRadius X * Real.sin t := by
      rw [← hr, ← him]
      rfl
    rw [hy] at e
    linarith
  · have hu := abs_lt_of_passHeight (u := passInverse r) (by rw [hinv]; linarith)
    set u := passInverse r with hu'
    rw [rootTime, ← hu', harc X hX _ (abs_passAngle_sub_pi hu.le k), hgarc _ _ (by linarith)
      (by linarith), sin_three_passAngle (by linarith) k, neg_neg]
    have := hψ X hX u hu.le (by rw [hu', hinv]; exact hr) k
    rw [hu', hinv] at this
    rw [hu', hinv]
    exact this
  · obtain ⟨-, -, -, hn, hwe⟩ := main h hc1
    set w := g (claspSurgery (P.toFun 1 (h, loopFoot X)))
    by_cases hm : w ∈ ψ.support
    · obtain ⟨a, b, c, -, e⟩ := hψS (ψ.mapsTo_support 1 hm)
      obtain ⟨a1, a2⟩ := abs_lt.1 a
      obtain ⟨e1, e2⟩ := abs_lt.1 e
      exact ⟨b.le, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, fun _ => e2, fun _ => e1⟩
    · rw [ψ.fixed 1 w hm, hwe]
      set t := Complex.arg (loopPoint X (-(100 * h)))
      set ρ := ‖loopPoint X (-(100 * h))‖ with hρ
      have hρ0 : 0 ≤ ρ := norm_nonneg _
      have e : (1 : ℂ) + ((2 + ρ / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) =
          (stdTube (t, (ρ : ℂ))).2 := by
        rw [stdTube_ofReal]
      refine ⟨?_, ?_, ?_, fun hlt => ?_, fun hlt => ?_⟩ <;>
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 2 + ρ / 20)]
      · linarith
      · linarith
      · rw [passHeight, abs_le]
        constructor <;>
          linarith [step_nonneg (-(1 / 10) : ℝ) (1 / 10) (-Real.sin (3 * t)),
            step_le_one (-(1 / 10) : ℝ) (1 / 10) (-Real.sin (3 * t)), Real.neg_one_le_sin (3 * t),
            Real.sin_le_one (3 * t)]
      · rw [e, circleSine_stdTube t hρ0]
        by_contra hcon
        simp only [passHeight] at hlt
        rw [step_of_ge (by norm_num) (by linarith)] at hlt
        linarith
      · rw [e, circleSine_stdTube t hρ0]
        by_contra hcon
        simp only [passHeight] at hlt
        rw [step_of_le (by norm_num) (by linarith)] at hlt
        linarith

end Clasper.RootedSlab
