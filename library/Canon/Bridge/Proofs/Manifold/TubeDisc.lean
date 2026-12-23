/-
A smooth thickened disc spanning a knot, from a continuous one.
-/
import Canon.Bridge.Proofs.Manifold.NullDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth disc spanning a knot

A knot with tube coordinates `Ψ` bounds in the complement of a closed set `X` a continuous disc
which, past a parallel `n` of the knot, does not meet the knot again.  Then it bounds a smooth
thickened disc off `X`, and this leaves the knot in the direction `n`.  Nothing else is asked of
the continuous disc; the level to which `Canon.Smoothing.exists_nullDisc` is applied is a strip
next to the knot.

## Main results

* `Canon.Smoothing.exists_tubeDisc`: the smooth disc.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff ComplexConjugate Real

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Angles -/

/-- The point of the unit circle at the fraction `t` of a turn. -/
def turnPoint (t : ℝ) : ℂ :=
  Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)

theorem norm_turnPoint (t : ℝ) : ‖turnPoint t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem contDiff_turnPoint : ContDiff ℝ ∞ turnPoint :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

/-- Equal points of the circle come from parameters that differ by an integer. -/
theorem turnPoint_eq_iff {t t' : ℝ} : turnPoint t = turnPoint t' ↔ ∃ k : ℤ, t = t' + k := by
  rw [turnPoint, turnPoint, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg Complex.im h
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.mul_im, Complex.mul_re,
      Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
      zero_mul, add_zero, Complex.I_im, mul_one, Complex.I_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, sub_self] at h1
    have : 2 * π * t = 2 * π * (t' + k) := by linarith
    exact mul_left_cancel₀ (by positivity) this
  · subst h
    push_cast
    ring

theorem turnPoint_add (t t' : ℝ) : turnPoint (t + t') = turnPoint t * turnPoint t' := by
  rw [turnPoint, turnPoint, turnPoint, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The fraction of a turn of a complex number. -/
def turnAngle (z : ℂ) : ℝ :=
  Complex.arg z / (2 * π)

theorem turnPoint_turnAngle (z : ℂ) : turnPoint (turnAngle z) =
    Complex.exp (z.arg * Complex.I) := by
  rw [turnPoint, turnAngle, mul_div_cancel₀ _ (by positivity)]

theorem norm_smul_turnPoint_turnAngle (z : ℂ) : ‖z‖ • turnPoint (turnAngle z) = z := by
  rw [turnPoint_turnAngle, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

/-- A point of a ray has the angle of the ray, up to whole turns. -/
theorem turnAngle_smul_turnPoint {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ∃ k : ℤ, turnAngle (ρ • turnPoint t) = t + k := by
  refine turnPoint_eq_iff.1 ?_
  have h := norm_smul_turnPoint_turnAngle (ρ • turnPoint t)
  rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ.le] at h
  exact smul_right_injective ℂ hρ.ne' h

/-! ### The collar of a strip next to a knot -/

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] (Ψ : ℝ × ℂ → N) (n : ℝ → ℂ)

/-- The collar of the strip beside the parallel `n` of the knot, scaled by `c`: the point at the
angle of `z` and the offset with coordinates `c (r + 2) / 8` along `n` and `c (‖z‖ - 1) / 4`
across it. -/
def stripCollar (c : ℝ) (p : ℂ × ℝ) : N :=
  Ψ (turnAngle p.1, (⟨c * (p.2 + 2) / 8, c * (‖p.1‖ - 1) / 4⟩ : ℂ) * n (turnAngle p.1))

variable {Ψ n}

omit [TopologicalSpace N] [ChartedSpace E3 N] in
/-- Both periodic data only depend on the point of the circle. -/
theorem apply_eq_of_turnPoint_eq (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hnper : Periodic n 1) {t t' : ℝ} (h : turnPoint t = turnPoint t') (ζ : ℂ) :
    Ψ (t, ζ * n t) = Ψ (t', ζ * n t') := by
  obtain ⟨k, rfl⟩ := turnPoint_eq_iff.1 h
  have h1 : ∀ w, Periodic (fun s => Ψ (s, w)) 1 := fun w s => hper s w
  have h2 : n (t' + k) = n t' := by simpa using (hnper.int_mul k) t'
  rw [h2]
  simpa using ((h1 (ζ * n t')).int_mul k) t'

omit [TopologicalSpace N] [ChartedSpace E3 N] in
/-- The collar of a strip on a ray. -/
theorem stripCollar_smul_turnPoint (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hnper : Periodic n 1) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (t r : ℝ) :
    stripCollar Ψ n c (ρ • turnPoint t, r) =
      Ψ (t, (⟨c * (r + 2) / 8, c * (ρ - 1) / 4⟩ : ℂ) * n t) := by
  rw [stripCollar, norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ.le]
  obtain ⟨k, hk⟩ := turnAngle_smul_turnPoint hρ t
  exact apply_eq_of_turnPoint_eq hper hnper (turnPoint_eq_iff.2 ⟨k, hk⟩) _

/-- A product with a unit vector has the norm of the offset. -/
theorem norm_offset_lt {v : ℂ} (hv : ‖v‖ = 1) {x y : ℝ} {R : ℝ} (h : |x| + |y| < R) :
    ‖(⟨x, y⟩ : ℂ) * v‖ < R := by
  rw [norm_mul, hv, mul_one]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt h

/-- A twisting of the plane by a unit field is a diffeomorphism. -/
def twistDiffeomorph (hn : ContDiff ℝ ∞ n) (hn1 : ∀ t, ‖n t‖ = 1) :
    Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ where
  toFun q := (q.1, q.2 * n q.1)
  invFun q := (q.1, q.2 * conj (n q.1))
  left_inv q := by
    have h : n q.1 * conj (n q.1) = 1 := by simp [Complex.mul_conj', hn1]
    simp [mul_assoc, h]
  right_inv q := by
    have h : conj (n q.1) * n q.1 = 1 := by simp [Complex.conj_mul', hn1]
    simp [mul_assoc, h]
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.mul (hn.comp contDiff_fst))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.mul
    (Complex.conjCLE.contDiff.comp (hn.comp contDiff_fst)))).contMDiff

/-- The collar of a strip is a local diffeomorphism where its offsets lie in the tube. -/
theorem isLocalDiffeomorphAt_stripCollar
    (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p)
    (hn : ContDiff ℝ ∞ n) (hnper : Periodic n 1) (hn1 : ∀ t, ‖n t‖ = 1)
    {c : ℝ} (hc : 0 < c) {p : ℂ × ℝ} (hp : p.1 ≠ 0)
    (hsmall : |c * (p.2 + 2) / 8| + |c * (‖p.1‖ - 1) / 4| < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (stripCollar Ψ n c) p := by
  set t₀ := turnAngle p.1
  let S : Set (ℂ × ℝ) := {q | q.1 * turnPoint (-t₀) ∈ Complex.slitPlane}
  let T : Set (ℝ × ℂ) := {q | q.1 ∈ Ioo (t₀ - 1 / 2) (t₀ + 1 / 2) ∧ -(c / 4) < q.2.im}
  have hS : IsOpen S := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hT : IsOpen T := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  let lift : ℂ → ℝ := fun z => t₀ + (Complex.log (z * turnPoint (-t₀))).im / (2 * π)
  have hback : turnPoint t₀ * turnPoint (-t₀) = 1 := by
    rw [← turnPoint_add, add_neg_cancel]
    simp [turnPoint]
  have hlift : ∀ z : ℂ, z * turnPoint (-t₀) ∈ Complex.slitPlane →
      turnPoint (lift z) = turnPoint (turnAngle z) := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have h1 : lift z = t₀ + turnAngle (z * turnPoint (-t₀)) := by
      simp only [lift, turnAngle, Complex.log_im]
    refine smul_right_injective ℂ (norm_ne_zero_iff.2 hz0) ?_
    change ‖z‖ • turnPoint (lift z) = ‖z‖ • turnPoint (turnAngle z)
    rw [norm_smul_turnPoint_turnAngle, h1, turnPoint_add, mul_comm, ← smul_mul_assoc]
    have h2 := norm_smul_turnPoint_turnAngle (z * turnPoint (-t₀))
    rw [norm_mul, norm_turnPoint, mul_one] at h2
    rw [h2, mul_assoc, mul_comm (turnPoint (-t₀)), hback, mul_one]
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℂ) (ℂ × ℝ) (ℝ × ℂ) ∞ :=
    { toFun := fun q => (lift q.1, ⟨c * (q.2 + 2) / 8, c * (‖q.1‖ - 1) / 4⟩)
      invFun := fun q => ((1 + 4 * q.2.im / c) • turnPoint q.1, 8 * q.2.re / c - 2)
      source := S
      target := T
      map_source' := fun q hq => by
        refine ⟨?_, ?_⟩
        · have h1 := Complex.neg_pi_lt_log_im (q.1 * turnPoint (-t₀))
          have h2 : (Complex.log (q.1 * turnPoint (-t₀))).im < π := by
            rw [Complex.log_im]
            exact (Complex.arg_le_pi _).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hq).1
          constructor
          · change t₀ - 1 / 2 < lift q.1
            have : -(1 / 2) < (Complex.log (q.1 * turnPoint (-t₀))).im / (2 * π) := by
              rw [lt_div_iff₀ (by positivity)]; linarith
            simp only [lift]; linarith
          · change lift q.1 < t₀ + 1 / 2
            have : (Complex.log (q.1 * turnPoint (-t₀))).im / (2 * π) < 1 / 2 := by
              rw [div_lt_iff₀ (by positivity)]; linarith
            simp only [lift]; linarith
        · change -(c / 4) < c * (‖q.1‖ - 1) / 4
          have : (0 : ℝ) < ‖q.1‖ := norm_pos_iff.2 fun h => by
            have hq' : q.1 * turnPoint (-t₀) ∈ Complex.slitPlane := hq
            simp [h] at hq'
          nlinarith
      map_target' := fun q hq => by
        have hpos : 0 < 1 + 4 * q.2.im / c := by
          have := hq.2
          rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hc]
          linarith
        change (1 + 4 * q.2.im / c) • turnPoint q.1 * turnPoint (-t₀) ∈ Complex.slitPlane
        rw [smul_mul_assoc, ← turnPoint_add, Complex.mem_slitPlane_iff_arg]
        refine ⟨?_, ?_⟩
        · rw [Complex.real_smul, Complex.arg_real_mul _ hpos, turnPoint, Complex.arg_exp_mul_I,
            toIocMod_eq_self _ |>.2]
          · have := hq.1.2
            nlinarith [Real.pi_pos]
          · exact ⟨by nlinarith [hq.1.1, Real.pi_pos], by nlinarith [hq.1.2, Real.pi_pos]⟩
        · rw [smul_ne_zero_iff]
          exact ⟨hpos.ne', Complex.exp_ne_zero _⟩
      left_inv' := fun q hq => by
        refine Prod.ext ?_ ?_
        · change (1 + 4 * (c * (‖q.1‖ - 1) / 4) / c) • turnPoint (lift q.1) = q.1
          rw [hlift _ hq, show 1 + 4 * (c * (‖q.1‖ - 1) / 4) / c = ‖q.1‖ by field_simp; ring,
            norm_smul_turnPoint_turnAngle]
        · change 8 * (c * (q.2 + 2) / 8) / c - 2 = q.2
          field_simp
          ring
      right_inv' := fun q hq => by
        have hpos : 0 < 1 + 4 * q.2.im / c := by
          have := hq.2
          rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hc]
          linarith
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · change lift ((1 + 4 * q.2.im / c) • turnPoint q.1) = q.1
          simp only [lift, Complex.log_im, smul_mul_assoc, ← turnPoint_add]
          rw [Complex.real_smul, Complex.arg_real_mul _ hpos, turnPoint, Complex.arg_exp_mul_I,
            toIocMod_eq_self _ |>.2]
          · field_simp
            ring
          · exact ⟨by nlinarith [hq.1.1, Real.pi_pos], by nlinarith [hq.1.2, Real.pi_pos]⟩
        · change c * (8 * q.2.re / c - 2 + 2) / 8 = q.2.re
          field_simp
          ring
        · change c * (‖(1 + 4 * q.2.im / c) • turnPoint q.1‖ - 1) / 4 = q.2.im
          rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hpos.le]
          field_simp
          ring
      open_source := hS
      open_target := hT
      contMDiffOn_toFun := ContDiffOn.contMDiffOn fun q hq => by
        have h0 : q.1 ≠ 0 := fun h => by
          have hq' : q.1 * turnPoint (-t₀) ∈ Complex.slitPlane := hq
          simp [h] at hq'
        have hlog : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Complex.log (q.1 * turnPoint (-t₀))) q :=
          ((analyticAt_clog hq).contDiffAt.restrict_scalars ℝ).comp q
            (contDiffAt_fst.mul contDiffAt_const)
        refine ContDiffAt.contDiffWithinAt ?_
        refine (contDiffAt_const.add
          ((Complex.imCLM.contDiff.contDiffAt.comp q hlog).div_const _)).prodMk ?_
        exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
          ((((contDiffAt_const.mul (contDiffAt_snd.add contDiffAt_const)).div_const _)).prodMk
            (((contDiffAt_const.mul ((contDiffAt_fst.norm ℝ h0).sub
              contDiffAt_const)).div_const _)))
      contMDiffOn_invFun := ContDiffOn.contMDiffOn (ContDiff.contDiffOn
        (((contDiff_const.add ((contDiff_const.mul
          (Complex.imCLM.contDiff.comp contDiff_snd)).div_const _)).smul
            (contDiff_turnPoint.comp contDiff_fst)).prodMk
          (((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)).div_const _).sub
            contDiff_const))) }
  have hpS : p ∈ S := by
    change p.1 * turnPoint (-t₀) ∈ Complex.slitPlane
    rw [show p.1 * turnPoint (-t₀) = (‖p.1‖ : ℂ) by
      conv_lhs => rw [← norm_smul_turnPoint_turnAngle p.1]
      rw [smul_mul_assoc, hback, Complex.real_smul, mul_one]]
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hp)
  have hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ Φ p := ⟨Φ, hpS, fun _ _ => rfl⟩
  refine (((hΦ.comp (K := 𝓘(ℝ, ℝ × ℂ)) (P := ℝ × ℂ)
    ((twistDiffeomorph hn hn1).isLocalDiffeomorph _))).comp (K := 𝓡 3) (P := N)
      (hΨd _ ?_)).congr_of_eventuallyEq ?_
  · exact norm_offset_lt (hn1 _) hsmall
  · filter_upwards [hS.mem_nhds hpS] with q hq
    exact apply_eq_of_turnPoint_eq hper hnper (hlift _ hq).symm _

/-! ### The disc -/

/-- A disc spanning the middle parallel of a knot, extended by a segment to a parallel at the
distance `d`. -/
theorem exists_extend_parallel (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p)
    (hn : ContDiff ℝ ∞ n) (hnper : Periodic n 1) (hn1 : ∀ t, ‖n t‖ = 1)
    {G : ℂ → N} (hG : ContinuousOn G (closedBall 0 1))
    (hGrim : ∀ t, G (turnPoint t) = Ψ (t, ((1 / 2 : ℝ) : ℂ) * n t)) {d : ℝ} (hd : 0 < d)
    (hd2 : d < 1 / 2) :
    ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      (∀ t, F (turnPoint t) = Ψ (t, (d : ℂ) * n t)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (∃ w ∈ closedBall (0 : ℂ) 1, F z = G w) ∨
        ∃ t x, d ≤ x ∧ x ≤ 1 / 2 ∧ F z = Ψ (t, (x : ℂ) * n t) ∧ (x = d → ‖z‖ = 1) := by
  let g : ℂ → N := fun z => Ψ (turnAngle z, (((1 / 2 - (2 * ‖z‖ - 1) * (1 / 2 - d) : ℝ)) : ℂ) *
    n (turnAngle z))
  let F : ℂ → N := fun z => if ‖z‖ ≤ 1 / 2 then G ((2 : ℝ) • z) else g z
  have hedge : ∀ z : ℂ, ‖z‖ = 1 / 2 → G ((2 : ℝ) • z) = g z := fun z hz => by
    have h : (2 : ℝ) • z = turnPoint (turnAngle z) := by
      conv_lhs => rw [← norm_smul_turnPoint_turnAngle z, hz, smul_smul]
      norm_num
    rw [h, hGrim]
    simp [g, hz]
  have hg : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → ContinuousAt g z := fun z hz hz1 => by
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
    have hx : 0 ≤ 1 / 2 - (2 * ‖z‖ - 1) * (1 / 2 - d) := by nlinarith
    have hsmall : |(1 : ℝ) * ((8 * (1 / 2 - (2 * ‖z‖ - 1) * (1 / 2 - d)) - 2) + 2) / 8| +
        |(1 : ℝ) * (‖((‖z‖⁻¹ : ℝ) • z)‖ - 1) / 4| < 1 := by
      rw [norm_inv_norm_smul hz0]
      simp only [sub_self, mul_zero, zero_div, abs_zero, add_zero, sub_add_cancel, one_mul]
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    have hι := (isLocalDiffeomorphAt_stripCollar hper hΨd hn hnper hn1 one_pos
      (p := ((‖z‖⁻¹ : ℝ) • z, 8 * (1 / 2 - (2 * ‖z‖ - 1) * (1 / 2 - d)) - 2))
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hz0)) hz0) hsmall).contMDiffAt.continuousAt
    refine (hι.comp (f := fun y : ℂ => ((‖y‖⁻¹ : ℝ) • y,
      8 * (1 / 2 - (2 * ‖y‖ - 1) * (1 / 2 - d)) - 2)) ?_).congr ?_
    · exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hz0)).smul continuousAt_id).prodMk
        (by fun_prop)
    · filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
      have hy' : (‖y‖⁻¹ : ℝ) • y = (1 : ℝ) • turnPoint (turnAngle y) := by
        conv_lhs => rw [← norm_smul_turnPoint_turnAngle y]
        rw [norm_smul, norm_norm, norm_turnPoint, mul_one, smul_smul,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
      rw [comp_apply, hy', stripCollar_smul_turnPoint hper hnper 1 one_pos]
      simp only [g, sub_add_cancel, sub_self, mul_zero, zero_div, one_mul]
      congr 2
      rw [show 8 * (1 / 2 - (2 * ‖y‖ - 1) * (1 / 2 - d)) / 8 =
        1 / 2 - (2 * ‖y‖ - 1) * (1 / 2 - d) by ring]
      rfl
  refine ⟨F, ?_, fun t => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn F (closedBall 0 1 ∩ {z | ‖z‖ ≤ 1 / 2}) := by
      refine (hG.comp (continuous_const_smul (2 : ℝ)).continuousOn fun z hz => ?_).congr
        fun z hz => if_pos hz.2
      rw [mem_closedBall_zero_iff, norm_smul]
      have := hz.2
      norm_num at this ⊢
      linarith
    have h2 : ContinuousOn F (closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z‖}) := by
      refine ContinuousOn.congr (f := g) (fun z hz =>
        (hg z hz.2 (mem_closedBall_zero_iff.1 hz.1)).continuousWithinAt) fun z hz => ?_
      change ite _ _ _ = _
      split_ifs with h
      · exact hedge z (le_antisymm h hz.2)
      · rfl
    refine (h1.union_of_isClosed h2 (isClosed_closedBall.inter
      (isClosed_le continuous_norm continuous_const)) (isClosed_closedBall.inter
      (isClosed_le continuous_const continuous_norm))).mono fun z hz => ?_
    exact (le_total ‖z‖ (1 / 2)).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  · change ite _ _ _ = _
    rw [if_neg (by rw [norm_turnPoint]; norm_num)]
    change Ψ _ = _
    rw [norm_turnPoint, show (1 / 2 - (2 * 1 - 1) * (1 / 2 - d) : ℝ) = d by ring]
    obtain ⟨k, hk⟩ := turnAngle_smul_turnPoint one_pos t
    rw [one_smul] at hk
    exact apply_eq_of_turnPoint_eq hper hnper (turnPoint_eq_iff.2 ⟨k, hk⟩) _
  · have hz1 := mem_closedBall_zero_iff.1 hz
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · refine .inl ⟨(2 : ℝ) • z, ?_, if_pos h⟩
      rw [mem_closedBall_zero_iff, norm_smul]
      norm_num
      linarith
    · refine .inr ⟨turnAngle z, 1 / 2 - (2 * ‖z‖ - 1) * (1 / 2 - d), by nlinarith, by nlinarith,
        if_neg h.not_ge, fun he => ?_⟩
      by_contra hne
      have : ‖z‖ < 1 := hz1.lt_of_ne hne
      nlinarith

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **A smooth disc spanning a knot.**  The knot is the middle line of the tube `Ψ` and `n` is a
parallel of it.  The set `X` is closed away from the knot and lies in the tube only on the side
away from `n`.  A continuous disc `G` spans the parallel off the knot and `X`.  Then there is a
smooth thickened disc `e` which reaches the knot from the side `n`, leaves it on the other side,
and misses the knot and `X` inside the unit disc. -/
theorem exists_tubeDisc (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p)
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    (hn : ContDiff ℝ ∞ n) (hnper : Periodic n 1) (hn1 : ∀ t, ‖n t‖ = 1)
    {X : Set N} (hX : IsClosed (X ∪ range fun t => Ψ (t, 0)))
    (hXside : ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < 1 → Ψ (t, ζ * n t) ∈ X → ζ.re ≤ 0)
    {G : ℂ → N} (hG : ContinuousOn G (closedBall 0 1))
    (hGrim : ∀ t, G (turnPoint t) = Ψ (t, ((1 / 2 : ℝ) : ℂ) * n t))
    (hGX : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∉ X ∪ range fun t => Ψ (t, 0)) :
    ∃ (κ μ τ : ℝ) (e : ℂ × ℝ → N), 0 < κ ∧ κ ≤ 1 / 2 ∧ 0 < μ ∧ 0 < τ ∧ μ * τ ≤ κ ∧
      (∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e p) ∧
      InjOn e (ball 0 (4 / 3) ×ˢ Ioo (-τ) τ) ∧
      (∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ, e p ∉ X ∪ range fun t => Ψ (t, 0)) ∧
      ∀ t ρ s : ℝ, 2 / 3 ≤ ρ → ρ < 4 / 3 → s ∈ Ioo (-τ) τ →
        e (ρ • turnPoint t, s) = Ψ (t, (⟨κ * (1 - ρ), μ * s⟩ : ℂ) * n t) := by
  set Core := range fun t => Ψ (t, (0 : ℂ))
  have hΨat : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 → ContinuousAt Ψ (t, w) := fun t w hw =>
    (hΨd (t, w) hw).contMDiffAt.continuousAt
  have hprod : ∀ {t : ℝ} {ζ : ℂ}, ‖ζ * n t‖ = ‖ζ‖ := fun {t ζ} => by rw [norm_mul, hn1, mul_one]
  -- a thinner tube off the disc
  obtain ⟨c₀, hc₀, hc₀G⟩ : ∃ c₀ > 0, ∀ (t : ℝ) (w : ℂ), ‖w‖ < c₀ → ∀ z ∈ closedBall (0 : ℂ) 1,
      Ψ (t, w) ≠ G z := by
    have hGK : IsCompact (G '' closedBall 0 1) :=
      (isCompact_closedBall _ _).image_of_continuousOn hG
    have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × ℂ in 𝓝 (t, 0), Ψ q ∉ G '' closedBall 0 1 := by
      intro t _
      refine (hΨat t 0 (by simp)).eventually (hGK.isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨z, hz, hze⟩
      exact hGX z hz (.inr ⟨t, hze.symm⟩)
    have hev' : ∀ᶠ w : ℂ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t, w) ∉ G '' closedBall 0 1 :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        (continuous_swap.tendsto ((0 : ℂ), t)).eventually (hev t ht)
    obtain ⟨c₀, hc₀, h⟩ := Metric.eventually_nhds_iff.1 hev'
    refine ⟨c₀, hc₀, fun t w hw z hz he => ?_⟩
    have h1 := h (y := w) (by rwa [dist_zero_right]) (Int.fract t)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have h2 : Ψ (Int.fract t, w) = Ψ (t, w) := by
      have hp : Periodic (fun s => Ψ (s, w)) 1 := fun s => hper s w
      rw [Int.fract]
      simpa using hp.sub_int_mul_eq ⌊t⌋ (x := t)
    exact h1 (h2 ▸ ⟨z, hz, he.symm⟩)
  set c : ℝ := min (c₀ / 2) (1 / 2)
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  have hcc₀ : c < c₀ := (min_le_left _ _).trans_lt (by linarith)
  set A : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} ×ˢ Ioo (-1 : ℝ) 1
  set ι := stripCollar Ψ n c
  -- the box of the strip, and the part of the tube away from it
  set C : Set N := (fun q : ℝ × ℂ => Ψ (q.1, q.2 * n q.1)) ''
    (Icc (0 : ℝ) 1 ×ˢ {ζ : ℂ | ‖ζ‖ ≤ 3 * c / 4 ∧ ζ.re ≤ c / 4})
  have hCmem : ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ ≤ 3 * c / 4 → ζ.re ≤ c / 4 → Ψ (t, ζ * n t) ∈ C :=
    fun t ζ h1 h2 => by
      refine ⟨(Int.fract t, ζ), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h1, h2⟩, ?_⟩
      refine apply_eq_of_turnPoint_eq hper hnper (turnPoint_eq_iff.2 ⟨-⌊t⌋, ?_⟩) ζ
      rw [Int.fract]
      push_cast
      ring
  have hCc : IsCompact C := by
    refine (isCompact_Icc.prod ?_).image_of_continuousOn fun q hq => ?_
    · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (3 * c / 4))
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le Complex.continuous_re continuous_const))
        fun ζ hζ => mem_closedBall_zero_iff.2 hζ.1
    · have h1 := hΨat q.1 (q.2 * n q.1) (by rw [hprod]; linarith [hq.2.1])
      exact (h1.comp (f := fun q : ℝ × ℂ => (q.1, q.2 * n q.1))
        (continuousAt_fst.prodMk (continuousAt_snd.mul
          (hn.continuous.continuousAt.comp continuousAt_fst)))).continuousWithinAt
  have hAcoord : ∀ p ∈ A, |c * (p.2 + 2) / 8| + |c * (‖p.1‖ - 1) / 4| < c / 2 ∧
      c / 8 < c * (p.2 + 2) / 8 ∧ p.1 ≠ 0 := fun p ⟨⟨h1, h2⟩, h3, h4⟩ => by
    refine ⟨?_, by nlinarith, fun h => by rw [h, norm_zero] at h1; linarith⟩
    rw [abs_of_nonneg (show (0 : ℝ) ≤ c * (p.2 + 2) / 8 by nlinarith)]
    rcases abs_cases (c * (‖p.1‖ - 1) / 4) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] <;> nlinarith
  have hιd : ∀ p ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p := fun p hp =>
    isLocalDiffeomorphAt_stripCollar hper hΨd hn hnper hn1 hc (hAcoord p hp).2.2
      (by linarith [(hAcoord p hp).1])
  have hιi : InjOn ι A := fun p hp q hq h => by
    obtain ⟨hw, k, hk⟩ := hΨi _ _ _ _ (norm_offset_lt (hn1 _)
       ((hAcoord p hp).1.trans (by linarith)))
      (norm_offset_lt (hn1 _) ((hAcoord q hq).1.trans (by linarith))) h
    have hn' : n (turnAngle p.1) = n (turnAngle q.1) := by
      rw [hk]; simpa using (hnper.int_mul k) (turnAngle q.1)
    rw [hn'] at hw
    have hne : n (turnAngle q.1) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero)
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 (mul_right_cancel₀ hne hw)
    have h3 : ‖p.1‖ = ‖q.1‖ :=
      mul_left_cancel₀ hc.ne' (by simp only at h2; linarith)
    refine Prod.ext ?_ (mul_left_cancel₀ hc.ne' (by simp only at h1; linarith))
    rw [← norm_smul_turnPoint_turnAngle p.1, ← norm_smul_turnPoint_turnAngle q.1, h3,
      turnPoint_eq_iff.2 ⟨k, hk⟩]
  set P : Set N := ι '' A
  have hP : IsOpen P := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := hιd p hp
    have hAo : IsOpen A := (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hAo) inter_subset_left).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (hΦ hpΦ).symm⟩) ?_
    rintro _ ⟨q, ⟨hqΦ, hq⟩, rfl⟩
    exact ⟨q, hq, hΦ hqΦ⟩)
  set W : Set N := P ∪ ((X ∪ Core) ∪ C)ᶜ
  have hW : IsOpen W := hP.union (hX.union hCc.isClosed).isOpen_compl
  -- the height
  let χ : ContDiffBump (0 : ℂ) := ⟨5 * c / 8, 3 * c / 4, by linarith, by linarith⟩
  set O : Set N := Ψ '' {q : ℝ × ℂ | ‖q.2‖ < 1}
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Φ, hqΦ, hΦ⟩ := hΨd q hq
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (isOpen_lt continuous_snd.norm continuous_const))
      inter_subset_left).mem_nhds ⟨q, ⟨hqΦ, hq⟩, (hΦ hqΦ).symm⟩) ?_
    rintro _ ⟨r, ⟨hrΦ, hr⟩, rfl⟩
    exact ⟨r, hr, hΦ hrΦ⟩)
  set supp : Set N := Ψ '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (3 * c / 4))
  have hsupp : IsCompact supp := (isCompact_Icc.prod (isCompact_closedBall _ _))
      |>.image_of_continuousOn
    fun q hq => (hΨat q.1 q.2 (by linarith [mem_closedBall_zero_iff.1 hq.2])).continuousWithinAt
  classical
  let pre : N → ℝ × ℂ := fun y =>
    if hy : ∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ Ψ q = y then hy.choose else (0, 1)
  let lev : ℝ × ℂ → ℝ := fun q =>
    χ q.2 * (8 * (q.2 * conj (n q.1)).re / c - 2) + (1 - χ q.2)
  set H : N → ℝ := fun y => lev (pre y)
  have hHΨ : ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → H (Ψ q) = lev q := fun q hq => by
    have hy : ∃ r : ℝ × ℂ, ‖r.2‖ < 1 ∧ Ψ r = Ψ q := ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hy.choose_spec
    obtain ⟨hw, k, hk⟩ := hΨi hy.choose.1 q.1 hy.choose.2 q.2 h1 hq h2
    have hn' : n hy.choose.1 = n q.1 := by rw [hk]; simpa using (hnper.int_mul k) q.1
    change lev (pre (Ψ q)) = lev q
    simp only [pre, dif_pos hy, lev, hn', hw]
  have hHout : ∀ y, y ∉ supp → H y = 1 := fun y hy => by
    by_cases hq : ∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ Ψ q = y
    · obtain ⟨⟨t, w⟩, hw, rfl⟩ := hq
      rw [hHΨ _ hw]
      have h0 : χ w = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right]
        by_contra hlt
        refine hy ⟨(Int.fract t, w), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
          mem_closedBall_zero_iff.2 (le_of_lt (not_le.1 hlt))⟩, ?_⟩
        have hp : Periodic (fun s => Ψ (s, w)) 1 := fun s => hper s w
        rw [Int.fract]
        simpa using hp.sub_int_mul_eq ⌊t⌋ (x := t))
      simp [lev, h0]
    · have h0 : χ (1 : ℂ) = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right, norm_one]
        change 3 * c / 4 ≤ 1
        linarith)
      change lev (pre y) = 1
      simp only [pre, dif_neg hq]
      simp [lev, h0]
  have hlev : ContDiff ℝ ∞ lev :=
    ((χ.contDiff.comp contDiff_snd).mul (((contDiff_const.mul (Complex.reCLM.contDiff.comp
      (contDiff_snd.mul (Complex.conjCLE.contDiff.comp (hn.comp contDiff_fst))))).div_const _).sub
        contDiff_const)).add (contDiff_const.sub (χ.contDiff.comp contDiff_snd))
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := fun y => by
    by_cases hy : y ∈ supp
    · obtain ⟨q, hq, rfl⟩ := hy
      have hq1 : ‖q.2‖ < 1 := by linarith [mem_closedBall_zero_iff.1 hq.2]
      have hl := hΨd q hq1
      refine (hlev.contMDiff.contMDiffAt.comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq
        ?_
      have hcont := hl.localInverse_contMDiffAt.continuousAt
      have hval : hl.localInverse (Ψ q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
      filter_upwards [hcont.eventually ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show hl.localInverse (Ψ q) ∈ {r : ℝ × ℂ | ‖r.2‖ < 1} by rw [hval]; exact hq1)),
        hl.localInverse_eventuallyEq_right] with x hx hx'
      have hx'' : Ψ (hl.localInverse x) = x := hx'
      conv_lhs => rw [← hx'']
      exact hHΨ _ hx
    · exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hsupp.isClosed.isOpen_compl.mem_nhds hy) hHout)
  have hιH : ∀ p ∈ A, H (ι p) = p.2 := fun p hp => by
    obtain ⟨h1, -, -⟩ := hAcoord p hp
    set ζ : ℂ := ⟨c * (p.2 + 2) / 8, c * (‖p.1‖ - 1) / 4⟩
    have hw : ‖ζ * n (turnAngle p.1)‖ < c / 2 := norm_offset_lt (hn1 _) h1
    change H (Ψ (_, ζ * n _)) = _
    rw [hHΨ _ (by change ‖ζ * n _‖ < 1; linarith)]
    have h0 : χ (ζ * n (turnAngle p.1)) = 1 := χ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (by change _ ≤ 5 * c / 8; linarith))
    have h2 : ζ * n (turnAngle p.1) * conj (n (turnAngle p.1)) = ζ := by
      rw [mul_assoc, Complex.mul_conj', hn1]; simp
    simp only [lev, h0, h2]
    change 1 * (8 * (c * (p.2 + 2) / 8) / c - 2) + (1 - 1) = p.2
    field_simp
    ring
  have hPside : ∀ p ∈ A, ι p ∉ X ∪ Core := fun p hp h => by
    obtain ⟨h1, h2, -⟩ := hAcoord p hp
    set ζ : ℂ := ⟨c * (p.2 + 2) / 8, c * (‖p.1‖ - 1) / 4⟩
    have hlt : ‖ζ * n (turnAngle p.1)‖ < 1 := norm_offset_lt (hn1 _) (h1.trans (by linarith))
    have hre : 0 < ζ.re := show (0 : ℝ) < c * (p.2 + 2) / 8 by linarith
    rcases h with h | ⟨t, ht⟩
    · exact (hXside _ ζ (hprod ▸ hlt) h).not_gt hre
    · obtain ⟨he, -⟩ := hΨi t (turnAngle p.1) 0 _ (by simp) hlt ht
      rcases mul_eq_zero.1 he.symm with hz | hz
      · rw [hz] at hre; simp at hre
      · exact absurd hz (norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero))
  have hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ ι (z, 0) = y := by
    rintro y (⟨p, hp, rfl⟩ | hy) h0
    · exact ⟨p.1, hp.1, by rw [show p = (p.1, 0) from Prod.ext rfl ((hιH p hp).symm.trans h0)]⟩
    · exfalso
      have hys : y ∈ supp := by
        by_contra h
        rw [hHout y h] at h0
        exact one_ne_zero h0
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hys
      have hw' := mem_closedBall_zero_iff.1 hw
      rw [hHΨ _ (by change ‖w‖ < 1; linarith)] at h0
      set ζ := w * conj (n t)
      have hw2 : ζ * n t = w := by
        simp only [ζ, mul_assoc, Complex.conj_mul', hn1]; simp
      refine hy (.inr ?_)
      rw [← hw2]
      refine hCmem t ζ (by rw [← @hprod t, hw2]; exact hw') ?_
      by_contra! hlt
      have h8 : 0 < 8 * ζ.re / c - 2 := by
        rw [sub_pos, lt_div_iff₀ hc]; linarith
      have hχ0 : 0 ≤ χ w := χ.nonneg
      have hχ1 : χ w ≤ 1 := χ.le_one
      have h0' : χ w * (8 * ζ.re / c - 2) + (1 - χ w) = 0 := h0
      rcases hχ1.eq_or_lt with he | he <;> nlinarith
  -- the spanning map
  obtain ⟨F, hFc, hFrim, hFim⟩ :=
    exists_extend_parallel hper hΨd hn hnper hn1 hG hGrim (d := c / 4) (by linarith) (by linarith)
  have hstrip : ∀ t, ι ((1 : ℝ) • turnPoint t, 0) = Ψ (t, ((c / 4 : ℝ) : ℂ) * n t) := fun t => by
    change stripCollar Ψ n c _ = _
    rw [stripCollar_smul_turnPoint hper hnper c one_pos]
    congr 3
    apply Complex.ext
    · change c * ((0 : ℝ) + 2) / 8 = ((c / 4 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; ring
    · change c * ((1 : ℝ) - 1) / 4 = ((c / 4 : ℝ) : ℂ).im
      simp
  have hFι : ∀ z ∈ sphere (0 : ℂ) 1, F z = ι (z, 0) := fun z hz => by
    have h := norm_smul_turnPoint_turnAngle z
    rw [mem_sphere_zero_iff_norm.1 hz] at h
    rw [← h, hstrip, one_smul]
    exact hFrim _
  have hAmem : ∀ t, (((1 : ℝ) • turnPoint t, (0 : ℝ)) : ℂ × ℝ) ∈ A := fun t =>
    ⟨by
      change _ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      rw [one_smul, norm_turnPoint]; norm_num, by norm_num⟩
  have hre_pos : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} := fun z hz => by
    rcases hFim z hz with ⟨w, hw, he⟩ | ⟨t, x, hx, hx2, he, -⟩
    · have hnC : G w ∉ C := by
        rintro ⟨⟨t, ζ⟩, ⟨-, hζ, -⟩, hq⟩
        exact hc₀G t (ζ * n t) (by rw [hprod]; linarith [show ‖ζ‖ ≤ 3 * c / 4 from hζ]) w hw hq
      rw [he]
      refine ⟨.inr fun h => h.elim (hGX w hw) hnC, ?_⟩
      rw [hHout]
      · exact zero_le_one
      · rintro ⟨⟨t, v⟩, ⟨-, hv⟩, hq⟩
        exact hc₀G t v (by linarith [mem_closedBall_zero_iff.1 hv]) w hw hq
    · rw [he]
      have hx1 : ‖((x : ℂ) * n t)‖ < 1 := by rw [hprod, hre_pos x (by linarith)]; linarith
      refine ⟨?_, ?_⟩
      · rcases hx.eq_or_lt with rfl | hlt
        · exact .inl ⟨_, hAmem t, hstrip t⟩
        · refine .inr fun h => ?_
          rcases h with (h | ⟨t', ht'⟩) | ⟨⟨t', ζ⟩, ⟨-, hζn, hζ⟩, hq⟩
          · have := hXside t (x : ℂ) (by rw [hre_pos x (by linarith)]; linarith) h
            rw [Complex.ofReal_re] at this
            linarith
          · obtain ⟨he', -⟩ := hΨi t' t 0 _ (by simp) hx1 ht'
            have := congrArg (‖·‖) he'
            simp only [norm_zero, hprod, hre_pos x (by linarith : (0 : ℝ) ≤ x)] at this
            linarith
          · have hζ1 : ‖ζ * n t'‖ < 1 := by
              rw [hprod]; linarith [show ‖ζ‖ ≤ 3 * c / 4 from hζn]
            replace hζ : ζ.re ≤ c / 4 := hζ
            obtain ⟨he', k, hk⟩ := hΨi t' t _ _ hζ1 hx1 hq
            have hn' : n t' = n t := by rw [hk]; simpa using (hnper.int_mul k) t
            rw [hn'] at he'
            have := mul_right_cancel₀
              (show n t ≠ 0 from norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero)) he'
            rw [this, Complex.ofReal_re] at hζ
            linarith
      · rw [hHΨ _ hx1]
        have h2 : (x : ℂ) * n t * conj (n t) = x := by
          rw [mul_assoc, Complex.mul_conj', hn1]; simp
        simp only [lev, h2, Complex.ofReal_re]
        have h8 : 0 ≤ 8 * x / c - 2 := by rw [sub_nonneg, le_div_iff₀ hc]; linarith
        nlinarith [χ.nonneg (x := (x : ℂ) * n t), χ.le_one (x := (x : ℂ) * n t)]
  obtain ⟨r₀, δ, τ₀, e₀, hr₀, hr₀1, hδ, hτ₀, hband, he₀d, he₀i, he₀W, he₀pos⟩ :=
    exists_nullDisc (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hW
      hH.contMDiffOn hιi hιd (fun p hp => .inl ⟨p, hp, rfl⟩) hιH hlevel hFc hFW hFι
  -- continue the disc through the collar to the knot and beyond
  set τ : ℝ := min τ₀ (min 1 δ⁻¹) / 2
  have hτ : 0 < τ := half_pos (lt_min hτ₀ (lt_min one_pos (inv_pos.2 hδ)))
  have hττ₀ : τ < τ₀ :=
    (half_lt_self (lt_min hτ₀ (lt_min one_pos (inv_pos.2 hδ)))).trans_le (min_le_left _ _)
  have hδτ : δ * τ ≤ 1 / 2 := by
    have h1 : τ ≤ δ⁻¹ / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    calc δ * τ ≤ δ * (δ⁻¹ / 2) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = 1 / 2 := by field_simp
  let out : ℂ × ℝ → N := fun p => stripCollar Ψ n c (bandPolar δ p)
  let e₁ : ℂ × ℝ → N := fun p => if ‖p.1‖ < 1 then e₀ p else out p
  have hout : ∀ t ρ s : ℝ, 0 < ρ → s ∈ Ioo (-τ) τ →
      out (ρ • turnPoint t, s) = Ψ (t, (⟨c * (3 - ρ) / 8, c * δ * s / 4⟩ : ℂ) * n t) :=
    fun t ρ s hρ hs => by
      have hs' : 0 < 1 + δ * s := by nlinarith [hs.1]
      simp only [out, bandPolar, norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ.le,
        smul_smul]
      rw [show (1 + δ * s) * ρ⁻¹ * ρ = 1 + δ * s by field_simp,
        stripCollar_smul_turnPoint hper hnper c hs']
      congr 3; ring_nf
  have hagree : ∀ p : ℂ × ℝ, 1 - r₀ ≤ ‖p.1‖ → ‖p.1‖ < 2 → p.2 ∈ Ioo (-τ) τ → e₀ p = out p :=
    fun p h1 h2 hs => (hband p ⟨mem_ball_zero_iff.2 h2, by
      constructor <;> linarith [hs.1, hs.2]⟩ h1).2
  have hsmallout : ∀ p : ℂ × ℝ, 0 < ‖p.1‖ → ‖p.1‖ < 4 → p.2 ∈ Ioo (-τ) τ →
      |c * (3 - ‖p.1‖) / 8| + |c * δ * p.2 / 4| < c / 2 := fun p h1 h2 hs => by
    have h3 : |δ * p.2| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨hs.1.le, hs.2.le⟩) hδ.le).trans hδτ
    rw [show c * δ * p.2 / 4 = c / 4 * (δ * p.2) by ring, abs_mul (c / 4),
      abs_of_pos (by linarith : 0 < c / 4)]
    have h4 : |c * (3 - ‖p.1‖) / 8| < 3 * c / 8 := by
      rw [abs_lt]; constructor <;> nlinarith
    nlinarith
  have hd₁ : ∀ p ∈ ball (0 : ℂ) 4 ×ˢ Ioo (-τ) τ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₁ p := fun p hp => by
    have hp4 := mem_ball_zero_iff.1 hp.1
    rcases lt_or_ge ‖p.1‖ 1 with hlt | hge
    · refine (he₀d p ⟨mem_ball_zero_iff.2 (by linarith), by linarith [hp.2.1],
        by linarith [hp.2.2]⟩).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hlt] with q hq
      exact if_pos hq
    · have hn0 : p.1 ≠ 0 := fun h => by rw [h, norm_zero] at hge; linarith
      have hs : 0 < 1 + δ * p.2 := by nlinarith [hp.2.1]
      have hnb : (bandPolar δ p).1 ≠ 0 := fun h => by
        have := norm_bandPolar_fst hn0 hs.le
        rw [h, norm_zero] at this; linarith
      have hsm : |c * ((bandPolar δ p).2 + 2) / 8| + |c * (‖(bandPolar δ p).1‖ - 1) / 4| < 1 := by
        rw [norm_bandPolar_fst hn0 hs.le, show c * ((bandPolar δ p).2 + 2) / 8 =
          c * (3 - ‖p.1‖) / 8 by simp only [bandPolar]; ring,
          show c * (1 + δ * p.2 - 1) / 4 = c * δ * p.2 / 4 by ring]
        linarith [hsmallout p (norm_pos_iff.2 hn0) hp4 hp.2]
      refine ((isLocalDiffeomorphAt_bandPolar hδ.ne' hn0 hs).comp (K := 𝓡 3) (P := N)
        (isLocalDiffeomorphAt_stripCollar hper hΨd hn hnper hn1 hc hnb hsm)).congr_of_eventuallyEq
          ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show 1 - r₀ < ‖p.1‖ by linarith), (isOpen_Ioo.preimage continuous_snd).mem_nhds hp.2]
        with q hq hq2
      change ite _ _ _ = out q
      split_ifs with h
      · exact hagree q (le_of_lt hq) (by linarith) hq2
      · rfl
  have hin : ∀ p : ℂ × ℝ, ‖p.1‖ < 1 → p.2 ∈ Ioo (-τ) τ →
      e₁ p ∈ W ∧ 0 < H (e₁ p) := fun p h1 hs => by
    rw [show e₁ p = e₀ p from if_pos h1]
    have hs' : p.2 ∈ Ioo (-τ₀) τ₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨he₀W ⟨mem_ball_zero_iff.2 (by linarith), hs'⟩,
      he₀pos p ⟨mem_ball_zero_iff.2 h1, hs'⟩⟩
  have hnotin : ∀ p : ℂ × ℝ, 1 ≤ ‖p.1‖ → ‖p.1‖ < 4 → p.2 ∈ Ioo (-τ) τ →
      e₁ p ∈ W → ¬ 0 < H (e₁ p) := fun p h1 h2 hs hm hpos => by
    set t := turnAngle p.1
    set ζ : ℂ := ⟨c * (3 - ‖p.1‖) / 8, c * δ * p.2 / 4⟩
    have he : e₁ p = Ψ (t, ζ * n t) := by
      change ite _ _ _ = _
      rw [if_neg h1.not_gt, ← hout t ‖p.1‖ p.2 (by linarith) hs, norm_smul_turnPoint_turnAngle]
    have hsm := hsmallout p (by linarith) h2 hs
    rcases hm with ⟨q, hq, hqe⟩ | hm
    · rw [← hqe, hιH q hq] at hpos
      rw [he] at hqe
      have h3 := hAcoord q hq
      obtain ⟨hw, k, hk⟩ := hΨi _ _ _ _ (norm_offset_lt (hn1 _) (h3.1.trans (by linarith)))
        (norm_offset_lt (hn1 _) (hsm.trans (by linarith))) hqe
      have hn' : n (turnAngle q.1) = n t := by rw [hk]; simpa using (hnper.int_mul k) t
      rw [hn'] at hw
      have hre := congrArg Complex.re (mul_right_cancel₀
        (show n t ≠ 0 from norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero)) hw)
      simp only at hre
      nlinarith
    · refine hm (.inr (he ▸ hCmem t ζ ?_ ?_))
      · exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
          change |c * (3 - ‖p.1‖) / 8| + |c * δ * p.2 / 4| ≤ _
          linarith)
      · change c * (3 - ‖p.1‖) / 8 ≤ c / 4
        nlinarith
  -- rescale the radius
  refine ⟨3 * c / 8, c * δ / 4, τ, fun p => e₁ ((3 : ℝ) • p.1, p.2), by linarith, by linarith,
    by positivity, hτ, by nlinarith, fun p hp => ?_, fun p hp q hq heq => ?_, fun p hp h => ?_,
    fun t ρ s hρ hρ' hs => ?_⟩
  · let S : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (3 : ℝ) (by norm_num))).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)
    have hS : S p ∈ ball (0 : ℂ) 4 ×ˢ Ioo (-τ) τ := by
      refine ⟨?_, hp.2⟩
      rw [mem_ball_zero_iff]
      change ‖(3 : ℝ) • p.1‖ < 4
      rw [norm_smul]
      norm_num
      linarith [mem_ball_zero_iff.1 hp.1]
    exact (S.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := N) (hd₁ _ hS)
  · have hb : ∀ r ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ, ‖(3 : ℝ) • r.1‖ < 4 := fun r hr => by
      rw [norm_smul]
      norm_num
      linarith [mem_ball_zero_iff.1 hr.1]
    have key : ∀ a b : ℂ × ℝ, ‖a.1‖ < 4 → ‖b.1‖ < 4 → a.2 ∈ Ioo (-τ) τ → b.2 ∈ Ioo (-τ) τ →
        e₁ a = e₁ b → a = b := by
      intro a b ha hb ha2 hb2 h
      rcases lt_or_ge ‖a.1‖ 1 with h1 | h1 <;> rcases lt_or_ge ‖b.1‖ 1 with h2 | h2
      · rw [show e₁ a = e₀ a from if_pos h1, show e₁ b = e₀ b from if_pos h2] at h
        exact he₀i ⟨mem_ball_zero_iff.2 (by linarith), by linarith [ha2.1], by linarith [ha2.2]⟩
          ⟨mem_ball_zero_iff.2 (by linarith), by linarith [hb2.1], by linarith [hb2.2]⟩ h
      · exact absurd (h ▸ (hin a h1 ha2).2) (hnotin b h2 hb hb2 (h ▸ (hin a h1 ha2).1))
      · exact absurd (h ▸ (hin b h2 hb2).2) (hnotin a h1 ha ha2 (h ▸ (hin b h2 hb2).1))
      · have e1 : e₁ a = out a := if_neg h1.not_gt
        have e2 : e₁ b = out b := if_neg h2.not_gt
        rw [e1, e2, ← Prod.mk.eta (p := a), ← Prod.mk.eta (p := b),
          ← norm_smul_turnPoint_turnAngle a.1, ← norm_smul_turnPoint_turnAngle b.1,
          hout _ _ _ (by linarith) ha2, hout _ _ _ (by linarith) hb2] at h
        obtain ⟨hw, k, hk⟩ := hΨi _ _ _ _
          (norm_offset_lt (hn1 _) ((hsmallout a (by linarith) ha ha2).trans (by linarith)))
          (norm_offset_lt (hn1 _) ((hsmallout b (by linarith) hb hb2).trans (by linarith))) h
        have hn' : n (turnAngle a.1) = n (turnAngle b.1) := by
          rw [hk]; simpa using (hnper.int_mul k) (turnAngle b.1)
        rw [hn'] at hw
        obtain ⟨h3, h4⟩ := Complex.ext_iff.1 (mul_right_cancel₀
          (show n (turnAngle b.1) ≠ 0 from norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero)) hw)
        have h5 : ‖a.1‖ = ‖b.1‖ := mul_left_cancel₀ hc.ne' (by simp only at h3; linarith)
        refine Prod.ext ?_ (mul_left_cancel₀ (mul_pos hc hδ).ne' (by simp only at h4; linarith))
        rw [← norm_smul_turnPoint_turnAngle a.1, ← norm_smul_turnPoint_turnAngle b.1, h5,
          turnPoint_eq_iff.2 ⟨k, hk⟩]
    have h := key ((3 : ℝ) • p.1, p.2) ((3 : ℝ) • q.1, q.2) (hb p hp) (hb q hq) hp.2 hq.2 heq
    exact Prod.ext (smul_right_injective ℂ (by norm_num : (3 : ℝ) ≠ 0) (Prod.mk.inj h).1)
      (Prod.mk.inj h).2
  · rcases lt_or_ge ‖(3 : ℝ) • p.1‖ 1 with h1 | h1
    · rcases (hin ((3 : ℝ) • p.1, p.2) h1 hp.2).1 with ⟨q, hq, hqe⟩ | hm
      · exact hPside q hq (hqe ▸ h)
      · exact hm (.inl h)
    · have h3 : ‖(3 : ℝ) • p.1‖ < 3 := by
        rw [norm_smul]; norm_num; linarith [mem_ball_zero_iff.1 hp.1]
      set t := turnAngle ((3 : ℝ) • p.1)
      set ζ : ℂ := ⟨c * (3 - ‖(3 : ℝ) • p.1‖) / 8, c * δ * p.2 / 4⟩
      have he : e₁ ((3 : ℝ) • p.1, p.2) = Ψ (t, ζ * n t) := by
        change ite _ _ _ = _
        rw [if_neg h1.not_gt, ← hout t ‖(3 : ℝ) • p.1‖ p.2 (by linarith) hp.2,
          norm_smul_turnPoint_turnAngle]
      have hlt : ‖ζ * n t‖ < 1 := norm_offset_lt (hn1 _)
        ((hsmallout ((3 : ℝ) • p.1, p.2) (by show 0 < ‖_‖; linarith) (by show ‖_‖ < 4; linarith)
          hp.2).trans (by linarith))
      have hre : 0 < ζ.re := show (0 : ℝ) < c * (3 - _) / 8 by nlinarith
      have h' : e₁ ((3 : ℝ) • p.1, p.2) ∈ X ∪ Core := h
      rw [he] at h'
      rcases h' with h' | ⟨t', ht'⟩
      · exact (hXside t ζ (hprod ▸ hlt) h').not_gt hre
      · obtain ⟨he', -⟩ := hΨi t' t 0 _ (by simp) hlt ht'
        rcases mul_eq_zero.1 he'.symm with hz | hz
        · rw [hz] at hre; simp at hre
        · exact absurd hz (norm_ne_zero_iff.1 (by rw [hn1]; exact one_ne_zero))
  · change e₁ ((3 : ℝ) • ρ • turnPoint t, s) = _
    rw [smul_smul]
    have h3 : 0 < 3 * ρ := by linarith
    change ite _ _ _ = _
    have h4 : ‖(3 * ρ) • turnPoint t‖ = 3 * ρ := by
      rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg h3.le]
    rw [if_neg (by rw [h4]; linarith), hout t (3 * ρ) s h3 hs]
    congr 3; ring_nf

end Canon.Smoothing

end
