/-
A radial map that turns a gluing by inversion into a gluing by reversal of the radius.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# From inversion to reversal of the radius

The profile `Canon.pushRadius` takes the radii `t` and `1 - t`, `0 < t < 1`, to mutually inverse
numbers and is `8 t` from two on.  The radial map with this profile carries the punctured space
onto the outside of the ball of radius one half; so the open gluing of two balls by inversion in
the unit sphere becomes one by `t u ↦ (1 - t) u`.

## Main definitions

* `Canon.pushRadius`, `Canon.radialPush`: the profile and the map.
-/

noncomputable section

open Set Metric Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- The exponential part of the profile: radii symmetric about one half go to inverse numbers. -/
def pushExp (t : ℝ) : ℝ := Real.exp ((2 * t - 1) * Real.log 2)

/-- The radius to which `t > 0` is pushed: `2 ^ (2 t - 1)` up to one, `8 t` from two on. -/
def pushRadius (t : ℝ) : ℝ :=
  pushExp t + Real.smoothTransition (t - 1) * (8 * t - pushExp t)

/-- Up to one the profile is exponential. -/
theorem pushRadius_of_le {t : ℝ} (ht : t ≤ 1) : pushRadius t = pushExp t := by
  simp [pushRadius, Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

/-- From two on the profile is linear. -/
theorem pushRadius_of_ge {t : ℝ} (ht : 2 ≤ t) : pushRadius t = 8 * t := by
  simp [pushRadius, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)]

/-- The profile at zero. -/
theorem pushRadius_zero : pushRadius 0 = 1 / 2 := by
  rw [pushRadius_of_le zero_le_one, pushExp]
  simp [Real.exp_neg, Real.exp_log]

/-- The profile at one. -/
theorem pushRadius_one : pushRadius 1 = 2 := by
  rw [pushRadius_of_le le_rfl, pushExp]
  norm_num [Real.exp_log]

/-- The profile is smooth. -/
theorem contDiff_pushRadius : ContDiff ℝ ∞ pushRadius := by
  have h : ContDiff ℝ ∞ pushExp :=
    Real.contDiff_exp.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
      contDiff_const)
  exact h.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    ((contDiff_const.mul contDiff_id).sub h))

/-- The slope of the exponential part. -/
theorem hasDerivAt_pushExp (t : ℝ) :
    HasDerivAt pushExp (pushExp t * (2 * Real.log 2)) t := by
  have h : HasDerivAt (fun s : ℝ => (2 * s - 1) * Real.log 2) (2 * Real.log 2) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const (Real.log 2)
  exact h.exp

/-- On the band of transition the linear part is not below the exponential one. -/
theorem pushExp_le {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : pushExp t ≤ 8 * t := by
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  calc pushExp t ≤ Real.exp (3 * Real.log 2) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hlog)
    _ = 8 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
        norm_num
    _ ≤ 8 * t := by linarith

/-- The profile has positive slope everywhere. -/
theorem exists_hasDerivAt_pushRadius (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt pushRadius d t := by
  have hf : 0 < pushExp t * (2 * Real.log 2) :=
    mul_pos (Real.exp_pos _) (mul_pos two_pos (Real.log_pos one_lt_two))
  rcases lt_or_ge t 1 with ht | ht
  · exact ⟨_, hf, (hasDerivAt_pushExp t).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs => pushRadius_of_le (le_of_lt hs))⟩
  rcases lt_or_ge 2 t with ht2 | ht2
  · exact ⟨8, by norm_num, by
      simpa using ((hasDerivAt_id t).const_mul (8 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds ht2) fun s hs => pushRadius_of_ge (le_of_lt hs))⟩
  have hσ : HasDerivAt (fun s => Real.smoothTransition (s - 1))
      (deriv Real.smoothTransition (t - 1)) t :=
    ((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt).comp_sub_const
      t 1
  refine ⟨_, ?_, (hasDerivAt_pushExp t).add
    (hσ.mul (((hasDerivAt_id t).const_mul (8 : ℝ)).sub (hasDerivAt_pushExp t)))⟩
  have hσ' := Real.smoothTransition.monotone.deriv_nonneg (x := t - 1)
  have h0 := Real.smoothTransition.nonneg (t - 1)
  have h1 := Real.smoothTransition.le_one (t - 1)
  have := mul_nonneg hσ' (sub_nonneg.2 (pushExp_le ht ht2))
  simp only [mul_one]
  rcases h1.lt_or_eq with h1 | h1
  · have := mul_pos (sub_pos.2 h1) hf
    nlinarith
  · rw [h1]
    linarith

/-- The profile is strictly increasing. -/
theorem strictMono_pushRadius : StrictMono pushRadius :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_pushRadius t
    rwa [h.deriv]

/-- A positive radius is pushed beyond one half. -/
theorem half_lt_pushRadius {t : ℝ} (ht : 0 < t) : 1 / 2 < pushRadius t :=
  pushRadius_zero ▸ strictMono_pushRadius ht

/-- Every number above one half is a pushed positive radius. -/
theorem exists_pushRadius_eq {r : ℝ} (hr : 1 / 2 < r) : ∃ t, 0 < t ∧ pushRadius t = r := by
  have h2 : r ≤ pushRadius (r + 2) := by rw [pushRadius_of_ge (by linarith)]; linarith
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ r + 2 by linarith)
    contDiff_pushRadius.continuous.continuousOn ⟨pushRadius_zero.le.trans hr.le, h2⟩
  refine ⟨t, lt_of_le_of_ne ht.1 fun h => hr.ne ?_, htr⟩
  rw [← htr, ← h, pushRadius_zero]

/-- Two positive radii are pushed to inverse numbers exactly when they add up to one. -/
theorem pushRadius_mul_eq_one_iff {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    pushRadius s * pushRadius t = 1 ↔ s + t = 1 := by
  have key : ∀ {s}, 0 < s → s < 1 → pushRadius s * pushRadius (1 - s) = 1 := fun {s} h0 h1 => by
    rw [pushRadius_of_le h1.le, pushRadius_of_le (by linarith), pushExp, pushExp, ← Real.exp_add,
      ← Real.exp_zero]
    congr 1
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs1 : s < 1 := by
      by_contra hs1
      have h1 : 2 ≤ pushRadius s := pushRadius_one ▸ strictMono_pushRadius.monotone (not_lt.1 hs1)
      nlinarith [half_lt_pushRadius ht]
    have h2 := strictMono_pushRadius.injective
      (mul_left_cancel₀ (by linarith [half_lt_pushRadius hs]) (h.trans (key hs hs1).symm))
    linarith
  · obtain rfl : t = 1 - s := by linarith
    exact key hs (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map with the profile `pushRadius`, fixing the origin. -/
def radialPush (v : E) : E := (pushRadius ‖v‖ / ‖v‖) • v

/-- The pushed vector has the pushed norm. -/
theorem norm_radialPush {v : E} (hv : v ≠ 0) : ‖radialPush v‖ = pushRadius ‖v‖ := by
  have h := norm_pos_iff.2 hv
  rw [radialPush, norm_smul, Real.norm_of_nonneg
    (div_nonneg (le_trans (by norm_num) (half_lt_pushRadius h).le) h.le),
    div_mul_cancel₀ _ h.ne']

/-- A non-zero vector is pushed to a non-zero one. -/
theorem radialPush_ne_zero {v : E} (hv : v ≠ 0) : radialPush v ≠ 0 := fun e => by
  have := half_lt_pushRadius (norm_pos_iff.2 hv)
  rw [← norm_radialPush hv, e, norm_zero] at this
  linarith

/-- On a ray the map is the profile. -/
theorem radialPush_smul {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    radialPush (t • u) = pushRadius t • u := by
  rw [radialPush, norm_smul, hu, Real.norm_of_nonneg ht.le, mul_one, smul_smul,
    div_mul_cancel₀ _ ht.ne']

/-- From two on the map multiplies by eight. -/
theorem radialPush_of_norm_ge {v : E} (hv : 2 ≤ ‖v‖) : radialPush v = (8 : ℝ) • v := by
  rw [radialPush, pushRadius_of_ge hv, mul_div_assoc, div_self (by linarith), mul_one]

/-- The map is smooth away from the origin. -/
theorem contDiffAt_radialPush {v : E} (hv : v ≠ 0) : ContDiffAt ℝ ∞ radialPush v :=
  ((contDiff_pushRadius.contDiffAt.comp v (contDiffAt_norm ℝ hv)).div (contDiffAt_norm ℝ hv)
    (norm_ne_zero_iff.2 hv)).smul contDiffAt_id

/-- The map is injective away from the origin. -/
theorem injOn_radialPush : InjOn (radialPush (E := E)) {0}ᶜ := by
  intro v hv w hw e
  have hn : ‖v‖ = ‖w‖ := strictMono_pushRadius.injective
    (by rw [← norm_radialPush hv, ← norm_radialPush hw, e])
  rw [radialPush, radialPush, hn] at e
  have h : 0 < ‖w‖ := norm_pos_iff.2 hw
  exact smul_right_injective E
    (div_pos (lt_trans (by norm_num) (half_lt_pushRadius h)) h).ne' e

/-- Every vector of norm above one half is a pushed one. -/
theorem exists_radialPush_eq {w : E} (hw : 1 / 2 < ‖w‖) : ∃ v, v ≠ 0 ∧ radialPush v = w := by
  have hw0 : 0 < ‖w‖ := by linarith
  obtain ⟨t, ht, htw⟩ := exists_pushRadius_eq hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw0.ne']
  refine ⟨t • ‖w‖⁻¹ • w, smul_ne_zero ht.ne' fun e => ?_, ?_⟩
  · rw [e, norm_zero] at hu
    exact zero_ne_one hu
  · rw [radialPush_smul hu ht, htw, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]

/-- Two non-zero vectors are pushed to points inverse in the unit sphere exactly when they lie
on one ray at radii adding up to one. -/
theorem radialPush_eq_inversion_iff {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) :
    radialPush w = EuclideanGeometry.inversion 0 1 (radialPush v) ↔
      ∃ u ∈ sphere (0 : E) 1, ∃ t ∈ Ioo (0 : ℝ) 1, v = t • u ∧ w = (1 - t) • u := by
  have key : ∀ {u : E} {s t : ℝ}, ‖u‖ = 1 → 0 < s → 0 < t → s + t = 1 →
      radialPush (t • u) = EuclideanGeometry.inversion 0 1 (radialPush (s • u)) :=
    fun {u s t} hu hs ht hst => by
    have hK : 0 < pushRadius s := lt_trans (by norm_num) (half_lt_pushRadius hs)
    rw [radialPush_smul hu hs, radialPush_smul hu ht, EuclideanGeometry.inversion,
      dist_zero_right, norm_smul, hu, Real.norm_of_nonneg hK.le, mul_one, vsub_eq_sub, sub_zero,
      vadd_eq_add, add_zero, smul_smul]
    congr 1
    rw [one_div, inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hK.ne', mul_one]
    exact eq_inv_of_mul_eq_one_right ((pushRadius_mul_eq_one_iff hs ht).2 hst)
  constructor
  · intro h
    have hv' := norm_pos_iff.2 hv
    have hw' := norm_pos_iff.2 hw
    have hn : pushRadius ‖v‖ * pushRadius ‖w‖ = 1 := by
      have e := congrArg (fun z => dist z (0 : E)) h
      rw [EuclideanGeometry.dist_inversion_center] at e
      simp only [dist_zero_right, one_pow, norm_radialPush hv, norm_radialPush hw, one_div] at e
      rw [e, mul_inv_cancel₀]
      linarith [half_lt_pushRadius hv']
    have hsum := (pushRadius_mul_eq_one_iff hv' hw').1 hn
    set u := ‖v‖⁻¹ • v with hu_def
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv'.ne']
    have hvu : v = ‖v‖ • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
    refine ⟨u, mem_sphere_zero_iff_norm.2 hu, ‖v‖, ⟨hv', by linarith⟩, hvu,
      injOn_radialPush hw ?_ ?_⟩
    · exact smul_ne_zero (by linarith) fun e => by rw [e, norm_zero] at hu; exact zero_ne_one hu
    · rw [h, key hu hv' (by linarith) (by linarith), ← hvu]
  · rintro ⟨u, hu, t, ht, rfl, rfl⟩
    exact key (mem_sphere_zero_iff_norm.1 hu) ht.1 (sub_pos.2 ht.2) (by ring)

variable [FiniteDimensional ℝ E]

/-- A radial map whose profile is positive with positive slope has invertible differential. -/
theorem bijective_fderiv_radial {f : ℝ → ℝ} {v : E} {d : ℝ} (hv : v ≠ 0)
    (hf : ContDiffAt ℝ ∞ f ‖v‖) (hd : 0 < d) (hdr : HasDerivAt f d ‖v‖) (hpos : 0 < f ‖v‖) :
    Bijective (fderiv ℝ (fun w : E => (f ‖w‖ / ‖w‖) • w) v) := by
  have h' := norm_pos_iff.2 hv
  set c : E → ℝ := fun w => f ‖w‖ / ‖w‖ with hc
  have hcd : DifferentiableAt ℝ c v :=
    ((hf.comp v (contDiffAt_norm ℝ hv)).div (contDiffAt_norm ℝ hv)
      (norm_ne_zero_iff.2 hv)).differentiableAt (by simp)
  have hF : HasFDerivAt (fun w : E => c w • w)
      (c v • ContinuousLinearMap.id ℝ E + (fderiv ℝ c v).smulRight v) v :=
    hcd.hasFDerivAt.smul (hasFDerivAt_id v)
  rw [hF.fderiv]
  set L := c v • ContinuousLinearMap.id ℝ E + (fderiv ℝ c v).smulRight v with hL
  have hcpos : 0 < c v := div_pos hpos h'
  -- along the radius the differential is the slope of the profile
  set u := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, h'.ne']
  have hvu : ‖v‖ • u = v := by rw [hu, smul_smul, mul_inv_cancel₀ h'.ne', one_smul]
  have hline : HasDerivAt (fun t : ℝ => c (t • u) • (t • u)) (L u) ‖v‖ := by
    have := hF.comp_hasDerivAt_of_eq (x := ‖v‖) ((hasDerivAt_id ‖v‖).smul_const u) hvu.symm
    simpa [Function.comp_def] using this
  have hLu : L u = d • u := hline.unique ((hdr.smul_const u).congr_of_eventuallyEq
    (eventually_of_mem (lt_mem_nhds h') fun t ht => by
      have ht' : 0 < t := ht
      simp only [c, norm_smul, hu1, Real.norm_of_nonneg ht'.le, mul_one, smul_smul,
        div_mul_cancel₀ _ ht'.ne']))
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    have e : c v • w + fderiv ℝ c v w • v = 0 := by simpa [hL] using hw
    have hwv : w = (-(fderiv ℝ c v w) * ‖v‖ / c v) • u := by
      have : c v • w = -(fderiv ℝ c v w) • v := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left e
      rw [div_eq_inv_mul, ← smul_smul, ← smul_smul, hvu, ← this, smul_smul,
        inv_mul_cancel₀ hcpos.ne', one_smul]
    rw [hwv, map_smul, hLu, smul_smul] at hw
    rcases smul_eq_zero.1 hw with h0 | h0
    · rw [hwv, (mul_eq_zero.1 h0).resolve_right hd.ne', zero_smul]
    · rw [h0, norm_zero] at hu1
      exact absurd hu1 one_ne_zero.symm
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The differential of the map is invertible away from the origin. -/
theorem bijective_fderiv_radialPush {v : E} (hv : v ≠ 0) :
    Bijective (fderiv ℝ (radialPush (E := E)) v) := by
  obtain ⟨d, hd, hdr⟩ := exists_hasDerivAt_pushRadius ‖v‖
  exact bijective_fderiv_radial hv contDiff_pushRadius.contDiffAt hd hdr
    (lt_trans (by norm_num) (half_lt_pushRadius (norm_pos_iff.2 hv)))

/-- The differential in the sense of manifolds is invertible away from the origin. -/
theorem bijective_differential_radialPush {v : E} (hv : v ≠ 0) :
    Bijective (differential 𝓘(ℝ, E) 𝓘(ℝ, E) (radialPush (E := E)) v) := by
  have h := ((contDiffAt_radialPush hv).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  rw [show differential 𝓘(ℝ, E) 𝓘(ℝ, E) (radialPush (E := E)) v =
    fderiv ℝ (radialPush (E := E)) v from h.mfderiv]
  exact bijective_fderiv_radialPush hv

/-- The map is a local diffeomorphism away from the origin. -/
theorem isLocalDiffeomorphAt_radialPush {v : E} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ radialPush v :=
  isLocalDiffeomorphAt_of_injOn isOpen_compl_singleton
    (fun _ hw => (contDiffAt_radialPush hw).contMDiffAt.contMDiffWithinAt) injOn_radialPush
    (fun _ hw => bijective_differential_radialPush (E := E) hw) hv

/-- In dimension two or more the map preserves orientation away from the origin. -/
theorem preservesOrientationAt_radialPush (hn : 1 < finrank ℝ E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {v : E} (hv : v ≠ 0) :
    PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o)
      (ManifoldOrientation.ofVectorSpace o) radialPush v := by
  have hconn : IsPreconnected ({(0 : E)}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← finrank_eq_rank]; exact_mod_cast hn) (0 : E)).isPreconnected
  have : Nontrivial E := Module.finrank_pos_iff.1 (zero_lt_one.trans hn)
  obtain ⟨w, hw⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 3 by norm_num)
  have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hw; norm_num at hw
  refine PreservesOrientationAt.of_isPreconnected hconn
    (fun y hy => (contDiffAt_radialPush hy).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential_radialPush hy) hw0 ?_ hv
  have he : radialPush =ᶠ[𝓝 w] fun x : E => (8 : ℝ) • x :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (2 : ℝ) < ‖w‖ by rw [hw]; norm_num)) fun x hx => radialPush_of_norm_ge hx.le
  have hd : differential 𝓘(ℝ, E) 𝓘(ℝ, E) radialPush w = (8 : ℝ) • ContinuousLinearMap.id ℝ E := by
    exact ((((hasFDerivAt_id w).const_smul (8 : ℝ)).congr_of_eventuallyEq he).hasMFDerivAt).mfderiv
  change PreservesOrientation (differential 𝓘(ℝ, E) 𝓘(ℝ, E) radialPush w).toLinearMap o o
  rw [hd, preservesOrientation_self_iff_det_pos]
  simp

end Canon
