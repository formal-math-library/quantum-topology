/-
Closed curves in the tubes of a winding link and their projections.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.CableRecord

/-!
# Closed curves near a winding link

A closed curve in one of several solid tori is given by an angle along the core and a place in the
disc, both functions of the time.  The angle may stop and turn back, so the curve may also bound a
thin disc beside the core.  In the narrow model tubes of a winding link in general position such
curves lie over each other only at one angle of one core, where their places have equal real parts,
or in the windows of the crossings, transversally.

## Main definitions

* `StatementNotions.Strings m ι`: curves in `m` solid tori, with `StatementNotions.Strings.curve`.
* `StatementNotions.Strings.IsApart`: the conditions at one angle.
* `StatementNotions.Strings.IsTame`, `StatementNotions.Strings.IsNarrow`: curves and tubes with respect
  to the windows of the crossings.

## Main results

* `StatementNotions.Strings.IsNarrow.exists_record`: the curves are the mirror image of a record.
* `StatementNotions.Strings.exists_isNarrow`: small tubes are narrow.
-/

open scoped Manifold ContDiff Topology
open Diagram Braid.ClosedBraid Lasagna Lasagna.CableBraid

noncomputable section

namespace StatementNotions

/-- Closed curves in `m` solid tori. -/
structure Strings (m : ℕ) (ι : Type) where
  /-- The solid torus in which a curve runs. -/
  comp : ι → Fin m
  /-- The angle along the core. -/
  param : ι → ℝ → ℝ
  /-- The place in the disc. -/
  place : ι → ℝ → ℂ
  /-- The number of times that a curve runs along the core. -/
  wraps : ι → ℤ
  /-- The angles are smooth. -/
  contDiff_param : ∀ a, ContDiff ℝ ∞ (param a)
  /-- The places are smooth. -/
  contDiff_place : ∀ a, ContDiff ℝ ∞ (place a)
  /-- The angles are periodic up to full turns. -/
  param_add : ∀ a t, param a (t + 2 * Real.pi) = param a t + wraps a * (2 * Real.pi)
  /-- The places are periodic. -/
  periodic_place : ∀ a, Function.Periodic (place a) (2 * Real.pi)

namespace Strings

variable {m : ℕ} {ι : Type} (S : Strings m ι) (W : Winding m) (ε : ℝ)

/-- Two times of closed curves are those of one point. -/
def SamePoint (a b : ι) (s t : ℝ) : Prop := a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

theorem SamePoint.symm {a b : ι} {s t : ℝ} (h : SamePoint a b s t) : SamePoint b a t s := by
  obtain ⟨e, k, hk⟩ := h
  exact ⟨e.symm, -k, by push_cast; linarith⟩

/-- Two points are at one angle of one core. -/
def SamePass (a b : ι) (s t : ℝ) : Prop :=
  SameParam (S.comp a) (S.comp b) (S.param a s) (S.param b t)

/-- The real part of the place. -/
def across (a : ι) (t : ℝ) : ℝ := (S.place a t).re

/-- At one angle the curves are apart: they are immersed in the plane of the angle and the real part
of the place, different points have different places, equal real parts change at different rates,
and no three are equal. -/
structure IsApart : Prop where
  /-- The projections are immersed. -/
  immersed : ∀ a t, deriv (S.param a) t = 0 → deriv (S.across a) t ≠ 0
  /-- Different points have different places. -/
  injective : ∀ a b s t, S.SamePass a b s t → S.place a s = S.place b t → SamePoint a b s t
  /-- Where the real parts are equal they change at different rates. -/
  transverse : ∀ a b s t, S.SamePass a b s t → S.across a s = S.across b t → ¬ SamePoint a b s t →
    deriv (S.across a) s * deriv (S.param b) t ≠ deriv (S.across b) t * deriv (S.param a) s
  /-- No three real parts are equal. -/
  triple : ∀ a b c s t u, S.SamePass a b s t → S.SamePass b c t u → S.across a s = S.across b t →
    S.across b t = S.across c u → SamePoint a b s t ∨ SamePoint b c t u ∨ SamePoint a c s u

/-- The model tubes of width `ε` are narrow with respect to windows and to a bound for the speed. -/
structure IsNarrow (σ γ C : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < ε
  /-- The axis is avoided. -/
  lt_radius : ∀ i θ, ε * (Real.pi / 2) < W.radius i θ
  /-- The offsets keep within half the radial gap. -/
  le_gap : ε * Real.pi ≤ γ
  /-- The offsets keep within half the difference of heights. -/
  le_bound : ε * Real.pi ≤ σ
  /-- The offsets vary slowly. -/
  lt_slope : ∀ l, ε * C * |(W.turns l : ℝ)| < σ / 2

/-- In the windows of width `η` the places vary slowly and no real parts at one angle are equal. -/
structure IsTame (η C : ℝ) : Prop where
  /-- In the windows the curves run along the core. -/
  deriv_ne_zero : ∀ a j s₀ t₀, W.Meets (S.comp a) j s₀ t₀ → ∀ t, |S.param a t - s₀| < η →
    deriv (S.param a) t ≠ 0
  /-- In the windows the places vary slowly. -/
  abs_deriv_le : ∀ a j s₀ t₀, W.Meets (S.comp a) j s₀ t₀ → ∀ t, |S.param a t - s₀| < η →
    |deriv (S.across a) t| ≤ C * |deriv (S.param a) t|
  /-- In the windows the real parts are different. -/
  free : ∀ a b s t, S.SamePass a b s t → S.across a s = S.across b t → ¬ SamePoint a b s t →
    ∀ j s₀ t₀, W.Meets (S.comp a) j s₀ t₀ → η ≤ |S.param a s - s₀|

/-- The curves in the model tubes. -/
def curve (a : ι) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  W.tubePoint ε (S.comp a) (S.param a t, S.place a t)

/-- The distance from the axis. -/
def radius (a : ι) (t : ℝ) : ℝ :=
  W.radius (S.comp a) (S.param a t) + ε * Real.arctan (S.across a t)

variable {S W ε} {η σ γ C : ℝ}

theorem contDiff_across (a : ι) : ContDiff ℝ ∞ (S.across a) :=
  Complex.reCLM.contDiff.comp (S.contDiff_place a)

theorem contDiff_curve (a : ι) : ContDiff ℝ ∞ (S.curve W ε a) :=
  (Winding.contDiff_tubePoint W ε _).comp ((S.contDiff_param a).prodMk (S.contDiff_place a))

theorem periodic_curve (a : ι) : Function.Periodic (S.curve W ε a) (2 * Real.pi) := fun t => by
  simp only [curve, Winding.tubePoint, S.periodic_place a t, S.param_add]
  rw [(W.periodic_radius _).int_mul, (W.periodic_height _).int_mul,
    show (W.turns (S.comp a) : ℝ) * (S.param a t + S.wraps a * (2 * Real.pi)) =
      W.turns (S.comp a) * S.param a t + (W.turns (S.comp a) * S.wraps a : ℤ) * (2 * Real.pi) by
        push_cast; ring, cyl_add_int_mul_two_pi]

/-- The offsets are bounded. -/
theorem abs_mul_arctan_lt (hε : 0 < ε) (x : ℝ) : |ε * Real.arctan x| < ε * (Real.pi / 2) := by
  rw [abs_mul, abs_of_pos hε]
  exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x,
    Real.arctan_lt_pi_div_two x⟩) hε

theorem IsNarrow.radius_pos (hN : IsNarrow W ε σ γ C) (a : ι) (t : ℝ) :
    0 < S.radius W ε a t := by
  have := hN.lt_radius (S.comp a) (S.param a t)
  rw [radius]
  linarith [neg_abs_le (ε * Real.arctan (S.across a t)), abs_mul_arctan_lt hN.pos (S.across a t)]

theorem IsNarrow.vertProj_curve_eq_iff (hN : IsNarrow W ε σ γ C) {a b : ι} {s t : ℝ} :
    vertProj (S.curve W ε a s) = vertProj (S.curve W ε b t) ↔ S.radius W ε a s = S.radius W ε b t ∧
      W.SameFibre (S.comp a) (S.comp b) (S.param a s) (S.param b t) :=
  vertProj_cyl_eq_iff (hN.radius_pos a s) (hN.radius_pos b t)

/-- The factor by which the real part of a place is shrunk. -/
def shrink (ε x : ℝ) : ℝ := ε * (1 / (1 + x ^ 2))

theorem shrink_pos (hε : 0 < ε) (x : ℝ) : 0 < shrink ε x := by unfold shrink; positivity

/-- In the windows the offsets vary slowly. -/
theorem IsNarrow.abs_shrink_lt (hN : IsNarrow W ε σ γ C) (hS : S.IsTame W η C) {a : ι}
    {j : Fin m} {s₀ t₀ t : ℝ} (hm : W.Meets (S.comp a) j s₀ t₀) (ht : |S.param a t - s₀| < η)
    (l : Fin m) :
    |shrink ε (S.across a t) * deriv (S.across a) t| * |(W.turns l : ℝ)| <
      σ / 2 * |deriv (S.param a) t| := by
  have h0 := abs_pos.2 (hS.deriv_ne_zero a j s₀ t₀ hm t ht)
  have h1 := hS.abs_deriv_le a j s₀ t₀ hm t ht
  have h2 : shrink ε (S.across a t) ≤ ε :=
    mul_le_of_le_one_right hN.pos.le (div_le_one_of_le₀ (by nlinarith) (by positivity))
  calc |shrink ε (S.across a t) * deriv (S.across a) t| * |(W.turns l : ℝ)|
      ≤ ε * (C * |deriv (S.param a) t|) * |(W.turns l : ℝ)| := by
        rw [abs_mul, abs_of_pos (shrink_pos hN.pos _)]
        gcongr
        exact hN.pos.le
    _ = ε * C * |(W.turns l : ℝ)| * |deriv (S.param a) t| := by ring
    _ < σ / 2 * |deriv (S.param a) t| := mul_lt_mul_of_pos_right (hN.lt_slope l) h0

theorem hasDerivAt_radius (a : ι) (t : ℝ) : HasDerivAt (S.radius W ε a)
    (deriv (W.radius (S.comp a)) (S.param a t) * deriv (S.param a) t +
      shrink ε (S.across a t) * deriv (S.across a) t) t :=
  ((((W.contDiff_radius _).differentiable (by simp) _).hasDerivAt.comp t
    ((S.contDiff_param a).differentiable (by simp) t).hasDerivAt).add
      (((contDiff_across a).differentiable (by simp) t).hasDerivAt.arctan.const_mul ε)).congr_deriv
        (by rw [shrink, mul_assoc])

/-- The velocity of a projected curve, seen along the radius and across it. -/
theorem deriv_vertProj_curve (a : ι) (t : ℝ) :
    deriv (fun t => vertProj (S.curve W ε a t)) t =
      !₂[deriv (S.radius W ε a) t * Real.cos (W.turns (S.comp a) * S.param a t) -
          S.radius W ε a t * (W.turns (S.comp a) * deriv (S.param a) t) *
            Real.sin (W.turns (S.comp a) * S.param a t),
        deriv (S.radius W ε a) t * Real.sin (W.turns (S.comp a) * S.param a t) +
          S.radius W ε a t * (W.turns (S.comp a) * deriv (S.param a) t) *
            Real.cos (W.turns (S.comp a) * S.param a t)] := by
  have hr := (hasDerivAt_radius (S := S) (W := W) (ε := ε) a t).differentiableAt.hasDerivAt
  have ha := ((S.contDiff_param a).differentiable (by simp) t).hasDerivAt.const_mul
    (W.turns (S.comp a) : ℝ)
  have h0 := hr.mul ha.cos
  have h1 := hr.mul ha.sin
  rw [show (fun t => vertProj (S.curve W ε a t)) = Diagram.Witness.planeCurve
      (fun t => S.radius W ε a t * Real.cos (W.turns (S.comp a) * S.param a t))
      (fun t => S.radius W ε a t * Real.sin (W.turns (S.comp a) * S.param a t)) from
    funext fun t => by
      ext k
      fin_cases k <;> simp [vertProj, curve, radius, across, Winding.tubePoint,
        Winding.tubeOffset, cyl, Diagram.Witness.planeCurve]]
  refine (Diagram.Witness.deriv_planeCurve h0 h1).trans ?_
  ext k
  fin_cases k <;> simp <;> ring

/-- The projections are immersed. -/
theorem IsNarrow.deriv_vertProj_curve_ne_zero (hN : IsNarrow W ε σ γ C) (hA : S.IsApart)
    (a : ι) (t : ℝ) : deriv (fun t => vertProj (S.curve W ε a t)) t ≠ 0 := by
  intro h'
  rw [deriv_vertProj_curve] at h'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsq := Real.sin_sq_add_cos_sq (W.turns (S.comp a) * S.param a t)
  have h2 : S.radius W ε a t * (W.turns (S.comp a) * deriv (S.param a) t) = 0 := by
    linear_combination Real.cos (W.turns (S.comp a) * S.param a t) * h1 -
      Real.sin (W.turns (S.comp a) * S.param a t) * h0 -
      S.radius W ε a t * (W.turns (S.comp a) * deriv (S.param a) t) * hsq
  have h3 : deriv (S.radius W ε a) t = 0 := by
    linear_combination Real.cos (W.turns (S.comp a) * S.param a t) * h0 +
      Real.sin (W.turns (S.comp a) * S.param a t) * h1 - deriv (S.radius W ε a) t * hsq
  have h4 : deriv (S.param a) t = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hN.radius_pos a t).ne')).resolve_left
      (Int.cast_ne_zero.2 (W.turns_ne _))
  rw [(hasDerivAt_radius a t).deriv, h4, mul_zero, zero_add, shrink] at h3
  refine (mul_ne_zero (mul_ne_zero hN.pos.ne' ?_) (hA.immersed a t h4)) h3
  positivity

/-- At points over each other the determinant of the velocities. -/
theorem planeDet_deriv {a b : ι} {s t : ℝ}
    (hf : W.SameFibre (S.comp a) (S.comp b) (S.param a s) (S.param b t))
    (hr : S.radius W ε a s = S.radius W ε b t) :
    planeDet (deriv (fun t => vertProj (S.curve W ε a t)) s)
        (deriv (fun t => vertProj (S.curve W ε b t)) t) = S.radius W ε a s *
      (W.slope (S.comp a) (S.comp b) (S.param a s) (S.param b t) *
          (deriv (S.param a) s * deriv (S.param b) t) +
        (shrink ε (S.across a s) * deriv (S.across a) s *
            (W.turns (S.comp b) * deriv (S.param b) t) -
          shrink ε (S.across b t) * deriv (S.across b) t *
            (W.turns (S.comp a) * deriv (S.param a) s))) := by
  obtain ⟨k, hk⟩ := hf
  have e : (W.turns (S.comp a) : ℝ) * S.param a s =
    W.turns (S.comp b) * S.param b t + k * (2 * Real.pi) := by linarith
  simp only [planeDet, deriv_vertProj_curve, Winding.slope, e, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, hr, (hasDerivAt_radius _ _).deriv, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination S.radius W ε b t *
    ((deriv (W.radius (S.comp a)) (S.param a s) * deriv (S.param a) s +
        shrink ε (S.across a s) * deriv (S.across a) s) *
          (W.turns (S.comp b) * deriv (S.param b) t) -
      (deriv (W.radius (S.comp b)) (S.param b t) * deriv (S.param b) t +
        shrink ε (S.across b t) * deriv (S.across b) t) *
          (W.turns (S.comp a) * deriv (S.param a) s)) *
    Real.sin_sq_add_cos_sq (W.turns (S.comp b) * S.param b t)

/-- Points over each other are at one angle with equal real parts, or in the windows of a
crossing. -/
theorem IsNarrow.samePass_or_nearMeet (hN : IsNarrow W ε σ γ C) (hW : W.IsWindows η σ γ)
    {a b : ι} {s t : ℝ} (hr : S.radius W ε a s = S.radius W ε b t)
    (hf : W.SameFibre (S.comp a) (S.comp b) (S.param a s) (S.param b t)) :
    S.SamePass a b s t ∧ S.across a s = S.across b t ∨
      W.NearMeet η (S.comp a) (S.comp b) (S.param a s) (S.param b t) := by
  unfold radius at hr
  refine (hW.gap _ _ _ _ hf ?_).imp_left fun h => ⟨h, ?_⟩
  · rw [show W.radius (S.comp a) (S.param a s) - W.radius (S.comp b) (S.param b t) =
      ε * Real.arctan (S.across b t) - ε * Real.arctan (S.across a s) by linarith]
    refine (abs_sub _ _).trans_lt ?_
    linarith [abs_mul_arctan_lt hN.pos (S.across a s), abs_mul_arctan_lt hN.pos (S.across b t),
      hN.le_gap]
  · obtain ⟨e, k, hk⟩ := h
    rw [show S.param a s = S.param b t + k * (2 * Real.pi) by linarith,
      (W.periodic_radius _).int_mul, e] at hr
    exact Real.arctan_injective (mul_left_cancel₀ hN.pos.ne' (by linarith))

theorem nearMeet_symm {i j : Fin m} {s t : ℝ} (h : W.NearMeet η i j s t) :
    W.NearMeet η j i t s := by
  obtain ⟨s₀, t₀, hm, h1, h2, h3⟩ := h
  exact ⟨t₀, s₀, hm.symm, h2, h1, h3.symm⟩

/-- At one angle with equal real parts there is no window. -/
theorem IsTame.not_nearMeet (hS : S.IsTame W η C) {a b : ι} {s t : ℝ}
    (hs : S.SamePass a b s t) (he : S.across a s = S.across b t) (hne : ¬ SamePoint a b s t)
    {j : Fin m} {τ : ℝ} : ¬ W.NearMeet η (S.comp a) j (S.param a s) τ := fun ⟨s₀, t₀, hm, h1, _⟩ =>
  (hS.free a b s t hs he hne j s₀ t₀ hm).not_gt h1

/-- **The curves are in general position.** -/
theorem IsNarrow.isGeneric (hN : IsNarrow W ε σ γ C) (hS : S.IsTame W η C) (hA : S.IsApart)
    (hW : W.IsWindows η σ γ) :
    (∀ a t, deriv (fun t => vertProj (S.curve W ε a t)) t ≠ 0) ∧
      (∀ a b s t, vertProj (S.curve W ε a s) = vertProj (S.curve W ε b t) → ¬ SamePoint a b s t →
        planeDet (deriv (fun t => vertProj (S.curve W ε a t)) s)
          (deriv (fun t => vertProj (S.curve W ε b t)) t) ≠ 0) ∧
      ∀ a b c s t u, vertProj (S.curve W ε a s) = vertProj (S.curve W ε b t) →
        vertProj (S.curve W ε b t) = vertProj (S.curve W ε c u) →
          SamePoint a b s t ∨ SamePoint b c t u ∨ SamePoint a c s u := by
  refine ⟨hN.deriv_vertProj_curve_ne_zero hA, fun a b s t h hne => ?_, fun a b c s t u h h' => ?_⟩
  · obtain ⟨hr, hf⟩ := hN.vertProj_curve_eq_iff.1 h
    rw [planeDet_deriv hf hr]
    refine mul_ne_zero (hN.radius_pos a s).ne' fun h0 => ?_
    rcases hN.samePass_or_nearMeet hW hr hf with ⟨hs, he⟩ | ⟨s₀, t₀, hm, h1, h2, -⟩
    · obtain ⟨e, k, hk⟩ := id hs
      have hslope : W.slope (S.comp a) (S.comp b) (S.param a s) (S.param b t) = 0 := by
        rw [Winding.slope, show S.param a s = S.param b t + k * (2 * Real.pi) by linarith,
          (Winding.periodic_deriv_radius (W := W) _).int_mul k, e, sub_self]
      have h1 : shrink ε (S.across b t) * (W.turns (S.comp b) : ℝ) *
          (deriv (S.across a) s * deriv (S.param b) t -
            deriv (S.across b) t * deriv (S.param a) s) = 0 := by
        rw [hslope, e, he] at h0
        linear_combination h0
      refine hA.transverse a b s t hs he hne (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ?_))
      exact mul_ne_zero (shrink_pos hN.pos _).ne' (Int.cast_ne_zero.2 (W.turns_ne _))
    · have h3 := hN.abs_shrink_lt hS hm h1 (S.comp b)
      have h4 := hN.abs_shrink_lt hS hm.symm h2 (S.comp a)
      have h5 : σ ≤ |W.slope (S.comp a) (S.comp b) (S.param a s) (S.param b t)| := by
        rcases hW.slope _ _ _ _ hm _ _ h1.le h2.le with h | h
        · exact h.1.trans (le_abs_self _)
        · exact (le_neg.1 h.1).trans (neg_le_abs _)
      have hp : 0 < |deriv (S.param a) s| := by
        by_contra h
        have : |deriv (S.param a) s| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
        rw [this, mul_zero] at h3
        exact absurd h3 (not_lt.2 (by positivity))
      have hq : 0 < |deriv (S.param b) t| := by
        by_contra h
        have : |deriv (S.param b) t| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
        rw [this, mul_zero] at h4
        exact absurd h4 (not_lt.2 (by positivity))
      have h6 := congrArg abs (eq_neg_of_add_eq_zero_left h0)
      rw [abs_neg, abs_mul, abs_mul] at h6
      have h7 := abs_sub (shrink ε (S.across a s) * deriv (S.across a) s *
        (W.turns (S.comp b) * deriv (S.param b) t)) (shrink ε (S.across b t) *
          deriv (S.across b) t * (W.turns (S.comp a) * deriv (S.param a) s))
      rw [← h6, abs_mul, abs_mul (W.turns (S.comp b) : ℝ), abs_mul (shrink ε (S.across b t) * _),
        abs_mul (W.turns (S.comp a) : ℝ)] at h7
      nlinarith [mul_le_mul_of_nonneg_right h5 (mul_pos hp hq).le, mul_lt_mul_of_pos_right h3 hq,
        mul_lt_mul_of_pos_right h4 hp]
  · by_contra hc
    push Not at hc
    obtain ⟨hab, hbc, hac⟩ := hc
    obtain ⟨hr, hf⟩ := hN.vertProj_curve_eq_iff.1 h
    obtain ⟨hr', hf'⟩ := hN.vertProj_curve_eq_iff.1 h'
    obtain ⟨hr'', hf''⟩ := hN.vertProj_curve_eq_iff.1 (h.trans h')
    have hba : ¬ SamePoint b a t s := fun h => hab h.symm
    rcases hN.samePass_or_nearMeet hW hr hf with ⟨hs, he⟩ | hn
    · rcases hN.samePass_or_nearMeet hW hr' hf' with ⟨hs', he'⟩ | hn'
      · rcases hA.triple a b c s t u hs hs' he he' with h | h | h
        exacts [hab h, hbc h, hac h]
      · exact hS.not_nearMeet hs.symm he.symm hba hn'
    · rcases hN.samePass_or_nearMeet hW hr' hf' with ⟨hs', he'⟩ | hn'
      · exact hS.not_nearMeet hs' he' hbc (nearMeet_symm hn)
      · obtain ⟨s₀, t₀, hm, h1, h2, h3⟩ := id hn
        obtain ⟨t₁, u₁, hm', h4, h5, h6⟩ := hn'
        obtain ⟨rfl, e, k, hk⟩ := hW.unique _ _ _ t₀ s₀ t₁ u₁ hm.symm hm' (by
          rw [show t₀ - t₁ = (S.param b t - t₁) - (S.param b t - t₀) by ring]
          linarith [abs_sub (S.param b t - t₁) (S.param b t - t₀), hW.width_pos])
        have hk' : S.param a s - S.param c u = k * (2 * Real.pi) := by
          have h7 := h3.trans h6
          rw [← e] at h7
          linarith [mul_left_cancel₀ (Int.cast_ne_zero.2 (W.turns_ne _)) h7]
        refine hS.not_nearMeet ⟨e, k, hk'⟩ ?_ hac hn
        unfold radius at hr''
        rw [show S.param a s = S.param c u + k * (2 * Real.pi) by linarith,
          (W.periodic_radius _).int_mul, e] at hr''
        exact Real.arctan_injective (mul_left_cancel₀ hN.pos.ne' (by linarith))

/-- Different points of the curves are different. -/
theorem IsNarrow.samePoint_of_curve_eq (hN : IsNarrow W ε σ γ C) (hA : S.IsApart)
    (hW : W.IsWindows η σ γ) {a b : ι} {s t : ℝ} (h : S.curve W ε a s = S.curve W ε b t) :
    SamePoint a b s t := by
  obtain ⟨hr, hf⟩ := hN.vertProj_curve_eq_iff.1 (congrArg vertProj h)
  have hh : W.height (S.comp a) (S.param a s) + ε * Real.arctan ((S.place a s).im / ε) =
      W.height (S.comp b) (S.param b t) + ε * Real.arctan ((S.place b t).im / ε) := by
    simpa [curve, Winding.tubePoint, Winding.tubeOffset, cyl] using congrArg (fun p => p 2) h
  rcases hN.samePass_or_nearMeet hW hr hf with ⟨hs, he⟩ | ⟨s₀, t₀, hm, h1, h2, -⟩
  · refine hA.injective a b s t hs (Complex.ext he ?_)
    obtain ⟨e, k, hk⟩ := hs
    rw [show S.param a s = S.param b t + k * (2 * Real.pi) by linarith,
      (W.periodic_height _).int_mul, e] at hh
    exact (div_left_inj' hN.pos.ne').1
      (Real.arctan_injective (mul_left_cancel₀ hN.pos.ne' (by linarith)))
  · exfalso
    have hd : |W.height (S.comp a) (S.param a s) - W.height (S.comp b) (S.param b t)| < σ := by
      rw [show W.height (S.comp a) (S.param a s) - W.height (S.comp b) (S.param b t) =
        ε * Real.arctan ((S.place b t).im / ε) - ε * Real.arctan ((S.place a s).im / ε) by linarith]
      refine (abs_sub _ _).trans_lt ?_
      linarith [abs_mul_arctan_lt hN.pos ((S.place a s).im / ε),
        abs_mul_arctan_lt hN.pos ((S.place b t).im / ε), hN.le_bound]
    rcases hW.height _ _ _ _ hm _ _ h1.le h2.le with h | h
    · linarith [(abs_lt.1 hd).2, h.1]
    · linarith [(abs_lt.1 hd).1, h.1]

/-- The link of the curves, listed by `f`. -/
def link {n : ℕ} (f : Fin n ≃ ι) (hN : IsNarrow W ε σ γ C) (hA : S.IsApart)
    (hW : W.IsWindows η σ γ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n where
  toFun i := S.curve W ε (f i)
  contMDiff' i := (contDiff_curve (f i)).contMDiff
  periodic' i := periodic_curve (f i)
  mfderiv_ne_zero' i t he := by
    refine hN.deriv_vertProj_curve_ne_zero hA (f i) t ?_
    have hd : deriv (S.curve W ε (f i)) t = 0 := by
      rw [mfderiv_eq_fderiv] at he
      exact congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f 1) he
    rw [deriv_vertProj_comp ((contDiff_curve (f i)).differentiable (by simp) t), hd]
    simp [← vertProjL_apply]
  injective' _ _ _ _ h := (hN.samePoint_of_curve_eq hA hW h).imp_left fun e => f.injective e

/-- **The curves are the mirror image of a drawn record.** -/
theorem IsNarrow.exists_record [Fintype ι] (hN : IsNarrow W ε σ γ C) (hS : S.IsTame W η C)
    (hA : S.IsApart) (hW : W.IsWindows η σ γ) : ∃ (X : DrawnRecord) (e : Fin X.frame.n ≃ ι),
      ∀ i t, X.link.mirror i t = S.curve W ε (e i) t := by
  set f := (Fintype.equivFin ι).symm
  set M := (link f hN hA hW).mirror with hM
  have hv : ∀ i t, vertProj (M i t) = vertProj (S.curve W ε (f i) t) := fun i t => by
    ext j
    fin_cases j <;> rfl
  have hf : ∀ {i j s t}, SamePoint (f i) (f j) s t → SameParam i j s t := fun h =>
    h.imp_left fun e => f.injective e
  obtain ⟨h1, h2, h3⟩ := hN.isGeneric hS hA hW
  obtain ⟨D, hD⟩ := (exists_isProjectionOf_iff M (fun i t => vertProj (S.curve W ε (f i) t)) hv).2
    ⟨fun i => h1 (f i), fun i j s t h hne => h2 (f i) (f j) s t h fun h' => hne (hf h'),
      fun i j k s t u h h' => (h3 (f i) (f j) (f k) s t u h h').imp hf (Or.imp hf hf)⟩
  obtain ⟨X, e, he⟩ := GlTwo.exists_record_of_isGeneric hD.isGeneric_toPeriodOne
  refine ⟨X, e.symm.trans f, fun i t => ?_⟩
  show Knot.mirrorMap (X.link i t) = _
  rw [show X.link i t = M (e.symm i) t by rw [he, e.apply_symm_apply]]
  ext j
  fin_cases j
  exacts [rfl, rfl, neg_neg _]

/-! ### Curves of different cores -/

/-- Parallels of the cores at constant real places, run in given directions. -/
def parallels (comp : ι → Fin m) (dir : ι → ℤˣ) (x : ι → ℝ) : Strings m ι where
  comp := comp
  param a t := ((dir a : ℤ) : ℝ) * t
  place a _ := x a
  wraps a := dir a
  contDiff_param _ := contDiff_const.mul contDiff_id
  contDiff_place _ := contDiff_const
  param_add _ _ := mul_add _ _ _
  periodic_place _ _ := rfl

variable {κ : Type} {S' : Strings m κ}

/-- Two families of curves taken together. -/
def sum (S : Strings m ι) (S' : Strings m κ) : Strings m (ι ⊕ κ) where
  comp := Sum.elim S.comp S'.comp
  param := Sum.elim S.param S'.param
  place := Sum.elim S.place S'.place
  wraps := Sum.elim S.wraps S'.wraps
  contDiff_param := Sum.rec S.contDiff_param S'.contDiff_param
  contDiff_place := Sum.rec S.contDiff_place S'.contDiff_place
  param_add := Sum.rec S.param_add S'.param_add
  periodic_place := Sum.rec S.periodic_place S'.periodic_place

theorem deriv_param_parallels {comp : ι → Fin m} {dir : ι → ℤˣ} {x : ι → ℝ} (a : ι) (t : ℝ) :
    deriv ((parallels comp dir x).param a) t = ((dir a : ℤ) : ℝ) :=
  ((hasDerivAt_id t).const_mul ((dir a : ℤ) : ℝ)).deriv.trans (mul_one _)

/-- Parallels at different places do not meet. -/
theorem samePoint_parallels {comp : ι → Fin m} {dir : ι → ℤˣ} {x : ι → ℝ}
    (h : ∀ a b, comp a = comp b → x a = x b → a = b) {a b : ι} {s t : ℝ}
    (hs : (parallels comp dir x).SamePass a b s t) (he : x a = x b) : SamePoint a b s t := by
  obtain ⟨e, k, hk⟩ := hs
  obtain rfl := h a b e he
  refine ⟨rfl, dir a * k, ?_⟩
  have h1 : ((dir a : ℤ) : ℝ) * ((dir a : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  change ((dir a : ℤ) : ℝ) * s - ((dir a : ℤ) : ℝ) * t = _ at hk
  push_cast
  linear_combination ((dir a : ℤ) : ℝ) * hk - (s - t) * h1

/-- Parallels at different places are apart. -/
theorem isApart_parallels {comp : ι → Fin m} {dir : ι → ℤˣ} {x : ι → ℝ}
    (h : ∀ a b, comp a = comp b → x a = x b → a = b) : (parallels comp dir x).IsApart where
  immersed a t h0 := absurd ((deriv_param_parallels a t).symm.trans h0) (by simp)
  injective _ _ _ _ hs he := samePoint_parallels h hs (Complex.ofReal_injective he)
  transverse _ _ _ _ hs he hne := absurd (samePoint_parallels h hs he) hne
  triple _ _ _ _ _ _ hs _ he _ := Or.inl (samePoint_parallels h hs he)

/-- Families in different solid tori are apart. -/
theorem IsApart.sum (h : ∀ a b, S.comp a ≠ S'.comp b) (hS : S.IsApart) (hS' : S'.IsApart) :
    (S.sum S').IsApart where
  immersed := Sum.rec hS.immersed hS'.immersed
  injective := by
    rintro (a | a) (b | b) s t hs he
    exacts [(hS.injective a b s t hs he).imp_left (congrArg _), absurd hs.1 (h a b),
      absurd hs.1.symm (h b a), (hS'.injective a b s t hs he).imp_left (congrArg _)]
  transverse := by
    rintro (a | a) (b | b) s t hs he hne
    exacts [hS.transverse a b s t hs he fun h => hne (h.imp_left (congrArg _)),
      absurd hs.1 (h a b), absurd hs.1.symm (h b a),
      hS'.transverse a b s t hs he fun h => hne (h.imp_left (congrArg _))]
  triple := by
    rintro (a | a) (b | b) (c | c) s t u hs hs' he he'
    exacts [(hS.triple a b c s t u hs hs' he he').imp (And.imp_left (congrArg _))
        (Or.imp (And.imp_left (congrArg _)) (And.imp_left (congrArg _))),
      absurd hs'.1 (h b c), absurd hs.1 (h a b), absurd hs.1 (h a b), absurd hs.1.symm (h b a),
      absurd hs.1.symm (h b a), absurd hs'.1.symm (h c b),
      (hS'.triple a b c s t u hs hs' he he').imp (And.imp_left (congrArg _))
        (Or.imp (And.imp_left (congrArg _)) (And.imp_left (congrArg _)))]

/-- Parallels at constant places are tame. -/
theorem isTame_parallels {comp : ι → Fin m} {dir : ι → ℤˣ} {x : ι → ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, comp a = comp b → x a = x b → a = b) : (parallels comp dir x).IsTame W η C where
  deriv_ne_zero a _ _ _ _ t _ := by
    rw [deriv_param_parallels]
    simp
  abs_deriv_le a _ _ _ _ t _ := by
    rw [show (parallels comp dir x).across a = fun _ => x a from rfl, deriv_const, abs_zero]
    positivity
  free a b s t hs he hne := absurd (samePoint_parallels h hs he) hne

/-- Two tame families in different solid tori are tame together. -/
theorem IsTame.sum (h : ∀ a b, S.comp a ≠ S'.comp b) (hS : S.IsTame W η C)
    (hS' : S'.IsTame W η C) : (S.sum S').IsTame W η C where
  deriv_ne_zero := Sum.rec hS.deriv_ne_zero hS'.deriv_ne_zero
  abs_deriv_le := Sum.rec hS.abs_deriv_le hS'.abs_deriv_le
  free := by
    rintro (a | a) (b | b) s t hs he hne
    exacts [hS.free a b s t hs he fun h => hne (h.imp_left (congrArg _)),
      absurd hs.1 (h a b), absurd hs.1.symm (h b a),
      hS'.free a b s t hs he fun h => hne (h.imp_left (congrArg _))]

/-- Small tubes are narrow. -/
theorem exists_isNarrow (W : Winding m) (hσ : 0 < σ) (hγ : 0 < γ) (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, IsNarrow W ε σ γ C := by
  obtain ⟨ε₁, hε₁, h1⟩ := W.exists_width_pos
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ l, ε * C * |(W.turns l : ℝ)| < σ / 2 :=
    Filter.eventually_all.2 fun l => ((continuous_id.mul continuous_const).mul
      continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.eventually
        (eventually_lt_nhds (half_pos hσ))
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min (min ε₁ ε₂) (min σ γ / Real.pi), by positivity, fun ε hε => ?_⟩
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hε.2
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h3
  obtain ⟨h7, h8⟩ := lt_min_iff.1 ((lt_div_iff₀ Real.pi_pos).1 h4)
  exact ⟨hε.1, fun i θ => by simpa [abs_of_pos hε.1] using h1 ε ⟨hε.1, h5⟩ i θ, h8.le, h7.le,
    h2 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε.1])⟩

end Strings

end StatementNotions

end
