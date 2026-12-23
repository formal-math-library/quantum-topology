/-
A half twist of the standard pair of pants which translates collars of the holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartChange
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CyclicOrder
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.PointPush.ContinuousPush

/-!
# A half twist which translates collars

The half twist of the standard pair of pants translates the circles of the two holes and turns the
points next to them.  An isotopy makes it a translation near these circles, and the identity near
the outer circle.  Then it keeps the lower half near all circles.

## Main definitions

* `FurtherTheorems.MaximalMarkings.wideTwist`: half twists with collars of any width.
* `FurtherTheorems.MaximalMarkings.pantsCore`: the pair of pants without collars.

## Main results

* `FurtherTheorems.MaximalMarkings.im_wideTwist`: it keeps the lower half near the circles.
* `FurtherTheorems.MaximalMarkings.isotopicThrough_wideTwist`: it is isotopic to the half twist.
-/

open Metric Set Surface.Planar
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The half twist with other collars: it translates the discs of radius `r` about the centres of
the holes and is the identity outside the disc of radius `s`. -/
def wideTwist (r s : ℝ) : ℂ ≃ₜ ℂ :=
  ((turnHomeo 1 (-Real.pi) r (3 / 5)).trans (turnHomeo (-1) (-Real.pi) r (3 / 5))).trans
    (turnHomeo 0 Real.pi (8 / 5) s)

variable {r s : ℝ} {z : ℂ}

theorem wideTwist_apply (r s : ℝ) (z : ℂ) : wideTwist r s z = turn 0 Real.pi (8 / 5) s
    (turn (-1) (-Real.pi) r (3 / 5) (turn 1 (-Real.pi) r (3 / 5) z)) := rfl

theorem wideTwist_right (hr : r ≤ 11 / 20) (hs : 8 / 5 < s) (hz : ‖z - 1‖ ≤ r) :
    wideTwist r s z = z - 2 := by
  have h1 : turn 1 (-Real.pi) r (3 / 5) z = 2 - z := by
    rw [turn_of_le (by linarith) hz]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have h2 : turn (-1) (-Real.pi) r (3 / 5) (2 - z) = 2 - z := by
    refine turn_of_ge (by linarith) ?_
    have h := norm_sub_norm_le (2 : ℂ) (z - 1)
    rw [Complex.norm_ofNat, show (2 : ℂ) - (z - 1) = 2 - z - -1 by ring] at h
    linarith
  have h3 : ‖2 - z - 0‖ ≤ 8 / 5 := by
    have h := norm_sub_le (1 : ℂ) (z - 1)
    rw [norm_one, show (1 : ℂ) - (z - 1) = 2 - z - 0 by ring] at h
    linarith
  rw [wideTwist_apply, h1, h2, turn_of_le hs h3, Complex.exp_pi_mul_I]
  ring

theorem wideTwist_left (hr : r ≤ 11 / 20) (hs : 8 / 5 < s) (hz : ‖z + 1‖ ≤ r) :
    wideTwist r s z = z + 2 := by
  have h1 : turn 1 (-Real.pi) r (3 / 5) z = z := by
    refine turn_of_ge (by linarith) ?_
    have h := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h
    linarith
  have h2 : turn (-1) (-Real.pi) r (3 / 5) z = -2 - z := by
    rw [turn_of_le (by linarith) (by rwa [sub_neg_eq_add])]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have h3 : ‖-2 - z - 0‖ ≤ 8 / 5 := by
    have h := norm_sub_le (-1 : ℂ) (z + 1)
    rw [norm_neg, norm_one, show (-1 : ℂ) - (z + 1) = -2 - z - 0 by ring] at h
    linarith
  rw [wideTwist_apply, h1, h2, turn_of_le hs h3, Complex.exp_pi_mul_I]
  ring

theorem wideTwist_outer (hr : r ≤ 11 / 20) (hs : 8 / 5 < s) (hz : s ≤ ‖z‖) :
    wideTwist r s z = z := by
  have h1 : 3 / 5 ≤ ‖z - 1‖ := by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith
  have h2 : 3 / 5 ≤ ‖z - -1‖ := by
    have := norm_sub_norm_le z (-1)
    rw [norm_neg, norm_one] at this
    linarith
  rw [wideTwist_apply, turn_of_ge (by linarith) h1, turn_of_ge (by linarith) h2,
    turn_of_ge hs (by simpa using hz)]

/-- The pair of pants without open collars of its circles. -/
def pantsCore : Set ℂ :=
  closedBall 0 (19 / 10) \ (ball (-1) (11 / 20) ∪ ball 1 (11 / 20))

theorem isCompact_pantsCore : IsCompact pantsCore :=
  (isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)

theorem pantsCore_subset : pantsCore ⊆ openHoledDisc 2 pantsHoles := by
  rintro z ⟨h, h'⟩
  simp only [mem_closedBall, mem_union, mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero, not_or,
    not_lt] at h h'
  exact mem_openHoledDisc_pants.2 ⟨by linarith, by linarith, by linarith⟩

/-- Near the circles the wide twist keeps the height of all points. -/
theorem im_wideTwist (hz : z ∉ pantsCore) : (wideTwist (11 / 20) (19 / 10) z).im = z.im := by
  have hs : (8 / 5 : ℝ) < 19 / 10 := by norm_num
  simp only [pantsCore, mem_sdiff, mem_closedBall, mem_union, mem_ball, dist_eq_norm,
    sub_neg_eq_add, sub_zero, not_and, not_not] at hz
  by_cases h : ‖z‖ ≤ 19 / 10
  · rcases hz h with h | h
    · simp [wideTwist_left le_rfl hs h.le]
    · simp [wideTwist_right le_rfl hs h.le]
  · rw [wideTwist_outer le_rfl hs (not_le.1 h).le]

/-- On the circles and outside the pair of pants all these twists are the half twist. -/
theorem wideTwist_eq_halfTwist (hr : 1 / 2 ≤ r) (hr' : r ≤ 11 / 20) (hs : 8 / 5 < s) (hs' : s ≤ 2)
    (hz : z ∉ openHoledDisc 2 pantsHoles) : wideTwist r s z = halfTwist z := by
  rw [mem_openHoledDisc_pants] at hz
  by_cases h : ‖z‖ < 2
  · by_cases h' : 1 / 2 < ‖z + 1‖
    · have : ‖z - 1‖ ≤ 1 / 2 := not_lt.1 fun h'' => hz ⟨h, h', h''⟩
      rw [wideTwist_right hr' hs (this.trans hr), halfTwist_right this]
    · rw [wideTwist_left hr' hs ((not_lt.1 h').trans hr), halfTwist_left (not_lt.1 h')]
  · rw [wideTwist_outer hr' hs (hs'.trans (not_lt.1 h)), halfTwist_outer (not_lt.1 h)]

/-- The wide twist keeps the open pair of pants. -/
theorem wideTwist_mem_iff : wideTwist (11 / 20) (19 / 10) z ∈ openHoledDisc 2 pantsHoles ↔
    z ∈ openHoledDisc 2 pantsHoles := by
  have key {z : ℂ} (hz : z ∉ openHoledDisc 2 pantsHoles) :
      wideTwist (11 / 20) (19 / 10) z = halfTwist z :=
    wideTwist_eq_halfTwist (by norm_num) le_rfl (by norm_num) (by norm_num) hz
  refine ⟨fun h => by_contra fun hz => hz (halfTwist_mem_iff.1 (key hz ▸ h)), fun h =>
    by_contra fun hz => ?_⟩
  obtain ⟨w, hw⟩ := halfTwistHomeo.surjective (wideTwist (11 / 20) (19 / 10) z)
  have hw' : w ∉ openHoledDisc 2 pantsHoles := fun h => hz (hw ▸ halfTwist_mem_iff.2 h)
  exact hw' ((wideTwist _ _).injective ((key hw').trans hw) ▸ h)

/-- The wide twist keeps the closed pair of pants. -/
theorem wideTwist_mem_holedDisc_iff :
    wideTwist (11 / 20) (19 / 10) z ∈ holedDisc 2 pantsHoles ↔ z ∈ holedDisc 2 pantsHoles := by
  have h : holedDisc 2 pantsHoles = closure (openHoledDisc 2 pantsHoles) := by
    refine Subset.antisymm (fun z hz => ?_) (closure_minimal
      (BordismPresentation.openHoledDisc_subset _ _)
        (BordismPresentation.isCompact_holedDisc _ _).isClosed)
    have := isRowDisc_pants.dense_openHoledDisc ⟨z, hz⟩
    rw [closure_subtype, Subtype.image_preimage_coe] at this
    exact closure_mono inter_subset_right this
  have h' : wideTwist (11 / 20) (19 / 10) ⁻¹' openHoledDisc 2 pantsHoles =
    openHoledDisc 2 pantsHoles := ext fun _ => wideTwist_mem_iff
  rw [h, ← mem_preimage, (wideTwist _ _).preimage_closure, h']

theorem continuous_turn_comp {T : Type*} [TopologicalSpace T] {r s : T → ℝ} {f : T → ℂ} {a : ℂ}
    {θ : ℝ} (hr : Continuous r) (hs : Continuous s) (hf : Continuous f) (h : ∀ t, r t < s t) :
    Continuous fun t => turn a θ (r t) (s t) (f t) := by
  have : Continuous fun t => profile (r t) (s t) ‖f t - a‖ :=
    continuous_const.max (continuous_const.min
      ((hs.sub (hf.sub continuous_const).norm).div (hs.sub hr) fun t => (sub_pos.2 (h t)).ne'))
  unfold turn
  fun_prop

/-- **The wide twist is isotopic to the half twist**, and the points off the open pair of pants do
not move. -/
theorem isotopicThrough_wideTwist : Homeomorph.IsotopicThrough
    (Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ)
      (halfTwistHomeo * (wideTwist (11 / 20) (19 / 10))⁻¹) 1 := by
  let F (t : I) : ℂ ≃ₜ ℂ :=
    halfTwistHomeo * (wideTwist (11 / 20 - t / 20) (19 / 10 + t / 10))⁻¹
  have h := Homeomorph.isotopicThrough_of_family (F := F)
    (G := Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ) ?_ fun t z hz => ?_
  · have h₀ : F 0 = halfTwistHomeo * (wideTwist (11 / 20) (19 / 10))⁻¹ := by simp [F]
    have h₁ : F 1 = 1 := by
      have : wideTwist (11 / 20 - (1 : I) / 20) (19 / 10 + (1 : I) / 10) = halfTwistHomeo := by
        norm_num
        rfl
      simp only [F, this, mul_inv_cancel]
    rwa [h₀, h₁] at h
  · refine halfTwistHomeo.continuous.comp ?_
    change Continuous fun p : I × ℂ => turn 1 (- -Real.pi) (11 / 20 - p.1 / 20) (3 / 5)
      (turn (-1) (- -Real.pi) (11 / 20 - p.1 / 20) (3 / 5)
        (turn 0 (-Real.pi) (8 / 5) (19 / 10 + p.1 / 10) p.2))
    have hr : Continuous fun p : I × ℂ => (11 / 20 - p.1 / 20 : ℝ) := by fun_prop
    have hr' (p : I × ℂ) : (11 / 20 - p.1 / 20 : ℝ) < 3 / 5 := by linarith [p.1.2.1]
    exact continuous_turn_comp hr continuous_const (continuous_turn_comp hr continuous_const
      (continuous_turn_comp continuous_const (by fun_prop) continuous_snd fun p => by
        linarith [p.1.2.1]) hr') hr'
  · have := t.2.1
    have := t.2.2
    obtain ⟨w, rfl⟩ := halfTwistHomeo.surjective z
    have hw : w ∉ openHoledDisc 2 pantsHoles := fun h => hz (halfTwist_mem_iff.2 h)
    have e : wideTwist (11 / 20 - t / 20) (19 / 10 + t / 10) w = halfTwistHomeo w :=
      wideTwist_eq_halfTwist (by linarith) (by linarith) (by linarith) (by linarith) hw
    exact congrArg halfTwistHomeo ((wideTwist _ _).symm_apply_eq.2 e.symm)

end FurtherTheorems.MaximalMarkings
