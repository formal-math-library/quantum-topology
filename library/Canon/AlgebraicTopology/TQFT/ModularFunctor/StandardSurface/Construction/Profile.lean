import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Model
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal


noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

/-!
# The twist profiles of the plane model

`ProfFacts`: the full and the thin twist profile about a boundary circle of the plane model
`ModularFunctor.modelSurface n`, and the rotation maps they define. The estimates on the model
that are used were proved in `Construction/Model.lean` for the copy `Raw.modelSurface` of the
plane model; both have the same definitions, and the lemmas are restated first.
-/

namespace Profile

open Model (rad)

variable {n : ℕ}

/-- `Model.r_pos` for `ModularFunctor.modelRadius`. -/
lemma r_pos (hn : 0 < n) : 0 < modelRadius n := Model.r_pos hn

/-- `Model.r_le` for `ModularFunctor.modelRadius`. -/
lemma r_le (hn : 0 < n) : modelRadius n ≤ 1 / 2 := Model.r_le hn

/-- The half radius `dlt n`, by definition. -/
lemma dlt_eq : dlt n = modelRadius n / 2 := rfl

/-- `Model.dlt_pos` for the half radius of `ModularFunctor.modelRadius`. -/
lemma dlt_pos (hn : 0 < n) : 0 < dlt n := Model.dlt_pos hn

/-- The centre of the outer circle is `0`. -/
lemma ctr_zero (j : Fin n) (hj : (j : ℕ) = 0) : ctr n j = 0 := if_pos hj

/-- The centre of an inner circle is `ModularFunctor.modelCentre n j`. -/
lemma ctr_ne (j : Fin n) (hj : (j : ℕ) ≠ 0) : ctr n j = modelCentre n j := if_neg hj

/-- `Model.rad_zero`: the collar radius at the outer circle. -/
lemma rad_zero (j : Fin n) (hj : (j : ℕ) = 0) (s : ℝ) : rad n j s = 1 - s * dlt n :=
  Model.rad_zero j hj s

/-- `Model.rad_ne`: the collar radius at an inner circle. -/
lemma rad_ne (j : Fin n) (hj : (j : ℕ) ≠ 0) (s : ℝ) :
    rad n j s = modelRadius n + s * dlt n :=
  Model.rad_ne j hj s

/-- `Model.norm_pol` for the polar coordinates of `ModularFunctor.modelSurface`. -/
lemma norm_pol (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖Pol n j θ s - ctr n j‖ = rad n j s :=
  Model.norm_pol j θ s hs

/-- `Model.polSolve` for the polar coordinates of `ModularFunctor.modelSurface`. -/
lemma polSolve (j : Fin n) (s : ℝ) (z : ℂ) (h : ‖z - ctr n j‖ = rad n j s) :
    ∃ θ, z = Pol n j θ s :=
  Model.polSolve j s z h

/-- `Model.far` for the centres and the radius of `ModularFunctor.modelSurface`. -/
lemma far (j k : Fin n) (hj : (j : ℕ) ≠ 0) (hk : (k : ℕ) ≠ 0) (hjk : j ≠ k) (z : ℂ) (b : ℝ)
    (h : ‖z - modelCentre n j‖ ≤ b) : 4 * modelRadius n - b ≤ ‖z - modelCentre n k‖ :=
  Model.far j k hj hk hjk z b h

/-- `Model.near_norm` for the centres and the radius of `ModularFunctor.modelSurface`. -/
lemma near_norm (j : Fin n) (hj : (j : ℕ) ≠ 0) (z : ℂ) (b : ℝ)
    (h : ‖z - modelCentre n j‖ ≤ b) : ‖z‖ ≤ 1 - 4 * modelRadius n + b :=
  Model.near_norm j hj z b h

/-- `Model.outer_far` for the centres and the radius of `ModularFunctor.modelSurface`. -/
lemma outer_far (k : Fin n) (hk : (k : ℕ) ≠ 0) (z : ℂ) :
    ‖z‖ - (1 - 4 * modelRadius n) ≤ ‖z - modelCentre n k‖ :=
  Model.outer_far k hk z

lemma clamp_lo (x : ℝ) (h : x ≤ 0) : clamp x = 0 := by
  unfold clamp; rw [min_eq_right (by linarith), max_eq_left h]
lemma clamp_hi (x : ℝ) (h : 1 ≤ x) : clamp x = 1 := by
  unfold clamp; rw [min_eq_left h, max_eq_right zero_le_one]
lemma clamp_mid (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  unfold clamp; rw [min_eq_right h1, max_eq_right h0]
lemma continuous_clamp : Continuous clamp := by
  unfold clamp; fun_prop

lemma div_nonpos' (x d : ℝ) (hd : 0 < d) (h : x ≤ 0) : x / d ≤ 0 := by
  rw [div_le_iff₀ hd]; linarith
lemma one_le_div' (x d : ℝ) (hd : 0 < d) (h : d ≤ x) : 1 ≤ x / d := by
  rw [le_div_iff₀ hd]; linarith

lemma conj_exp (a : ℝ) : conj (Circle.exp a : ℂ) = (Circle.exp (-a) : ℂ) := by
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj]

lemma rot_one (c : ℂ) (θ : ℝ → ℝ) (z : ℂ) (h : Circle.exp (θ ‖z - c‖) = 1) :
    rotAbout c θ z = z := by
  unfold rotAbout; rw [h, Circle.coe_one, mul_one]; ring

lemma room (j : Fin n) : Room n j (lo n j) (lo n j + modelRadius n) := by
  have hn := j.pos
  have hr := r_pos hn; have hr2 := r_le hn
  by_cases hj : (j : ℕ) = 0
  · have hl : lo n j = 1 - modelRadius n := if_pos hj
    refine ⟨by linarith, by linarith, by rw [if_pos hj]; linarith, fun z hz => ?_⟩
    rw [ctr_zero _ hj, sub_zero, hl] at hz
    refine ⟨by linarith [hz.2], fun k hk => ?_⟩
    have := outer_far k hk z; linarith [hz.1]
  · have hl : lo n j = modelRadius n := if_neg hj
    refine ⟨by linarith, by linarith, by rw [if_neg hj]; exact hl, fun z hz => ?_⟩
    rw [ctr_ne _ hj, hl] at hz
    have hb : ‖z - modelCentre n j‖ ≤ 2 * modelRadius n := by linarith [hz.2]
    refine ⟨by linarith [near_norm j hj _ _ hb], fun k hk => ?_⟩
    by_cases hjk : j = k
    · subst hjk; exact hz.1
    · linarith [far j k hj hk hjk _ _ hb]

lemma full_prof (j : Fin n) :
    IsProfile (lo n j) (lo n j + modelRadius n) 1 (fullProfile n j) := by
  have hr := r_pos j.pos
  refine ⟨?_, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · unfold fullProfile; exact continuous_const.mul (continuous_clamp.comp (by fun_prop))
  · unfold fullProfile; rw [clamp_lo _ (div_nonpos' _ _ hr (by linarith)), mul_zero]
  · unfold fullProfile; rw [clamp_hi _ (one_le_div' _ _ hr (by linarith))]; simp

lemma thin_prof (j : Fin n) :
    IsProfile (lo n j) (lo n j + modelRadius n) 1 (thinProfile n j) := by
  have hr := r_pos j.pos; have hd := dlt_pos j.pos; have hdr := @dlt_eq n
  by_cases hj : (j : ℕ) = 0
  · have hl : lo n j = 1 - modelRadius n := if_pos hj
    have ht : thinProfile n j = fun ρ => 2 * π * clamp ((ρ - (1 - dlt n)) / dlt n) := by
      funext ρ; exact if_pos hj
    rw [ht, hl]
    refine ⟨continuous_const.mul (continuous_clamp.comp (by fun_prop)), fun ρ hρ => ?_,
      fun ρ hρ => ?_⟩
    · beta_reduce; rw [clamp_lo _ (div_nonpos' _ _ hd (by linarith)), mul_zero]
    · beta_reduce; rw [clamp_hi _ (one_le_div' _ _ hd (by linarith))]; simp
  · have hl : lo n j = modelRadius n := if_neg hj
    have ht : thinProfile n j = fun ρ => 2 * π * clamp ((ρ - modelRadius n) / dlt n) := by
      funext ρ; exact if_neg hj
    rw [ht, hl]
    refine ⟨continuous_const.mul (continuous_clamp.comp (by fun_prop)), fun ρ hρ => ?_,
      fun ρ hρ => ?_⟩
    · beta_reduce; rw [clamp_lo _ (div_nonpos' _ _ hd (by linarith)), mul_zero]
    · beta_reduce; rw [clamp_hi _ (one_le_div' _ _ hd (by linarith))]; simp

lemma full_twist (j : Fin n) (z : ℂ) :
    rotAbout (ctr n j) (fullProfile n j) z = modelTwist n j z := by
  have hr := r_pos j.pos
  show _ = if ‖z - ctr n j‖ ∈ Icc (lo n j) (lo n j + modelRadius n) then
    ctr n j + (z - ctr n j) * Circle.exp (2 * π * (‖z - ctr n j‖ - lo n j) / modelRadius n)
    else z
  split_ifs with h
  · unfold rotAbout fullProfile
    rw [clamp_mid _ (div_nonneg (by linarith [h.1]) hr.le)
      ((div_le_one hr).mpr (by linarith [h.2])), mul_div_assoc]
  · apply rot_one
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    unfold fullProfile
    rcases h with h | h
    · rw [clamp_lo _ (div_nonpos' _ _ hr (by linarith)), mul_zero, Circle.exp_zero]
    · rw [clamp_hi _ (one_le_div' _ _ hr (by linarith)), mul_one, Circle.exp_two_pi]

lemma thin_pol (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    rotAbout (ctr n j) (thinProfile n j) (Pol n j θ s) = Pol n j (θ - 4 * s) s := by
  have hd := dlt_pos j.pos
  unfold rotAbout; rw [norm_pol j θ s hs]
  by_cases hj : (j : ℕ) = 0
  · rw [rad_zero _ hj, ctr_zero _ hj, thinProfile, if_pos hj,
      show (1 - s * dlt n - (1 - dlt n)) / dlt n = 1 - s by field_simp; ring,
      clamp_mid _ (by linarith [hs.2]) (by linarith [hs.1])]
    unfold Pol; rw [if_pos hj, if_pos hj, zero_add, sub_zero, mul_assoc, ← Circle.coe_mul,
      ← Circle.exp_add, show π / 2 * (θ + s) + 2 * π * (1 - s) = π / 2 * (θ - 4 * s + s) + 2 * π
      by ring, Circle.exp_add_two_pi]
  · rw [rad_ne _ hj, ctr_ne _ hj, thinProfile, if_neg hj,
      show (modelRadius n + s * dlt n - modelRadius n) / dlt n = s by field_simp; ring,
      clamp_mid _ hs.1 hs.2]
    unfold Pol; rw [if_neg hj, if_neg hj, add_sub_cancel_left, mul_assoc, conj_exp, conj_exp,
      ← Circle.coe_mul, ← Circle.exp_add,
      show -(π / 2 * (θ - s)) + 2 * π * s = -(π / 2 * (θ - 4 * s - s)) by ring]

lemma thin_off (j : Fin n) (z : ℂ) (hz : z ∈ modelSurface n)
    (hoff : ∀ θ s : ℝ, s ∈ Icc (0 : ℝ) 1 → z ≠ Pol n j θ s) :
    rotAbout (ctr n j) (thinProfile n j) z = z := by
  have hd := dlt_pos j.pos
  apply rot_one
  by_cases hj : (j : ℕ) = 0
  · rw [ctr_zero _ hj, sub_zero, thinProfile, if_pos hj]
    by_cases h : ‖z‖ ≤ 1 - dlt n
    · rw [clamp_lo _ (div_nonpos' _ _ hd (by linarith)), mul_zero, Circle.exp_zero]
    · exfalso
      obtain ⟨θ, hθ⟩ := polSolve j ((1 - ‖z‖) / dlt n) z (by
        rw [ctr_zero _ hj, rad_zero _ hj, sub_zero]; field_simp; ring)
      refine hoff θ _ ⟨div_nonneg (by linarith [hz.1]) hd.le, ?_⟩ hθ
      rw [div_le_one hd]; linarith
  · rw [ctr_ne _ hj, thinProfile, if_neg hj]
    have h0 := hz.2 j hj
    by_cases h : modelRadius n + dlt n ≤ ‖z - modelCentre n j‖
    · rw [clamp_hi _ (one_le_div' _ _ hd (by linarith)), mul_one, Circle.exp_two_pi]
    · exfalso
      obtain ⟨θ, hθ⟩ := polSolve j ((‖z - modelCentre n j‖ - modelRadius n) / dlt n) z (by
        rw [ctr_ne _ hj, rad_ne _ hj]; field_simp; ring)
      refine hoff θ _ ⟨div_nonneg (by linarith) hd.le, ?_⟩ hθ
      rw [div_le_one hd]; linarith

end Profile

theorem profFacts : ProfFacts := fun _ j =>
  ⟨Profile.room j, Profile.full_prof j, Profile.thin_prof j, Profile.full_twist j, Profile.thin_pol j,
    Profile.thin_off j⟩


end StandardSurfaceConstruction

end
