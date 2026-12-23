import Canon.Lemmas.DecompositionSpace.BingWhitehead.Band
import Mathlib.Analysis.Complex.Basic

/-!
# A radial embedding into a ball

A radial embedding of a normed space into a ball, multiplication by `1/4` near the origin, brings
the whole space below radius `7/16`.

## Main results

* `DiscEmbedding.isOpenEmbedding_radial`: the embedding.
-/

open Set Function Metric Topology

namespace DiscEmbedding

noncomputable section

/-! ### A radial embedding into a ball -/

/-- The radius to which the radius `ρ` is sent. -/
def shrinkRadius (ρ : ℝ) : ℝ :=
  min (ρ / 4) (3 / 8) + 1 / 16 * (max 0 (ρ - 3 / 2) / (1 + max 0 (ρ - 3 / 2)))

theorem shrinkRadius_of_le {ρ : ℝ} (h : ρ ≤ 3 / 2) : shrinkRadius ρ = ρ / 4 := by
  rw [shrinkRadius, max_eq_left (by linarith), min_eq_left (by linarith)]
  simp

theorem shrinkRadius_of_ge {ρ : ℝ} (h : 3 / 2 ≤ ρ) :
    shrinkRadius ρ = 3 / 8 + 1 / 16 * ((ρ - 3 / 2) / (1 + (ρ - 3 / 2))) := by
  rw [shrinkRadius, max_eq_right (by linarith), min_eq_right (by linarith)]

theorem shrinkRadius_lt (ρ : ℝ) : shrinkRadius ρ < 7 / 16 := by
  have h0 : 0 ≤ max 0 (ρ - 3 / 2) := le_max_left _ _
  have h1 : max 0 (ρ - 3 / 2) / (1 + max 0 (ρ - 3 / 2)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith [min_le_right (ρ / 4) (3 / 8 : ℝ), show shrinkRadius ρ = min (ρ / 4) (3 / 8) +
    1 / 16 * (max 0 (ρ - 3 / 2) / (1 + max 0 (ρ - 3 / 2))) from rfl]

theorem shrinkRadius_strictMono : StrictMono shrinkRadius := by
  intro a b hab
  rcases le_or_gt b (3 / 2) with hb | hb
  · rw [shrinkRadius_of_le (hab.le.trans hb), shrinkRadius_of_le hb]
    linarith
  rw [shrinkRadius_of_ge hb.le]
  rcases le_or_gt a (3 / 2) with ha | ha
  · rw [shrinkRadius_of_le ha]
    have : 0 < (b - 3 / 2) / (1 + (b - 3 / 2)) := div_pos (by linarith) (by linarith)
    linarith
  · rw [shrinkRadius_of_ge ha.le]
    have : (a - 3 / 2) / (1 + (a - 3 / 2)) < (b - 3 / 2) / (1 + (b - 3 / 2)) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith

theorem continuous_shrinkRadius : Continuous shrinkRadius := by
  unfold shrinkRadius
  refine (by fun_prop : Continuous fun ρ : ℝ => min (ρ / 4) (3 / 8)).add
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun ρ => ?_))
  linarith [le_max_left 0 (ρ - 3 / 2)]

theorem exists_shrinkRadius_eq {r : ℝ} (h0 : 0 ≤ r) (h : r < 7 / 16) :
    ∃ ρ, 0 ≤ ρ ∧ shrinkRadius ρ = r := by
  rcases le_or_gt r (3 / 8) with h1 | h1
  · exact ⟨4 * r, by linarith, by rw [shrinkRadius_of_le (by linarith)]; ring⟩
  · set y := (r - 3 / 8) * 16 with hy
    have hy1 : y < 1 := by linarith
    have hy0 : 0 ≤ y := by linarith
    refine ⟨3 / 2 + y / (1 - y), by linarith [div_nonneg hy0 (sub_nonneg.2 hy1.le)], ?_⟩
    rw [shrinkRadius_of_ge (le_add_of_nonneg_right (div_nonneg hy0 (by linarith)))]
    have : (1 : ℝ) - y ≠ 0 := by linarith
    field_simp
    ring_nf
    linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The factor of the radial embedding: a quarter up to radius `3/2`. -/
def shrinkFactor (ρ : ℝ) : ℝ := shrinkRadius (max ρ (3 / 2)) / max ρ (3 / 2)

theorem continuous_shrinkFactor : Continuous shrinkFactor :=
  (continuous_shrinkRadius.comp (by fun_prop)).div (by fun_prop) fun ρ => by
    linarith [le_max_right ρ (3 / 2 : ℝ)]

theorem shrinkFactor_mul {ρ : ℝ} : shrinkFactor ρ * ρ = shrinkRadius ρ := by
  rcases le_total ρ (3 / 2) with h | h
  · rw [shrinkFactor, max_eq_right h, shrinkRadius_of_le h, shrinkRadius_of_le le_rfl]
    ring
  · rw [shrinkFactor, max_eq_left h, div_mul_cancel₀]
    linarith

theorem shrinkFactor_pos (ρ : ℝ) : 0 < shrinkFactor ρ := by
  have h : (3 / 2 : ℝ) ≤ max ρ (3 / 2) := le_max_right _ _
  refine div_pos ?_ (by linarith)
  have := shrinkRadius_strictMono.monotone h
  rw [shrinkRadius_of_le le_rfl] at this
  linarith

/-- The radial embedding of a normed space into the ball of radius `7/16`. -/
def radial (x : V) : V := shrinkFactor ‖x‖ • x

theorem norm_radial (x : V) : ‖radial x‖ = shrinkRadius ‖x‖ := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (shrinkFactor_pos _), shrinkFactor_mul]

theorem radial_of_le {x : V} (h : ‖x‖ ≤ 3 / 2) : radial x = (1 / 4 : ℝ) • x := by
  rw [radial, shrinkFactor, max_eq_right h, shrinkRadius_of_le le_rfl]
  norm_num

theorem radial_injective : Injective (radial : V → V) := fun x y h => by
  have hn : ‖x‖ = ‖y‖ :=
    shrinkRadius_strictMono.injective (by rw [← norm_radial, ← norm_radial, h])
  rw [radial, radial, hn] at h
  exact smul_right_injective V (shrinkFactor_pos _).ne' h

theorem range_radial : range (radial : V → V) = ball 0 (7 / 16) := by
  ext y
  simp only [mem_ball_zero_iff]
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩
    rw [norm_radial]
    exact shrinkRadius_lt _
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp [radial]⟩
  obtain ⟨ρ, hρ, hρy⟩ := exists_shrinkRadius_eq (norm_nonneg y) hy
  have hn : ‖(ρ / ‖y‖) • y‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy0)]
  refine ⟨(ρ / ‖y‖) • y, ?_⟩
  rw [radial, hn, smul_smul, ← mul_div_assoc, shrinkFactor_mul, hρy,
    div_self (norm_ne_zero_iff.2 hy0), one_smul]

theorem continuous_radial : Continuous (radial : V → V) :=
  (continuous_shrinkFactor.comp continuous_norm).smul continuous_id

theorem isOpenEmbedding_radial [ProperSpace V] : IsOpenEmbedding (radial : V → V) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_radial radial_injective ?_
  intro U hU
  have hopen : IsOpen (range (radial : V → V)) := by rw [range_radial]; exact isOpen_ball
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  -- near `x` the image omits the image of a compact part of the complement
  set R := ‖x‖ + 1
  refine ⟨(range radial ∩ {y | ‖y‖ < shrinkRadius R}) \ radial '' (closedBall 0 R ∩ Uᶜ), ?_,
    ((hopen.inter (isOpen_lt continuous_norm continuous_const)).sdiff
      (((isCompact_closedBall _ _).inter_right hU.isClosed_compl).image
        continuous_radial).isClosed), ⟨⟨mem_range_self x, ?_⟩, ?_⟩⟩
  · rintro _ ⟨⟨⟨z, rfl⟩, hz⟩, hz'⟩
    rw [mem_ofPred_eq, norm_radial] at hz
    have hzR := (shrinkRadius_strictMono.lt_iff_lt.1 hz).le
    exact ⟨z, by_contra fun h => hz' ⟨z, ⟨mem_closedBall_zero_iff.2 hzR, h⟩, rfl⟩, rfl⟩
  · show ‖radial x‖ < _
    rw [norm_radial]
    exact shrinkRadius_strictMono (lt_add_one _)
  · rintro ⟨z, ⟨-, hz⟩, he⟩
    exact hz (radial_injective he ▸ hx)

end

end DiscEmbedding
