/-
The real coordinates of the sweep from the face to the corner.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Corner
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.FaceCoords

/-!
# The real coordinates of the sweep

The angle of the child goes onto the parameter of the corner circle, the middles of the two halves
of the band to the glued ends.  In the chart the front of the pushed face is pulled a little
towards the glued ends, after which it rises strictly in both coordinates, and then stretched
straight onto the front of the corner.

## Main definitions

* `DiscEmbedding.CapModel.socketParam`: the parameter of the corner at an angle of the child.
* `DiscEmbedding.CapModel.pulledFront`: the pulled front.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.stretch`: the fronts of the sweep.

## Main results

* `DiscEmbedding.CapModel.strictMonoOn_socketParam`: the parameter increases.
-/

open Set
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open StageHandle

namespace CapModel

/-- The parameter of the corner circle at an angle of the child: slow along the band, whose middle
goes to the glued ends, and linear over the box. -/
def socketParam (a : ℝ) : ℝ :=
  if Real.arctan 4 < a then 51 / 64 + bandLevel a / 384
  else if a < -Real.arctan 4 then -13 / 64 + bandLevel a / 384
  else 19 / 64 + 63 / 128 * (a / Real.arctan 4)

/-- The front of the pushed face over the middle of the fibres, pulled by the part `δ` towards
the glued ends, so that both ends move by as much. -/
def pulledFront (t L e δ a : ℝ) : ℝ × ℝ :=
  ((loopFront t L e (1 / 4) a (0, 0)).1 + δ * (19 / 16 * t - (loopFront t L e (1 / 4) a (0, 0)).1),
    (loopFront t L e (1 / 4) a (0, 0)).2 +
      δ * ((19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)) /
          (L - 19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0))) *
        (L - 19 / 16 * t - (loopFront t L e (1 / 4) a (0, 0)).2))

theorem socketParam_pi : socketParam Real.pi = 51 / 64 := by
  have := Real.arctan_lt_pi_div_two 4
  simp [socketParam, bandLevel, Real.pi_pos, show Real.arctan 4 < Real.pi by linarith [Real.pi_pos]]

theorem socketParam_neg_pi : socketParam (-Real.pi) = -13 / 64 := by
  have := Real.arctan_lt_pi_div_two 4
  have := Real.pi_pos
  have := arctan_four_pos
  rw [socketParam, if_neg (by linarith), if_pos (by linarith), bandLevel, if_neg (by linarith)]
  simp

theorem strictMonoOn_socketParam : StrictMonoOn socketParam (Icc (-Real.pi) Real.pi) := by
  intro a ha b hb hab
  have h4 := arctan_four_pos
  have hd : 0 < Real.pi - Real.arctan 4 := by linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  have hneg : ∀ x, x < -Real.arctan 4 → bandLevel x = 3 * (Real.pi + x) / (Real.pi - Real.arctan 4) :=
    fun x hx => by rw [bandLevel, if_neg (by linarith)]
  have hpos : ∀ x, Real.arctan 4 < x →
      bandLevel x = -(3 * (Real.pi - x)) / (Real.pi - Real.arctan 4) :=
    fun x hx => by rw [bandLevel, if_pos (by linarith)]
  have hr : ∀ x, Real.arctan 4 < x → -3 < bandLevel x := fun x hx => by
    rw [hpos x hx, lt_div_iff₀ hd]
    linarith
  have hl : ∀ x, x < -Real.arctan 4 → bandLevel x < 3 := fun x hx => by
    rw [hneg x hx, div_lt_iff₀ hd]
    linarith
  have hmid : ∀ x, -Real.arctan 4 ≤ x → x ≤ Real.arctan 4 →
      -(63 / 128) ≤ 63 / 128 * (x / Real.arctan 4) ∧ 63 / 128 * (x / Real.arctan 4) ≤ 63 / 128 := by
    intro x h1 h2
    have i1 : -1 ≤ x / Real.arctan 4 := by rw [le_div_iff₀ h4]; linarith
    have i2 : x / Real.arctan 4 ≤ 1 := by rw [div_le_iff₀ h4]; linarith
    constructor <;> linarith
  simp only [socketParam]
  split_ifs with a1 b1 b1' b2 a2 b2 a3 b3
  all_goals try linarith
  · rw [hpos a a1, hpos b b1]
    have := (div_lt_div_iff_of_pos_right hd).2 (show -(3 * (Real.pi - a)) < -(3 * (Real.pi - b)) by
      linarith)
    linarith
  · linarith [hl a (by linarith), hr b (by linarith)]
  · rw [hneg a (by linarith), hneg b (by linarith)]
    have := (div_lt_div_iff_of_pos_right hd).2 (show 3 * (Real.pi + a) < 3 * (Real.pi + b) by
      linarith)
    linarith
  · linarith [hl a (by linarith), (hmid b (by linarith) (by linarith)).1]
  · linarith [hr b (by linarith), (hmid a (by linarith) (by linarith)).2]
  · have := div_lt_div_of_pos_right hab h4
    linarith

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan)

/-- The fronts of the sweep over given imaginary coordinates `B`: up to the time `0` the pushed
face, then straight to the pulled front, then straight to the front of the corner at `X₀`. -/
def stretch (e X₀ u a : ℝ) (B : ℝ × ℝ) : ℝ × ℝ :=
  if u ≤ 0 then loopFront P.scale P.len e ((u + 1) / 4) a B
  else if u ≤ 1 then (1 - u) • loopFront P.scale P.len e (1 / 4) a B +
    u • pulledFront P.scale P.len e (X₀ / (8 * P.len)) a
  else (2 - u) • pulledFront P.scale P.len e (X₀ / (8 * P.len)) a +
    (u - 1) • P.cornerPlaces (socketParam a) X₀

end PlumbedDiscs.CornerPlan

end DiscEmbedding
