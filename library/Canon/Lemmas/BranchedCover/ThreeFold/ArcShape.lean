/-
The shape of the arcs that replace the fixed lines, and the profile which places them.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Pillow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The new arcs in the coordinates of a tube

Surgery along a folded tube replaces the two fixed lines, inside `|z| ≤ 1`, by two arcs.  Upstairs
they are chosen as the regular smooth curves `l ↦ (turn l, ± depth l)` in the plane `im z = 0`:
`turn` is flat at `0` and `1`, where `depth = 1`, so they continue the fixed lines `t = 0`,
`t = 1/2` smoothly, and turn over from one to the other in between.  The pillow of the profile
`arcProfile` then has its fixed lines where exchanging the two angles puts these arcs in the
pillow of the profile `(1 + s)/2`.

## Main definitions

* `BranchedCover.arcTurn`, `BranchedCover.arcDepth`, `BranchedCover.arcProfile`,
  `BranchedCover.midProfile`.

## Main results

* `BranchedCover.isPillowProfile_arcProfile`, `BranchedCover.isPillowProfile_midProfile`.
* `BranchedCover.arcProfile_sq`: the defining relation.
* `BranchedCover.deriv_arcTurn_ne_zero_or`: the arcs are regular.
-/

open Set Function Topology Real
open scoped ContDiff

noncomputable section

namespace BranchedCover

/-- The smooth transition is symmetric about `1/2`. -/
theorem smoothTransition_one_sub (x : ℝ) :
    smoothTransition (1 - x) = 1 - smoothTransition x := by
  have h := smoothTransition.pos_denom x
  simp only [smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp
  ring

/-- The glue function is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_expNegInvGlue : StrictMonoOn expNegInvGlue (Ici 0) := fun x hx y _ hxy => by
  have hy0 : 0 < y := lt_of_le_of_lt hx hxy
  rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx0
  · simpa using expNegInvGlue.pos_of_pos hy0
  · simp only [expNegInvGlue, not_le.2 hx0, not_le.2 hy0, if_false]
    exact Real.exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ hy0 hx0).2 hxy))

/-- The smooth transition is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_smoothTransition : StrictMonoOn smoothTransition (Icc 0 1) :=
  fun x hx y hy hxy => by
    have h1 : expNegInvGlue x * expNegInvGlue (1 - y) < expNegInvGlue y * expNegInvGlue (1 - x) :=
      calc expNegInvGlue x * expNegInvGlue (1 - y)
          ≤ expNegInvGlue x * expNegInvGlue (1 - x) :=
            mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) (expNegInvGlue.nonneg _)
        _ < expNegInvGlue y * expNegInvGlue (1 - x) := mul_lt_mul_of_pos_right
            (strictMonoOn_expNegInvGlue hx.1 hy.1 hxy)
            (expNegInvGlue.pos_of_pos (by linarith [hy.2]))
    rw [smoothTransition, smoothTransition,
      div_lt_div_iff₀ (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
    linear_combination h1

/-- The angle, in turns, of an arc. -/
def arcTurn (l : ℝ) : ℝ := smoothTransition l / 2

/-- The distance from the core of an arc. -/
def arcDepth (l : ℝ) : ℝ := 1 / 2 + 2 * (l - 1 / 2) ^ 2

/-- The profile `(1 + s) / 2`. -/
def midProfile (s : ℝ) : ℝ := (1 + s) / 2

/-- The coordinate along the pillow of a point of the upper half of an arc. -/
def arcPosition (l : ℝ) : ℝ := cos (2 * π * arcTurn l) * midProfile (arcDepth l ^ 2)

/-- The profile whose fixed lines become the arcs. -/
def arcProfile (s : ℝ) : ℝ := arcDepth (invFunOn arcPosition (Icc 0 (1 / 2)) (Real.sqrt s))

/-- The middle profile is a profile. -/
theorem isPillowProfile_midProfile : IsPillowProfile midProfile where
  continuousOn := by unfold midProfile; fun_prop
  pos s hs := by unfold midProfile; linarith [hs.1]
  strictMonoOn := fun a _ b _ hab => by unfold midProfile; linarith
  map_one := by norm_num [midProfile]

/-- The depth is positive. -/
theorem arcDepth_pos (l : ℝ) : 0 < arcDepth l := by unfold arcDepth; positivity

/-- The depth is at most one exactly on `[0, 1]`. -/
theorem arcDepth_le_one_iff (l : ℝ) : arcDepth l ≤ 1 ↔ l ∈ Icc (0 : ℝ) 1 := by
  unfold arcDepth
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨h0, h1⟩; nlinarith

/-- The depth is strictly decreasing up to the middle. -/
theorem strictAntiOn_arcDepth : StrictAntiOn arcDepth (Icc 0 (1 / 2)) := fun a _ b hb hab => by
  unfold arcDepth; nlinarith [hb.2]

/-- The position is continuous. -/
theorem continuous_arcPosition : Continuous arcPosition :=
  (Real.continuous_cos.comp (continuous_const.mul (smoothTransition.continuous.div_const 2))).mul
    (by unfold midProfile arcDepth; fun_prop)

/-- The position falls strictly from `1` to `0` over the first half of an arc. -/
theorem strictAntiOn_arcPosition : StrictAntiOn arcPosition (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have h1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hmid : smoothTransition (1 / 2) = 1 / 2 := by
    have := smoothTransition_one_sub (1 / 2)
    norm_num at this
    linarith
  have ht : ∀ c ∈ Icc (0 : ℝ) (1 / 2), 2 * π * arcTurn c ∈ Icc 0 (π / 2) := fun c hc => by
    have := smoothTransition.monotone hc.2
    rw [hmid] at this
    constructor <;> unfold arcTurn <;> nlinarith [Real.pi_pos, smoothTransition.nonneg c]
  have hsub : Icc (0 : ℝ) (π / 2) ⊆ Icc 0 π := Icc_subset_Icc le_rfl (by linarith [pi_pos])
  have hcos : cos (2 * π * arcTurn b) < cos (2 * π * arcTurn a) := by
    refine Real.strictAntiOn_cos (hsub (ht a ha)) (hsub (ht b hb)) ?_
    have := strictMonoOn_smoothTransition (h1 ha) (h1 hb) hab
    unfold arcTurn
    nlinarith [Real.pi_pos]
  have hcb : 0 ≤ cos (2 * π * arcTurn b) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [(ht b hb).1, pi_pos], (ht b hb).2⟩
  have hd := strictAntiOn_arcDepth ha hb hab
  have hd2 : arcDepth b ^ 2 ≤ arcDepth a ^ 2 := pow_le_pow_left₀ (arcDepth_pos b).le hd.le 2
  have hma : 0 < midProfile (arcDepth a ^ 2) := by unfold midProfile; positivity
  calc arcPosition b ≤ cos (2 * π * arcTurn b) * midProfile (arcDepth a ^ 2) :=
        mul_le_mul_of_nonneg_left (by unfold midProfile; linarith) hcb
    _ < arcPosition a := mul_lt_mul_of_pos_right hcos hma

/-- The position at the start. -/
theorem arcPosition_zero : arcPosition 0 = 1 := by
  norm_num [arcPosition, arcTurn, smoothTransition.zero, midProfile, arcDepth]

/-- The position in the middle. -/
theorem arcPosition_half : arcPosition (1 / 2) = 0 := by
  have hmid : smoothTransition (1 / 2) = 1 / 2 := by
    have := smoothTransition_one_sub (1 / 2)
    norm_num at this
    linarith
  rw [arcPosition, arcTurn, hmid, show 2 * π * (1 / 2 / 2) = π / 2 by ring, cos_pi_div_two,
    zero_mul]

/-- The position at the reflected parameter. -/
theorem arcPosition_one_sub (l : ℝ) : arcPosition (1 - l) = -arcPosition l := by
  have hd : arcDepth (1 - l) = arcDepth l := by unfold arcDepth; ring
  rw [arcPosition, arcPosition, hd, show 2 * π * arcTurn (1 - l) = π - 2 * π * arcTurn l by
    rw [arcTurn, arcTurn, smoothTransition_one_sub]; ring, cos_pi_sub, neg_mul]

/-- Every position in `[0, 1]` is taken. -/
theorem exists_arcPosition_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ l ∈ Icc (0 : ℝ) (1 / 2), arcPosition l = x := by
  have h : x ∈ Icc (arcPosition (1 / 2)) (arcPosition 0) := by
    rwa [arcPosition_zero, arcPosition_half]
  exact intermediate_value_Icc' (by norm_num) continuous_arcPosition.continuousOn h

/-- The defining relation of the profile. -/
theorem arcProfile_sq {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 2)) :
    arcProfile (arcPosition l ^ 2) = arcDepth l := by
  have h0 : 0 ≤ arcPosition l := arcPosition_half ▸
    strictAntiOn_arcPosition.antitoneOn hl (right_mem_Icc.2 (by norm_num)) hl.2
  rw [arcProfile, Real.sqrt_sq h0]
  exact congrArg arcDepth (strictAntiOn_arcPosition.injOn.leftInvOn_invFunOn hl)

/-- The inverse of the position is continuous. -/
theorem continuousOn_invFunOn_arcPosition :
    ContinuousOn (invFunOn arcPosition (Icc 0 (1 / 2))) (Icc 0 1) := by
  have hc : CompactSpace ↥(Icc (0 : ℝ) (1 / 2)) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hmaps : ∀ l ∈ Icc (0 : ℝ) (1 / 2), arcPosition l ∈ Icc (0 : ℝ) 1 := fun l hl =>
    ⟨arcPosition_half ▸ strictAntiOn_arcPosition.antitoneOn hl (right_mem_Icc.2 (by norm_num)) hl.2,
      arcPosition_zero ▸ strictAntiOn_arcPosition.antitoneOn (left_mem_Icc.2 (by norm_num)) hl hl.1⟩
  let π' : ↥(Icc (0 : ℝ) (1 / 2)) → ↥(Icc (0 : ℝ) 1) := fun l => ⟨arcPosition l, hmaps l l.2⟩
  have hπ : Continuous π' := (continuous_arcPosition.comp continuous_subtype_val).subtype_mk _
  have hsurj : Surjective π' := fun x => by
    obtain ⟨l, hl, hlx⟩ := exists_arcPosition_eq x.2
    exact ⟨⟨l, hl⟩, Subtype.ext hlx⟩
  rw [continuousOn_iff_continuous_domRestrict,
    (hπ.isClosedMap.isQuotientMap hπ hsurj).continuous_iff]
  exact continuous_subtype_val.congr fun l =>
    (strictAntiOn_arcPosition.injOn.leftInvOn_invFunOn l.2).symm

/-- The arc profile is a profile. -/
theorem isPillowProfile_arcProfile : IsPillowProfile arcProfile where
  continuousOn := by
    have h : ContinuousOn (fun s => invFunOn arcPosition (Icc 0 (1 / 2)) (Real.sqrt s))
        (Icc 0 1) :=
      continuousOn_invFunOn_arcPosition.comp Real.continuous_sqrt.continuousOn fun s hs =>
        ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.2 hs.2⟩
    exact (by unfold arcDepth; fun_prop : Continuous arcDepth).comp_continuousOn h
  pos s _ := arcDepth_pos _
  strictMonoOn s hs t ht hst := by
    obtain ⟨a, ha, has⟩ := exists_arcPosition_eq (x := Real.sqrt s)
      ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.2 hs.2⟩
    obtain ⟨b, hb, hbt⟩ := exists_arcPosition_eq (x := Real.sqrt t)
      ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.2 ht.2⟩
    have hba : b < a := (strictAntiOn_arcPosition.lt_iff_gt ha hb).1
      (by rw [has, hbt]; exact Real.sqrt_lt_sqrt hs.1 hst)
    have key := strictAntiOn_arcDepth hb ha hba
    rwa [← arcProfile_sq ha, ← arcProfile_sq hb, has, hbt, Real.sq_sqrt hs.1,
      Real.sq_sqrt ht.1] at key
  map_one := by
    have := arcProfile_sq (l := 0) (left_mem_Icc.2 (by norm_num))
    rw [arcPosition_zero, one_pow] at this
    rw [this]; norm_num [arcDepth]

/-- The arcs are regular: the turn or the depth moves at every parameter. -/
theorem deriv_arcTurn_ne_zero_or (l : ℝ) : deriv arcTurn l ≠ 0 ∨ deriv arcDepth l ≠ 0 := by
  rcases eq_or_ne l (1 / 2) with rfl | hl
  · refine .inl ?_
    have hg : HasDerivAt expNegInvGlue (exp (-(1 / 2 : ℝ)⁻¹) * -(-((1 / 2 : ℝ) ^ 2)⁻¹)) (1 / 2) :=
      ((hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg.exp).congr_of_eventuallyEq <| by
        filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        simp [expNegInvGlue, not_le.2 hx]
    set d := exp (-(1 / 2 : ℝ)⁻¹) * -(-((1 / 2 : ℝ) ^ 2)⁻¹)
    have hd : 0 < d := mul_pos (exp_pos _) (by norm_num)
    have he : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
    have hh : HasDerivAt (fun x => expNegInvGlue (1 - x)) (-d) (1 / 2) := by
      have h := (show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num) ▸ hg
      exact (h.comp (1 / 2 : ℝ) ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1)).congr_deriv (by ring)
    have hT : HasDerivAt arcTurn _ (1 / 2) :=
      ((hg.div (hg.add hh) (smoothTransition.pos_denom _).ne').div_const 2)
    rw [hT.deriv]
    simp only [Pi.add_apply, sub_half, add_neg_cancel, mul_zero, sub_zero]
    positivity
  · refine .inr ?_
    have hD : HasDerivAt arcDepth (4 * (l - 1 / 2)) l := by
      have h := ((((hasDerivAt_id' l).sub_const (1 / 2 : ℝ)).pow 2).const_mul 2).const_add (1 / 2 : ℝ)
      exact h.congr_deriv (by norm_num; ring)
    rw [hD.deriv]
    intro h
    exact hl (by linarith)

/-- The turn is smooth. -/
theorem contDiff_arcTurn : ContDiff ℝ ∞ arcTurn := smoothTransition.contDiff.div_const 2

/-- The depth is smooth. -/
theorem contDiff_arcDepth : ContDiff ℝ ∞ arcDepth := by unfold arcDepth; fun_prop

end BranchedCover
