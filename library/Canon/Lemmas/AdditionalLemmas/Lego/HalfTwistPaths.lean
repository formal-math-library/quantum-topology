/-
What the half twist and the twists of the collars do to the seams of the pair of pants.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PantsPaths
import Canon.Lemmas.FurtherTheory.LegoGraph.PantsTwists
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FurtherNotions.LegoGraph.SeamTurn
import Canon.Lemmas.StableMappingClass.Holed.Marking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The half twist and the classes of the seams

A full turn of the collar of a boundary circle adds a loop along the circle to each class of paths
which ends there.  The half twist carries the seam of the left hole to that of the right one.  As
its square is the product of full turns of the three collars, the image of the seam of the right
hole follows.

## Main definitions

* `AdditionalLemmas.Lego.PantsPaths.halfTwistMap`, `holeTurn`, `outerTurn`: the maps of the closed pair
  of pants.

## Main results

* `AdditionalLemmas.Lego.PantsPaths.mapClass_holeTurn`, `mapClass_outerTurn`: the collars.
* `AdditionalLemmas.Lego.PantsPaths.mapClass_halfTwist_leftOuter`, `mapClass_halfTwist_rightOuter`,
  `mapClass_halfTwist_leftRight`: the seams.
* `AdditionalLemmas.Lego.PantsPaths.mapClass_halfTwist_leftLoop`, `mapClass_halfTwist_rightLoop`,
  `mapClass_halfTwist_outerLoop`: the circles.
-/

open Metric Set Surface Surface.Planar
open Complex hiding mk
open Path.Homotopic.Quotient (mk)
open StableMappingClass (mapClass)

noncomputable section

namespace AdditionalLemmas.Lego.PantsPaths

variable {a z : ℂ}

/-! ### Turns of collars -/

theorem turn_hole_mem (ha : a = 1 ∨ a = -1) (θ : ℝ) (hz : z ∈ closedPants) :
    turn a θ (1 / 2) (3 / 5) z ∈ closedPants := by
  rcases le_total ‖z - a‖ (3 / 5) with h | h
  · refine mem_of_near ha ?_ (by rwa [norm_turn_sub])
    rw [norm_turn_sub]
    rcases ha with rfl | rfl
    exacts [(mem_closedPants.1 hz).2.2, by simpa using (mem_closedPants.1 hz).2.1]
  · rwa [turn_of_ge (by norm_num) h]

theorem turn_outer_mem (θ : ℝ) (hz : z ∈ closedPants) :
    exp ((-θ : ℝ) * I) * turn 0 θ (8 / 5) 2 z ∈ closedPants := by
  rcases le_total ‖z‖ (8 / 5) with h | h
  · rw [turn_of_le (by norm_num) (by rwa [sub_zero]), zero_add, sub_zero, mul_left_comm, ← exp_add]
    simpa using hz
  · have h' := norm_turn_sub 0 θ (8 / 5) 2 z
    rw [sub_zero, sub_zero] at h'
    refine mem_of_far ?_ ?_ <;> rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, h']
    exacts [h, (mem_closedPants.1 hz).1]

theorem continuous_turn_family {X : Type*} [TopologicalSpace X] (a : ℂ) (r s : ℝ) {θ : X → ℝ}
    (hθ : Continuous θ) {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x => turn a (θ x) r s (f x) := by
  have := continuous_profile r s
  unfold turn
  fun_prop

/-- The turn of the collar of the hole about `a = ±1` by the angle `θ`. -/
def holeTurn (ha : a = 1 ∨ a = -1) (θ : ℝ) : C(closedPants, closedPants) :=
  ⟨fun z => ⟨turn a θ (1 / 2) (3 / 5) z, turn_hole_mem ha θ z.2⟩,
    ((continuous_turn a θ _ _).comp continuous_subtype_val).subtype_mk _⟩

/-- The turn of the collar of the outer circle by a full angle `θ`. -/
def outerTurn {θ : ℝ} (hθ : exp (θ * I) = 1) : C(closedPants, closedPants) :=
  ⟨fun z => ⟨turn 0 θ (8 / 5) 2 z, by
    have h := turn_outer_mem θ z.2
    rwa [ofReal_neg, neg_mul, exp_neg, hθ, inv_one, one_mul] at h⟩,
    ((continuous_turn 0 θ _ _).comp continuous_subtype_val).subtype_mk _⟩

/-- **A full turn of the collar of a hole** puts a loop around the hole before each class of paths
from its circle to the outside of the collar. -/
theorem mapClass_holeTurn (ha : a = 1 ∨ a = -1) {θ : ℝ} {p q : closedPants}
    (hp : ‖(p : ℂ) - a‖ ≤ 1 / 2) (hq : 3 / 5 ≤ ‖(q : ℂ) - a‖)
    (hs : sphere a ‖(p : ℂ) - a‖ ⊆ closedPants) (hθ : a + (p - a) * exp ((θ : ℝ) * I) = p)
    (hp' : holeTurn ha θ p = p) (hq' : holeTurn ha θ q = q) (P : Path.Homotopic.Quotient p q) :
    mapClass (holeTurn ha θ) hp' hq' P = (mk (arc a θ hs hθ)).symm.trans P := by
  induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
  let G : C(unitInterval × unitInterval, closedPants) :=
    ⟨fun x => ⟨turn a (θ * x.2) (1 / 2) (3 / 5) (γ x.1), turn_hole_mem ha _ (γ x.1).2⟩,
      (continuous_turn_family a _ _ (by fun_prop) (by fun_prop)).subtype_mk _⟩
  have h := Path.Homotopic.of_square G γ (Path.refl q) (arc a θ hs hθ)
    ((γ.map (holeTurn ha θ).continuous).cast hp'.symm hq'.symm) (fun t => Subtype.ext ?_)
    (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_)
  · have h' := Path.Homotopic.Quotient.eq.2 h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_trans] at h'
    change mk ((γ.map (holeTurn ha θ).continuous).cast hp'.symm hq'.symm) = _
    rw [h', Path.Homotopic.Quotient.symm_trans_trans]
  · change (γ t : ℂ) = turn a (θ * (0 : ℝ)) (1 / 2) (3 / 5) (γ t)
    simp [turn]
  · change (q : ℂ) = turn a (θ * t) (1 / 2) (3 / 5) (γ 1)
    rw [γ.target, turn_of_ge (by norm_num) hq]
  · change _ = turn a (θ * t) (1 / 2) (3 / 5) (γ 0)
    rw [γ.source, turn_of_le (by norm_num) hp, arc_apply]
  · change turn a θ (1 / 2) (3 / 5) (γ t) = turn a (θ * (1 : ℝ)) (1 / 2) (3 / 5) (γ t)
    rw [mul_one]

/-- **A full turn of the collar of the outer circle** puts a loop along this circle behind each
class of paths from the inside of the collar to the circle. -/
theorem mapClass_outerTurn {θ : ℝ} (hθ : exp (θ * I) = 1) {p q : closedPants}
    (hp : ‖(p : ℂ)‖ ≤ 8 / 5) (hq : 2 ≤ ‖(q : ℂ)‖)
    (hs : sphere 0 ‖(q : ℂ) - 0‖ ⊆ closedPants) (hθ' : 0 + (q - 0) * exp ((-θ : ℝ) * I) = q)
    (hp' : outerTurn hθ p = p) (hq' : outerTurn hθ q = q) (P : Path.Homotopic.Quotient p q) :
    mapClass (outerTurn hθ) hp' hq' P = P.trans (mk (arc 0 (-θ) hs hθ')) := by
  induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
  let G : C(unitInterval × unitInterval, closedPants) :=
    ⟨fun x => ⟨exp ((-(θ * x.2) : ℝ) * I) * turn 0 (θ * x.2) (8 / 5) 2 (γ x.1),
      turn_outer_mem _ (γ x.1).2⟩,
      (Continuous.mul (by fun_prop)
        (continuous_turn_family 0 _ _ (by fun_prop) (by fun_prop))).subtype_mk _⟩
  have h := Path.Homotopic.of_square G γ (arc 0 (-θ) hs hθ') (Path.refl p)
    ((γ.map (outerTurn hθ).continuous).cast hp'.symm hq'.symm) (fun t => Subtype.ext ?_)
    (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_)
  · have h' := Path.Homotopic.Quotient.eq.2 h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at h'
    rw [h']
    rfl
  · change (γ t : ℂ) = exp ((-(θ * (0 : ℝ)) : ℝ) * I) * turn 0 (θ * (0 : ℝ)) (8 / 5) 2 (γ t)
    simp [turn]
  · change _ = exp ((-(θ * t) : ℝ) * I) * turn 0 (θ * t) (8 / 5) 2 (γ 1)
    rw [γ.target, turn_of_ge (by norm_num) (by rwa [sub_zero]), arc_apply, zero_add, sub_zero,
      mul_comm, neg_mul]
  · change (p : ℂ) = exp ((-(θ * t) : ℝ) * I) * turn 0 (θ * t) (8 / 5) 2 (γ 0)
    rw [γ.source, turn_of_le (by norm_num) (by rwa [sub_zero]), zero_add, sub_zero, mul_left_comm,
      ← exp_add]
    simp
  · change turn 0 θ (8 / 5) 2 (γ t) =
      exp ((-(θ * (1 : ℝ)) : ℝ) * I) * turn 0 (θ * (1 : ℝ)) (8 / 5) 2 (γ t)
    rw [mul_one, ofReal_neg, neg_mul, exp_neg, hθ, inv_one, one_mul]

/-! ### The half twist -/

theorem halfTwist_mem (hz : z ∈ closedPants) : halfTwist z ∈ closedPants := by
  have h := turn_outer_mem Real.pi
    (turn_hole_mem (.inr rfl) (-Real.pi) (turn_hole_mem (.inl rfl) (-Real.pi) hz))
  rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one, neg_one_mul] at h
  obtain ⟨h0, h1, h2⟩ := mem_closedPants.1 h
  rw [← norm_neg, neg_neg] at h0
  rw [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg] at h1
  rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm] at h2
  exact mem_closedPants.2 ⟨h0, h2, h1⟩

/-- The half twist on the closed pair of pants. -/
def halfTwistMap : C(closedPants, closedPants) :=
  ⟨fun z => ⟨halfTwist z, halfTwist_mem z.2⟩,
    (halfTwistHomeo.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem halfTwistMap_left : halfTwistMap left = right :=
  Subtype.ext halfTwist_leftPoint

theorem halfTwistMap_right : halfTwistMap right = left :=
  Subtype.ext halfTwist_rightPoint

theorem halfTwistMap_outer : halfTwistMap outer = outer :=
  Subtype.ext halfTwist_outerPoint

/-- Points of the seam of the left hole are not in the collar of the right one. -/
theorem le_norm_leftOuter_sub_one (t : unitInterval) : 3 / 5 ≤ ‖(leftOuter t : ℂ) - 1‖ := by
  have := (abs_le.1 (abs_re_le_norm ((leftOuter t : ℂ) - 1))).1
  rw [sub_re, (leftOuter_re_im t).1, one_re] at this
  linarith [t.2.2]

/-- The half twist carries the seam of the left hole into the right half of the pair of pants. -/
theorem halfTwist_leftOuter_mem (t : unitInterval) : halfTwist (leftOuter t) ∈ slitHalf 1 1 := by
  obtain ⟨hre, him⟩ := leftOuter_re_im t
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hfar := le_norm_leftOuter_sub_one t
  obtain ⟨k0, -, -⟩ := mem_closedPants.1 (leftOuter t).2
  obtain ⟨h0, -, h2⟩ := mem_closedPants.1 (halfTwist_mem (leftOuter t).2)
  set z : ℂ := ((leftOuter t : closedPants) : ℂ)
  refine ⟨h0, h2, ?_, ?_⟩
  · rw [one_mul, halfTwist, Function.comp_apply, Function.comp_apply,
      turn_of_ge (by norm_num) hfar]
    rcases le_total ‖z - -1‖ (3 / 5) with h | h
    · -- near the left hole
      have hw := norm_turn_sub (-1) (-Real.pi) (1 / 2) (3 / 5) z
      set w := turn (-1) (-Real.pi) (1 / 2) (3 / 5) z
      have h3 := re_le_norm (w - -1)
      have h4 := norm_add_le (w - -1) (-1)
      rw [sub_add_cancel, norm_neg, norm_one] at h4
      rw [sub_re, neg_re, one_re] at h3
      rw [turn_pi_of_le (by linarith), neg_re]
      linarith
    rw [turn_of_ge (a := -1) (by norm_num) h]
    rcases le_total ‖z‖ (8 / 5) with h' | h'
    · rw [turn_pi_of_le h', neg_re, hre]
      linarith
    -- near the outer circle
    have hprof : profile (8 / 5) 2 ‖z‖ = 5 / 2 * (2 - ‖z‖) := by
      rw [profile, show (2 - ‖z‖) / (2 - 8 / 5) = 5 / 2 * (2 - ‖z‖) by ring,
        min_eq_right (by linarith), max_eq_right (by linarith)]
    have hn : ‖z‖ ^ 2 = (t - 1 : ℝ) ^ 2 + (-(1 + 3 * t : ℝ) / 2) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, hre, him]
      ring
    have hpi := Real.pi_pos
    rw [turn, zero_add, sub_zero, hprof, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hre, him]
    set φ : ℝ := Real.pi * (5 / 2 * (2 - ‖z‖)) with hφ
    have hφ0 : 0 ≤ φ := mul_nonneg hpi.le (by linarith)
    have hφ1 : φ ≤ Real.pi := mul_le_of_le_one_right hpi.le (by linarith)
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφ1
    rcases le_total φ (Real.pi / 2) with hle | hle
    · have h1 := Real.mul_le_sin hφ0 hle
      rw [hφ, show 2 / Real.pi * (Real.pi * (5 / 2 * (2 - ‖z‖))) = 5 * (2 - ‖z‖) by
        field_simp, ← hφ] at h1
      have h2 : 9 / 5 ≤ ‖z‖ := by
        by_contra hlt
        push Not at hlt
        have : Real.pi / 2 < φ := by
          rw [hφ]
          nlinarith
        linarith
      have h3 : ‖z‖ ≤ 1 + t := by
        have : (1 - t : ℝ) ≤ 8 / 9 := by
          by_contra hlt
          push Not at hlt
          nlinarith
        nlinarith
      have h4 := Real.cos_le_one φ
      nlinarith
    · have h1 := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith)
      nlinarith
  · rw [one_mul]
    exact (FurtherNotions.LegoGraph.halfTwist_lower (by rw [him]; linarith)).2 hfar

/-- **The half twist carries the seam of the left hole to that of the right one.** -/
theorem mapClass_halfTwist_leftOuter :
    mapClass halfTwistMap halfTwistMap_left halfTwistMap_outer (mk leftOuter) = mk rightOuter :=
  Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_slitHalf (.inl rfl) (.inl rfl)
    halfTwist_leftOuter_mem fun t => (rightOuter_mem (.inl rfl) t).1)

/-- A full turn backwards. -/
theorem arc_neg (c : ℂ) (θ : ℝ) {p : closedPants} (h : sphere c ‖(p : ℂ) - c‖ ⊆ closedPants)
    (hp : c + (p - c) * exp (θ * I) = p) (hp' : c + (p - c) * exp ((-θ : ℝ) * I) = p) :
    arc c (-θ) h hp' = (arc c θ h hp).symm := by
  ext t
  have e : (p - c) * exp (θ * I) = p - c := eq_sub_of_add_eq' hp
  have e' : exp ((θ * (1 - t) : ℝ) * I) = exp (θ * I) * exp ((-θ * t : ℝ) * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  rw [Path.symm_apply, Function.comp_apply, arc_apply, arc_apply, unitInterval.coe_symm_eq, e',
    ← mul_assoc, e]

theorem exp_neg_two_pi : exp ((-(2 * Real.pi) : ℝ) * I) = 1 := by
  rw [ofReal_neg, neg_mul, exp_neg, exp_two_pi, inv_one]

/-- **The half twist and the seam of the right hole.** -/
theorem mapClass_halfTwist_rightOuter :
    mapClass halfTwistMap halfTwistMap_right halfTwistMap_outer (mk rightOuter) =
      (mk leftLoop).trans ((mk leftOuter).trans (mk outerLoop).symm) := by
  have ho : 3 / 5 ≤ ‖(outer : ℂ) - -1‖ := by
    have := norm_sub_norm_le (outer : ℂ) (-1)
    rw [norm_neg, norm_one, norm_outer] at this
    linarith
  have hl : ‖(left : ℂ)‖ ≤ 8 / 5 := by
    have := norm_add_le ((left : ℂ) - -1) (-1)
    rw [sub_add_cancel, norm_left, norm_neg, norm_one] at this
    linarith
  -- the turns of the collars
  set A := holeTurn (a := -1) (.inr rfl) (-(2 * Real.pi))
  set B := outerTurn exp_two_pi
  have hA : A left = left := Subtype.ext (by
    change turn (-1) (-(2 * Real.pi)) (1 / 2) (3 / 5) left = left
    rw [turn_of_le (by norm_num) norm_left.le, exp_neg_two_pi]
    ring)
  have hA' : A outer = outer := Subtype.ext (turn_of_ge (by norm_num) ho)
  have hB : B left = left := Subtype.ext (by
    change turn 0 (2 * Real.pi) (8 / 5) 2 left = left
    rw [turn_of_le (by norm_num) (by rwa [sub_zero]), exp_two_pi]
    ring)
  have hB' : B outer = outer :=
    Subtype.ext (turn_of_ge (by norm_num) (by rw [sub_zero, norm_outer]))
  have h1 := mapClass_holeTurn (.inr rfl) norm_left.le ho (sphere_subset (.inr rfl) norm_left)
    (by rw [exp_neg_two_pi]; ring) hA hA' (mk leftOuter)
  have h2 := mapClass_outerTurn exp_two_pi hl norm_outer.ge
    (sphere_subset_outer (by rw [sub_zero, norm_outer]))
    (by rw [exp_neg_two_pi]; ring) hB hB' ((mk leftLoop).trans (mk leftOuter))
  rw [arc_neg (-1) (2 * Real.pi) _ (by rw [exp_two_pi]; ring), Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_symm_eq] at h1
  rw [arc_neg 0 (2 * Real.pi) _ (by rw [exp_two_pi]; ring), Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at h2
  refine Eq.trans ?_ h2
  rw [← mapClass_halfTwist_leftOuter]
  refine Eq.trans ?_ (congrArg (mapClass B hB hB') h1)
  let γ := (leftOuter.map halfTwistMap.continuous).cast halfTwistMap_left.symm
    halfTwistMap_outer.symm
  let δ := (leftOuter.map A.continuous).cast hA.symm hA'.symm
  change mk ((γ.map halfTwistMap.continuous).cast halfTwistMap_right.symm halfTwistMap_outer.symm) =
    mk ((δ.map B.continuous).cast hB.symm hB'.symm)
  congr 1
  ext t
  change halfTwist (halfTwist (leftOuter t)) =
    turn 0 (2 * Real.pi) (8 / 5) 2 (turn (-1) (-(2 * Real.pi)) (1 / 2) (3 / 5) (leftOuter t))
  rw [FurtherTheory.PantsTwists.halfTwist_halfTwist,
    turn_of_ge (a := 1) (by norm_num) (le_norm_leftOuter_sub_one t)]

/-- The half twist carries the left hole to the right one. -/
theorem mapClass_halfTwist_leftLoop :
    mapClass halfTwistMap halfTwistMap_left halfTwistMap_left (mk leftLoop) = mk rightLoop := by
  refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
  change halfTwist (-1 + (left - -1) * exp ((2 * Real.pi * t : ℝ) * I)) =
    1 + (right - 1) * exp ((2 * Real.pi * t : ℝ) * I)
  rw [halfTwist_left (by
    rw [neg_add_cancel_comm, norm_mul, norm_exp_ofReal_mul_I, norm_left, mul_one]), coe_left,
    coe_right]
  ring

/-- The half twist carries the right hole to the left one. -/
theorem mapClass_halfTwist_rightLoop :
    mapClass halfTwistMap halfTwistMap_right halfTwistMap_right (mk rightLoop) = mk leftLoop := by
  refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
  change halfTwist (1 + (right - 1) * exp ((2 * Real.pi * t : ℝ) * I)) =
    -1 + (left - -1) * exp ((2 * Real.pi * t : ℝ) * I)
  rw [halfTwist_right (by
    rw [add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, norm_right, mul_one]), coe_left,
    coe_right]
  ring

/-- The half twist keeps the outer circle. -/
theorem mapClass_halfTwist_outerLoop :
    mapClass halfTwistMap halfTwistMap_outer halfTwistMap_outer (mk outerLoop) = mk outerLoop :=
  StableMappingClass.mapClass_eq_self _ _ (fun t => Subtype.ext (halfTwist_outer (by
    rw [outerLoop, arc_apply, zero_add, sub_zero, norm_mul, norm_exp_ofReal_mul_I, norm_outer,
      mul_one]))) _ _

/-- **The half twist and the seam between the holes.** -/
theorem mapClass_halfTwist_leftRight :
    mapClass halfTwistMap halfTwistMap_left halfTwistMap_right (mk leftRight) =
      (mk rightLoop).trans (mk leftRight).symm := by
  have h : mk leftRight = (mk leftOuter).trans (mk rightOuter).symm := by
    rw [← mk_leftRight_trans, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [h, StableMappingClass.mapClass_trans _ _ halfTwistMap_outer,
    StableMappingClass.mapClass_symm, mapClass_halfTwist_leftOuter, mapClass_halfTwist_rightOuter,
    mk_outerLoop]
  simp only [Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm_trans]

end AdditionalLemmas.Lego.PantsPaths
