/-
Tests for balanced tangles, braids and their isotopies.
-/
import Canon.Knot.BalancedTangle
import Canon.Lemmas.FurtherTheory.TangleClosure.SlideUnique
import Canon.Lemmas.FurtherTheorems.BraidDetection.IsotopicBraids
import Canon.Lemmas.RefinedNotions.BalancedTangle.RelBoundary
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for balanced tangles

Vertical strands are oriented braids with matched ends; a braid has no closed component and is
monotone.  A strand with a turn is isotopic to a braid without being one; a cup under a cap is
neither oriented nor isotopic to a braid.  Isotopy lets the ends move, in their order, and isotopy
relative to the boundary does not, although it may move the inner points; it is an equivalence
relation, and it tells a circle around the axis from a circle beside it.  Every tangle is isotopic
to one whose ends are `n` evenly spaced points of the real axis at the bottom and the same points at
the top.

The half twist of two strands is not isotopic to vertical strands.  Tangles with the same ends are
isotopic exactly when they are so relative to the boundary, and tangles with ends on the real axis
exactly when they are isotopic through such tangles.  A tangle is isotopic to a braid exactly when
it is so relative to the boundary, and a motion in which ends pass each other makes no further
tangle a braid.
-/

namespace Knot

open Set Metric FurtherTheory.TangleClosure
open scoped ContDiff

namespace BalancedTangle

namespace BalancedTangleSanity

noncomputable section

variable {n c : ℕ}

/-! ### The set of points and the ends -/

/-- The two ends of the arcs, indexed by the arc and the parameter `0` or `1`. -/
def endOf (T : BalancedTangle n c) (p : Fin n × Bool) : ℂ × ℝ :=
  T.arc p.1 (bif p.2 then 1 else 0)

/-- Different ends are different points. -/
theorem endOf_injective (T : BalancedTangle n c) : Function.Injective (endOf T) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hm : ∀ b : Bool, (bif b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
  obtain ⟨rfl, ht⟩ := T.arc_injective i j _ (hm a) _ (hm b) h
  cases a <;> cases b <;> simp at ht ⊢

/-- A point of a tangle outside the open cylinder is an end of an arc. -/
theorem mem_range_endOf (T : BalancedTangle n c) {p : ℂ × ℝ} (hp : p ∈ T.carrier)
    (hp' : p ∉ openCylinder) : p ∈ range (endOf T) := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨(i, false), by simp [endOf, ← h0]⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact ⟨(i, true), by simp [endOf, h1]⟩
    exact absurd (T.arc_mem_openCylinder i t ⟨h0, h1⟩) hp'
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact absurd (T.circle_mem_openCylinder j t) hp'

/-- The ends are points of the tangle in the end discs. -/
theorem endOf_mem (T : BalancedTangle n c) (p : Fin n × Bool) :
    endOf T p ∈ T.carrier ∧ endOf T p ∈ endDiscs := by
  obtain ⟨i, b⟩ := p
  refine ⟨Or.inl (mem_iUnion.2 ⟨i, bif b then 1 else 0, by cases b <;> simp, rfl⟩), ?_⟩
  cases b
  · exact T.arc_zero_mem i
  · exact T.arc_one_mem i

/-- The whole tangle lies in the cylinder. -/
theorem carrier_subset (T : BalancedTangle n c) : T.carrier ⊆ cylinder := by
  intro p hp
  by_cases h : p ∈ openCylinder
  · exact ⟨ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩
  · obtain ⟨q, rfl⟩ := mem_range_endOf T hp h
    obtain ⟨h1, h2⟩ := (endOf_mem T q).2
    exact ⟨ball_subset_closedBall h1, by rcases h2 with h2 | h2 <;> simp_all⟩

/-- Property. Exactly `n` points of a tangle lie at the bottom and exactly `n` at the top, all in
the open discs. -/
theorem ncard_levels (T : BalancedTangle n c) :
    {p ∈ T.carrier | p.2 = 0}.ncard = n ∧ {p ∈ T.carrier | p.2 = 1}.ncard = n := by
  have hout : ∀ u : ℝ, u = 0 ∨ u = 1 → {p ∈ T.carrier | p.2 = u} =
      endOf T '' {q | (endOf T q).2 = u} := by
    intro u hu
    ext p
    constructor
    · rintro ⟨hp, rfl⟩
      obtain ⟨q, rfl⟩ := mem_range_endOf T hp fun h => by
        have h' := h.2
        rcases hu with hu | hu <;> simp [hu] at h'
      exact ⟨q, rfl, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(endOf_mem T q).1, hq⟩
  rw [hout 0 (Or.inl rfl), hout 1 (Or.inr rfl), ncard_image_of_injective _ (endOf_injective T),
    ncard_image_of_injective _ (endOf_injective T)]
  have h0 : {q | (endOf T q).2 = 0}.ncard = n := T.balanced
  refine ⟨h0, ?_⟩
  have hc : {q | (endOf T q).2 = 1} = {q | (endOf T q).2 = 0}ᶜ := by
    ext q
    obtain ⟨-, h2⟩ := (endOf_mem T q).2
    rcases h2 with h2 | h2 <;> simp_all
  rw [hc, ncard_compl _ (toFinite _), h0, Nat.card_prod, Nat.card_fin]
  simp
  omega

/-- In a family of tangles on one strand there is one end in each disc, so that no order changes. -/
theorem keepsEndOrder_one (F : ℝ → BalancedTangle 1 c) : KeepsEndOrder F := by
  intro u v i j s hs t ht hh h
  have hend : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), (F u).arc i s ∈ (F u).carrier := fun i s hs =>
    Or.inl (mem_iUnion.2 ⟨i, s, by rcases hs with rfl | rfl <;> simp, rfl⟩)
  have hlev : ((F u).arc i s).2 = 0 ∨ ((F u).arc i s).2 = 1 := by
    rcases hs with rfl | rfl
    exacts [((F u).arc_zero_mem i).2, ((F u).arc_one_mem i).2]
  have h1 : {p ∈ (F u).carrier | p.2 = ((F u).arc i s).2}.ncard = 1 := by
    rcases hlev with h0 | h0 <;> rw [h0]
    exacts [(ncard_levels (F u)).1, (ncard_levels (F u)).2]
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  have e1 : (F u).arc i s = p := hp.subset ⟨hend i s hs, rfl⟩
  have e2 : (F u).arc j t = p := hp.subset ⟨hend j t ht, hh.symm⟩
  exact absurd (e1 ▸ e2 ▸ h) (not_precedes_self _)

/-! ### Braids -/

/-- An arc of a tangle is continuous. -/
theorem continuous_arc (T : BalancedTangle n c) (i : Fin n) : Continuous (T.arc i) :=
  (T.arc_contDiff i).continuous

/-- The derivative of the height along an arc. -/
theorem hasDerivAt_height {f : ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun s => (f s).2) (deriv f t).2 t :=
  (hf.differentiable (by simp) t).hasDerivAt.snd

/-- Property. A tangle whose arcs have no horizontal velocity joins the two discs: the height is
injective along every arc, and the two ends of an arc have different heights. -/
theorem injOn_height (T : BalancedTangle n c)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2 ≠ 0) (i : Fin n) :
    InjOn (fun t => (T.arc i t).2) (Icc 0 1) := by
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hlt
      (continuous_snd.comp (continuous_arc T i)).continuousOn hab
      (fun x _ => hasDerivAt_height (T.arc_contDiff i) x)
    exact h i x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩ hx0
  · obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hlt
      (continuous_snd.comp (continuous_arc T i)).continuousOn hab.symm
      (fun x _ => hasDerivAt_height (T.arc_contDiff i) x)
    exact h i x ⟨hb.1.trans hx.1.le, hx.2.le.trans ha.2⟩ hx0

/-- Property. A braid is the same as a tangle of arcs alone along each of which the height has no
critical point: the levels then meet it in exactly `n` points. -/
theorem isBraid_iff (T : BalancedTangle n c) :
    T.IsBraid ↔ c = 0 ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2 ≠ 0 := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, h2⟩
    by_contra hc
    set j : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
    have hper : (T.circle j 0).2 = (T.circle j 1).2 := by
      simpa using congrArg Prod.snd (T.circle_periodic j 0).symm
    obtain ⟨x, -, hx⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
      (continuous_snd.comp (T.circle_contDiff j).continuous).continuousOn hper
      (fun x _ => hasDerivAt_height (T.circle_contDiff j) x)
    exact h3 j x hx
  · rintro ⟨rfl, h⟩
    refine ⟨fun u hu => ?_, h, fun j => j.elim0⟩
    have hex : ∀ i, ∃ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2 = u := by
      intro i
      have hcont := (continuous_snd.comp (continuous_arc T i)).continuousOn (s := Icc (0 : ℝ) 1)
      have hne : (T.arc i 0).2 ≠ (T.arc i 1).2 := fun he => zero_ne_one
        (injOn_height T h i (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) he)
      rcases (T.arc_zero_mem i).2 with h0 | h0 <;> rcases (T.arc_one_mem i).2 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · exact intermediate_value_Icc zero_le_one hcont (show u ∈ Icc (T.arc i 0).2 (T.arc i 1).2 by
          simpa [h0, mem_singleton_iff.1 h1] using hu)
      · exact intermediate_value_Icc' zero_le_one hcont (show u ∈ Icc (T.arc i 1).2 (T.arc i 0).2 by
          simpa [h1, mem_singleton_iff.1 h0] using hu)
      · exact absurd (h0.trans h1.symm) hne
    choose τ hτ hτu using hex
    have hset : {p ∈ T.carrier | p.2 = u} = range fun i => T.arc i (τ i) := by
      ext p
      constructor
      · rintro ⟨hp, hpu⟩
        rcases hp with hp | hp
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
          exact ⟨i, congrArg (T.arc i) (injOn_height T h i (hτ i) ht ((hτu i).trans hpu.symm))⟩
        · obtain ⟨j, -⟩ := mem_iUnion.1 hp
          exact j.elim0
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inl (mem_iUnion.2 ⟨i, τ i, hτ i, rfl⟩), hτu i⟩
    have hinj : Function.Injective fun i => T.arc i (τ i) := fun i j hij =>
      (T.arc_injective i j _ (hτ i) _ (hτ j) hij).1
    rw [hset, ← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]

/-! ### Examples -/

/-- Membership in the open cylinder, in coordinates. -/
theorem mem_openCylinder {z : ℂ} {t : ℝ} :
    (z, t) ∈ openCylinder ↔ ‖z‖ < 1 ∧ 0 < t ∧ t < 1 := by
  simp [openCylinder]

/-- Membership in the end discs, in coordinates. -/
theorem mem_endDiscs {z : ℂ} {t : ℝ} : (z, t) ∈ endDiscs ↔ ‖z‖ < 1 ∧ (t = 0 ∨ t = 1) := by
  simp [endDiscs]

/-- The velocity of a curve in the cylinder given by its two coordinates. -/
theorem hasDerivAt_pair {f : ℝ → ℂ} {g : ℝ → ℝ} {a : ℂ} {b t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) : deriv (fun s => (f s, g s)) t = (a, b) :=
  (hf.prodMk hg).deriv

/-- The tangle of the vertical strands over the points `x i` of the open disc. -/
def vertical (x : Fin n → ℂ) (hx : Function.Injective x) (hb : ∀ i, ‖x i‖ < 1) :
    BalancedTangle n 0 where
  arc i t := (x i, t)
  circle j := j.elim0
  arc_contDiff i := contDiff_const.prodMk contDiff_id
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ := by
    rw [hasDerivAt_pair (hasDerivAt_const t (x i)) (hasDerivAt_id' t)]
    simp
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := ⟨hx (congrArg Prod.fst h), congrArg Prod.snd h⟩
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder i t ht := mem_openCylinder.2 ⟨hb i, ht.1, ht.2⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := mem_endDiscs.2 ⟨hb i, Or.inl rfl⟩
  arc_one_mem i := mem_endDiscs.2 ⟨hb i, Or.inr rfl⟩
  arc_zero_transverse i := by
    rw [hasDerivAt_pair (hasDerivAt_const 0 (x i)) (hasDerivAt_id' 0)]
    simp
  arc_one_transverse i := by
    rw [hasDerivAt_pair (hasDerivAt_const 1 (x i)) (hasDerivAt_id' 1)]
    simp
  balanced := by
    have h : {p : Fin n × Bool | (x p.1, (bif p.2 then (1 : ℝ) else 0)).2 = 0} =
        (fun i => (i, false)) '' univ := by
      ext ⟨i, b⟩
      cases b <;> simp
    rw [h, ncard_image_of_injective _ fun a b hab => congrArg Prod.fst hab, ncard_univ,
      Nat.card_fin]

/-- Example. Vertical strands are an oriented braid with matched ends. -/
theorem vertical_isBraid (x : Fin n → ℂ) (hx : Function.Injective x) (hb : ∀ i, ‖x i‖ < 1) :
    (vertical x hx hb).IsBraid ∧ (vertical x hx hb).IsUpwardOriented ∧
      (vertical x hx hb).HasMatchedEnds := by
  refine ⟨(isBraid_iff _).2 ⟨rfl, fun i t _ => ?_⟩, fun i => ⟨rfl, rfl⟩, fun z => ?_⟩
  · rw [show (vertical x hx hb).arc i = fun s => (x i, s) from rfl,
      hasDerivAt_pair (hasDerivAt_const t (x i)) (hasDerivAt_id' t)]
    simp
  · simp [carrier, vertical]

/-- The vertical strand over one point `a` of the open disc. -/
def strandOver (a : ℂ) (ha : ‖a‖ < 1) : BalancedTangle 1 0 :=
  vertical (fun _ => a) (fun i j _ => Subsingleton.elim i j) fun _ => ha

/-- The size `turnSize s ∈ [0, 1/4]` of the turn at time `s`. -/
def turnSize (s : ℝ) : ℝ := Real.sin (Real.pi * s / 2) ^ 2 / 4

/-- The bounds of the size of the turn. -/
theorem turnSize_mem (s : ℝ) : turnSize s ∈ Icc (0 : ℝ) (1 / 4) := by
  have h := Real.sin_sq_le_one (Real.pi * s / 2)
  have h' := sq_nonneg (Real.sin (Real.pi * s / 2))
  constructor <;> simp only [turnSize] <;> linarith

/-- The height `t + a sin 2πt` stays strictly between the ends for `0 ≤ a ≤ 1/4`. -/
theorem turn_height_mem {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 4)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < t + a * Real.sin (2 * Real.pi * t) ∧ t + a * Real.sin (2 * Real.pi * t) < 1 := by
  have hpi := Real.pi_pos
  rcases le_or_gt t (1 / 2) with h | h
  · have h1 : 0 ≤ Real.sin (2 * Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith)
    have h2 : a * Real.sin (2 * Real.pi * t) ≤ 1 / 4 * 1 :=
      mul_le_mul ha.2 (Real.sin_le_one _) h1 (by norm_num)
    exact ⟨by nlinarith [ha.1, ht.1], by linarith⟩
  · have h1 : Real.sin (2 * Real.pi * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [ht.2]) (by nlinarith)
    have h2 := Real.neg_one_le_sin (2 * Real.pi * t)
    exact ⟨by nlinarith [ha.2, ha.1], by nlinarith [ha.1, ht.2]⟩

/-- The velocity of the strand with a turn. -/
theorem deriv_turn (a t : ℝ) :
    deriv (fun t : ℝ => (((t - 1 / 2) / 2 : ℝ) • (1 : ℂ), t + a * Real.sin (2 * Real.pi * t))) t =
      ((1 / 2 : ℝ) • (1 : ℂ), 1 + a * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) := by
  refine hasDerivAt_pair ((((hasDerivAt_id' t).sub_const _).div_const 2).smul_const _) ?_
  simpa using (hasDerivAt_id' t).fun_add
    ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).const_mul a)

/-- A strand that goes from `(-1/4, 0)` to `(1/4, 1)` with a turn of size `a`: its
height is stationary in the middle for `a = 1/(2π)` and goes down there for larger `a`. -/
def turnedBy (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4)) : BalancedTangle 1 0 where
  arc _ t := (((t - 1 / 2) / 2 : ℝ) • (1 : ℂ), t + a * Real.sin (2 * Real.pi * t))
  circle j := j.elim0
  arc_contDiff _ := by fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ t _ := by
    rw [deriv_turn]
    simp
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := by
    refine ⟨Subsingleton.elim i i', ?_⟩
    have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) h
    simp at h1
    linarith
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder _ t ht := by
    refine mem_openCylinder.2 ⟨?_, turn_height_mem ha ht⟩
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem _ := mem_endDiscs.2 ⟨by norm_num, Or.inl (by simp)⟩
  arc_one_mem _ := mem_endDiscs.2 ⟨by norm_num, Or.inr (by simp)⟩
  arc_zero_transverse _ := by
    rw [deriv_turn]
    have := ha.1
    simp
    positivity
  arc_one_transverse _ := by
    rw [deriv_turn]
    have := ha.1
    simp [mul_one, Real.cos_two_pi]
    positivity
  balanced := by
    have h : {p : Fin 1 × Bool | (bif p.2 then (1 : ℝ) else 0) +
        a * Real.sin (2 * Real.pi * bif p.2 then (1 : ℝ) else 0) = 0} =
        {((0 : Fin 1), false)} := by
      ext ⟨i, b⟩
      cases b <;> simp [Fin.fin_one_eq_zero i]
    rw [h, ncard_singleton]

/-- The strand with a turn of size `turnSize s`: for `s = 1` its height goes down in the middle. -/
def turned (s : ℝ) : BalancedTangle 1 0 := turnedBy (turnSize s) (turnSize_mem s)

/-- Example. The straight slanted strand is a braid; the strand with a turn is isotopic to it and
is not a braid: some level meets it tangentially. -/
theorem turned_isotopic :
    (turned 0).IsBraid ∧ ¬ (turned 1).IsBraid ∧ (turned 1).Isotopic (turned 0) := by
  refine ⟨(isBraid_iff _).2 ⟨rfl, fun i t _ => ?_⟩, fun h => ?_, ?_⟩
  · simp only [turned, turnedBy, deriv_turn]
    simp [turnSize]
  · set f : ℝ → ℝ := fun t => 1 + 1 / 4 * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) with hf
    have hcont : ContinuousOn f (Icc (0 : ℝ) (1 / 2)) := (by fun_prop : Continuous f).continuousOn
    have h0 : f 0 = 1 + 1 / 4 * (2 * Real.pi) := by simp [hf]
    have h1 : f (1 / 2) = 1 - 1 / 4 * (2 * Real.pi) := by
      simp only [hf, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      ring
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
      (show (0 : ℝ) ∈ Icc (f (1 / 2)) (f 0) by
        rw [h0, h1]; constructor <;> linarith [Real.two_le_pi, Real.pi_gt_three])
    refine h.2.1 0 t ⟨ht.1, by linarith [ht.2]⟩ ?_
    simp only [turned, turnedBy, deriv_turn]
    simpa [turnSize, hf] using ht0
  · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨turned, fun i => ?_,
      fun j => j.elim0, rfl, rfl, keepsEndOrder_one _⟩)
    simp only [turned, turnedBy, turnSize]
    fun_prop

/-- The size `1/(2π)` at which the height of the turn is stationary. -/
theorem stationary_size_mem : 1 / (2 * Real.pi) ∈ Icc (0 : ℝ) (1 / 4) := by
  have := Real.pi_gt_three
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Example. A strand with increasing height and one horizontal velocity is no braid, though each
level meets it in one point. -/
theorem stationary_not_isBraid : ¬ (turnedBy _ stationary_size_mem).IsBraid := fun h => by
  refine h.2.1 0 (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  simp only [turnedBy, deriv_turn]
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  field_simp
  ring

/-- Property. The points of a tangle stay off the side of the cylinder, so no end lies on the
sutures. -/
theorem norm_lt_one (T : BalancedTangle n c) {p : ℂ × ℝ} (hp : p ∈ T.carrier) : ‖p.1‖ < 1 := by
  by_cases ho : p ∈ openCylinder
  · exact mem_ball_zero_iff.1 ho.1
  · obtain ⟨q, rfl⟩ := mem_range_endOf T hp ho
    exact mem_ball_zero_iff.1 (endOf_mem T q).2.1

/-- A function with positive derivative at `0` is not above its value at `0` just after it, and
one with negative derivative is below it. -/
theorem exists_lt_of_deriv_neg {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f t < f 0 := by
  have h := hf.tendsto_slope_zero_right
  obtain ⟨t, ht, ht'⟩ := ((h.eventually (Iio_mem_nhds hd)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨t, ht', ?_⟩
  simp only [zero_add, smul_eq_mul] at ht
  by_contra hc
  push Not at hc
  have : 0 ≤ t⁻¹ * (f t - f 0) := mul_nonneg (inv_nonneg.2 ht'.1.le) (by linarith)
  linarith

/-- Property. An oriented tangle goes strictly upwards at its bottom ends. -/
theorem height_deriv_pos (T : BalancedTangle n c) (hT : T.IsUpwardOriented) (i : Fin n) :
    0 < (deriv (T.arc i) 0).2 := by
  rcases lt_or_gt_of_ne (T.arc_zero_transverse i) with h | h
  · obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_neg (hasDerivAt_height (T.arc_contDiff i) 0) h
    rw [(hT i).1] at hlt
    exact absurd (T.arc_mem_openCylinder i t ht).2.1 (not_lt.2 hlt.le)
  · exact h

/-- Property. An upward oriented tangle enters exactly at the bottom: an end of an arc lies at
height `0` exactly when the arc starts there. -/
theorem isUpwardOriented_iff (T : BalancedTangle n c) :
    T.IsUpwardOriented ↔ ∀ (i : Fin n) (b : Bool),
      (T.arc i (bif b then 1 else 0)).2 = 0 ↔ b = false := by
  refine ⟨fun h i b => ?_, fun h i => ?_⟩
  · cases b <;> simp [(h i).1, (h i).2]
  · refine ⟨by simpa using h i false, ?_⟩
    have h1 : (T.arc i 1).2 ≠ 0 := fun e => by simpa using (h i true).1 e
    rcases (T.arc_one_mem i).2 with e | e
    · exact absurd e h1
    · exact e

/-- A cup under a cap: the first arc joins two bottom points, the second two top points. -/
def cupCap : BalancedTangle 2 0 where
  arc i t := ((Real.cos (Real.pi * t) / 2 : ℝ) • (1 : ℂ),
    (i : ℝ) + (1 - 2 * (i : ℝ)) * (Real.sin (Real.pi * t) / 4))
  circle j := j.elim0
  arc_contDiff i := by fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t ht h := by
    rw [hasDerivAt_pair (((((hasDerivAt_id' t).const_mul Real.pi).cos).div_const 2).smul_const _)
      (((((hasDerivAt_id' t).const_mul Real.pi).sin).div_const 4).const_mul (1 - 2 * (i : ℝ))
        |>.const_add (i : ℝ))] at h
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    have ha' := congrArg Complex.re ha
    simp only [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one, Prod.fst_zero,
      Complex.zero_re] at ha'
    have hsin : Real.sin (Real.pi * t) = 0 :=
      (mul_eq_zero.1 (show Real.sin (Real.pi * t) * Real.pi = 0 by linarith)).resolve_right
        Real.pi_ne_zero
    have hi : (1 - 2 * (i : ℝ)) ≠ 0 := by fin_cases i <;> norm_num
    have hcos : Real.cos (Real.pi * t) = 0 := by
      simpa [hi, Real.pi_ne_zero] using hb
    simpa [hsin, hcos] using Real.sin_sq_add_cos_sq (Real.pi * t)
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' h := by
    have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) h
    have h2 := congrArg Prod.snd h
    have hs : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * u) ∧ Real.sin (Real.pi * u) ≤ 1 :=
      fun u hu => ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
        (by nlinarith [Real.pi_pos, hu.2]), Real.sin_le_one _⟩
    simp only [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h1
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, Real.pi * u ∈ Icc 0 Real.pi := fun u hu =>
      ⟨mul_nonneg Real.pi_pos.le hu.1, by nlinarith [Real.pi_pos, hu.2]⟩
    refine ⟨?_, mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hm t ht) (hm t' ht') (by
      linarith))⟩
    have := hs t ht
    have := hs t' ht'
    fin_cases i <;> fin_cases i' <;> first | rfl | (exfalso; norm_num at h2; linarith)
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder i t ht := by
    have h1 : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
    have h2 := Real.sin_le_one (Real.pi * t)
    refine mem_openCylinder.2 ⟨?_, ?_, ?_⟩
    · rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [Real.neg_one_le_cos (Real.pi * t), Real.cos_le_one (Real.pi * t)]
    all_goals fin_cases i <;> norm_num <;> linarith
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := mem_endDiscs.2 ⟨by norm_num, by fin_cases i <;> simp⟩
  arc_one_mem i := mem_endDiscs.2 ⟨by norm_num, by fin_cases i <;> simp⟩
  arc_zero_transverse i := by
    rw [hasDerivAt_pair (((((hasDerivAt_id' 0).const_mul Real.pi).cos).div_const 2).smul_const _)
      (((((hasDerivAt_id' 0).const_mul Real.pi).sin).div_const 4).const_mul (1 - 2 * (i : ℝ))
        |>.const_add (i : ℝ))]
    fin_cases i <;> norm_num [Real.pi_ne_zero]
  arc_one_transverse i := by
    rw [hasDerivAt_pair (((((hasDerivAt_id' 1).const_mul Real.pi).cos).div_const 2).smul_const _)
      (((((hasDerivAt_id' 1).const_mul Real.pi).sin).div_const 4).const_mul (1 - 2 * (i : ℝ))
        |>.const_add (i : ℝ))]
    fin_cases i <;> norm_num [Real.pi_ne_zero]
  balanced := by
    have h : {p : Fin 2 × Bool | ((p.1 : ℕ) : ℝ) + (1 - 2 * ((p.1 : ℕ) : ℝ)) *
        (Real.sin (Real.pi * bif p.2 then (1 : ℝ) else 0) / 4) = 0} =
        {((0 : Fin 2), false), ((0 : Fin 2), true)} := by
      ext ⟨i, b⟩
      fin_cases i <;> cases b <;> simp
    rw [h, ncard_pair (by simp)]

/-- Example. The cup under the cap, though every parametrisation orients it, is not oriented
upwards; it has matched ends and is not a braid. -/
theorem cupCap_properties :
    cupCap.HasMatchedEnds ∧ ¬ cupCap.IsUpwardOriented ∧ ¬ cupCap.IsBraid := by
  refine ⟨fun z => ?_, fun h => ?_, fun h => ?_⟩
  · have key : ∀ (i : Fin 2) (u : ℝ), u = 0 ∨ u = 1 → cupCap.arc i u =
        (((cupCap.arc 0 u).1), (i : ℝ)) := by
      intro i u hu
      rcases hu with rfl | rfl <;> simp [cupCap]
    have hmem : ∀ (i : Fin 2) (z : ℂ), (z, (i : ℝ)) ∈ cupCap.carrier ↔
        z = (cupCap.arc 0 0).1 ∨ z = (cupCap.arc 0 1).1 := by
      intro i z
      constructor
      · intro hz
        obtain ⟨⟨j, b⟩, hj⟩ := mem_range_endOf cupCap hz fun ho => by
          have h' := (mem_openCylinder.1 ho).2
          fin_cases i <;> norm_num at h'
        rw [endOf, key j _ (by cases b <;> simp)] at hj
        have hz' : (cupCap.arc 0 (bif b then 1 else 0)).1 = z := congrArg Prod.fst hj
        cases b
        · exact Or.inl hz'.symm
        · exact Or.inr hz'.symm
      · rintro (rfl | rfl)
        · exact Or.inl (mem_iUnion.2 ⟨i, 0, by simp, key i 0 (Or.inl rfl)⟩)
        · exact Or.inl (mem_iUnion.2 ⟨i, 1, by simp, key i 1 (Or.inr rfl)⟩)
    simpa using (hmem 0 z).trans (hmem 1 z).symm
  · simpa [cupCap] using (h 0).2
  · exact zero_ne_one (injOn_height cupCap h.2.1 0 (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (by simp [cupCap]))

/-- A tangle without arcs and with one round circle beside the axis of the cylinder. -/
def loop : BalancedTangle 0 1 where
  arc i := i.elim0
  circle _ t := ((Real.cos (2 * Real.pi * t) / 4 : ℝ) • (1 : ℂ),
    1 / 2 + Real.sin (2 * Real.pi * t) / 4)
  arc_contDiff i := i.elim0
  circle_contDiff _ := by fun_prop
  circle_periodic _ t := by
    simp [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero _ t h := by
    rw [hasDerivAt_pair
      (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos).div_const 4).smul_const _)
      ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).div_const 4 |>.const_add (1 / 2))] at h
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    have ha' := congrArg Complex.re ha
    simp only [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one, Prod.fst_zero,
      Complex.zero_re] at ha'
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsin : Real.sin (2 * Real.pi * t) = 0 :=
      (mul_eq_zero.1 (show Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 by linarith)).resolve_right
        hpi
    have hcos : Real.cos (2 * Real.pi * t) = 0 := by
      simpa [Real.pi_ne_zero] using hb
    simpa [hsin, hcos] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  arc_injective i := i.elim0
  circle_injective j j' t ht t' ht' h := by
    refine ⟨Subsingleton.elim j j', ?_⟩
    have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) h
    have h2 := congrArg Prod.snd h
    simp only [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h1 h2
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub).1
      (Real.Angle.cos_sin_inj (θ := 2 * Real.pi * t) (ψ := 2 * Real.pi * t') (by linarith)
        (by linarith))
    have hk' : t - t' = k := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by
      linarith)
    have hlt : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have hgt : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    have : k = 0 := by
      have a : k < 1 := by exact_mod_cast hlt
      have b : -1 < k := by exact_mod_cast hgt
      omega
    simp [this] at hk'
    linarith
  arc_ne_circle i := i.elim0
  arc_mem_openCylinder i := i.elim0
  circle_mem_openCylinder _ t := by
    have := Real.neg_one_le_cos (2 * Real.pi * t)
    have := Real.cos_le_one (2 * Real.pi * t)
    have := Real.neg_one_le_sin (2 * Real.pi * t)
    have := Real.sin_le_one (2 * Real.pi * t)
    refine mem_openCylinder.2 ⟨?_, by linarith, by linarith⟩
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  arc_zero_mem i := i.elim0
  arc_one_mem i := i.elim0
  arc_zero_transverse i := i.elim0
  arc_one_transverse i := i.elim0
  balanced := by rw [eq_empty_of_isEmpty {p : Fin 0 × Bool | _}, ncard_empty]

/-- Example. A tangle with a closed component is no braid, also without any arc. -/
theorem loop_not_isBraid : ¬ loop.IsBraid := fun h => one_ne_zero ((isBraid_iff _).1 h).1

/-- Non-example. A vertical strand run with a stationary instant is no tangle: a tangle is
smoothly embedded, so the parametrisations of its arcs are immersions. -/
theorem no_stationary_strand :
    ¬ ∃ T : BalancedTangle 1 0, ∀ t : ℝ, T.arc 0 t = (0, 1 / 2 + 4 * (t - 1 / 2) ^ 3) := by
  rintro ⟨T, hT⟩
  refine T.arc_deriv_ne_zero 0 (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  rw [funext hT, hasDerivAt_pair (hasDerivAt_const (1 / 2) (0 : ℂ))
    (((((hasDerivAt_id' (1 / 2)).sub_const (1 / 2 : ℝ)).fun_pow 3).const_mul 4).const_add (1 / 2))]
  simp

/-- Non-example. Two closed components do not run along one circle: the components of a tangle
are disjoint. -/
theorem no_doubled_circle : ¬ ∃ T : BalancedTangle 0 2, T.circle 0 = T.circle 1 := fun ⟨T, hT⟩ =>
  absurd (T.circle_injective 0 1 0 (by simp) 0 (by simp) (congrFun hT 0)).1 zero_ne_one

/-! ### Isotopy -/

/-- A continuous function with values `0` and `1` alone is constant. -/
theorem eq_of_zero_or_one {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, f x = 0 ∨ f x = 1) (a b : ℝ) :
    f a = f b := by
  by_contra hne
  have hhalf : (1 / 2 : ℝ) ∈ uIcc (f a) (f b) := by
    rcases h a with ha | ha <;> rcases h b with hb | hb <;> first
      | exact absurd (ha.trans hb.symm) hne
      | (rw [ha, hb]; simp only [mem_uIcc]; norm_num)
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hf.continuousOn hhalf
  rcases h x with h' | h' <;> norm_num [h'] at hx

/-- Each arc joins the bottom disc to the top disc, in one of the two directions. -/
def JoinsDiscs (T : BalancedTangle n c) : Prop :=
  ∀ i, (T.arc i 0).2 ≠ (T.arc i 1).2

/-- The height of an end of an arc is `0` or `1`. -/
theorem height_end (T : BalancedTangle n c) (i : Fin n) :
    ((T.arc i 0).2 = 0 ∨ (T.arc i 0).2 = 1) ∧ ((T.arc i 1).2 = 0 ∨ (T.arc i 1).2 = 1) :=
  ⟨(T.arc_zero_mem i).2, (T.arc_one_mem i).2⟩

/-- The arcs depend on the set of points alone, up to their numbers, parameters and directions: an
arc of one parametrisation runs inside one component of the other. -/
theorem exists_arc_of_carrier_eq {T T' : BalancedTangle n c} (h : T.carrier = T'.carrier)
    (i : Fin n) : ∃ j, (T.arc i 0 = T'.arc j 0 ∧ T.arc i 1 = T'.arc j 1) ∨
      (T.arc i 0 = T'.arc j 1 ∧ T.arc i 1 = T'.arc j 0) := by
  set S := T.arc i '' Icc (0 : ℝ) 1 with hS
  have hpre : IsPreconnected S :=
    isPreconnected_Icc.image _ (continuous_arc T i).continuousOn
  obtain ⟨⟨j, b⟩, hj⟩ := mem_range_endOf T' (h ▸ (endOf_mem T (i, false)).1) fun ho => by
    have h' := ho.2
    rcases (height_end T i).1 with h0 | h0 <;> simp [endOf, h0] at h'
  set A := T'.arc j '' Icc (0 : ℝ) 1
  set B := (⋃ (k) (_ : k ≠ j), T'.arc k '' Icc (0 : ℝ) 1) ∪ ⋃ k, range (T'.circle k)
  have hA : IsClosed A := (isCompact_Icc.image (continuous_arc T' j)).isClosed
  have hB : IsClosed B := by
    refine IsClosed.union (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      (isCompact_Icc.image (continuous_arc T' k)).isClosed) (isClosed_iUnion_of_finite fun k => ?_)
    rw [← (T'.circle_periodic k).image_Icc zero_lt_one 0]
    exact (isCompact_Icc.image (T'.circle_contDiff k).continuous).isClosed
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro p ⟨t, ht, rfl⟩ (hp | hp)
    · obtain ⟨k, hk, t', ht', hp⟩ := by simpa only [mem_iUnion] using hp
      exact hk (T'.arc_injective k j t' ht' t ht hp).1
    · obtain ⟨k, t', hp⟩ := mem_iUnion.1 hp
      exact T'.arc_ne_circle j k t ht t' hp.symm
  have hsub : S ⊆ A ∪ B := by
    intro p hp
    have hp' : p ∈ T'.carrier := h ▸ Or.inl (mem_iUnion.2 ⟨i, hp⟩)
    rcases hp' with hp' | hp'
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp'
      rcases eq_or_ne k j with rfl | hkj
      · exact Or.inl hk
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hkj, hk⟩⟩))
    · exact Or.inr (Or.inr hp')
  have hmem : ∀ b : Bool, (bif b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
  have hAsub : S ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre A B hA hB hsub
      (by rw [hAB.inter_eq, inter_empty]) with h' | h'
    · exact h'
    · exact absurd (h' ⟨0, by simp, rfl⟩) (disjoint_left.1 hAB ⟨_, hmem b, hj⟩)
  -- the two ends are the two ends of the arc `j`
  have hend : ∀ u : ℝ, u = 0 ∨ u = 1 → T.arc i u = T'.arc j 0 ∨ T.arc i u = T'.arc j 1 := by
    intro u hu
    obtain ⟨t, ht, hte⟩ := hAsub ⟨u, by rcases hu with rfl | rfl <;> simp, rfl⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · exact Or.inl (h0 ▸ hte.symm)
    rcases ht.2.eq_or_lt with h1 | h1
    · exact Or.inr (h1 ▸ hte.symm)
    have h' := (T'.arc_mem_openCylinder j t ⟨h0, h1⟩).2
    rw [hte] at h'
    rcases hu with rfl | rfl
    · rcases (height_end T i).1 with h2 | h2 <;> simp [h2] at h'
    · rcases (height_end T i).2 with h2 | h2 <;> simp [h2] at h'
  have hne : T.arc i 0 ≠ T.arc i 1 := fun he =>
    zero_ne_one (T.arc_injective i i 0 (by simp) 1 (by simp) he).2
  refine ⟨j, ?_⟩
  rcases hend 0 (Or.inl rfl) with h0 | h0 <;> rcases hend 1 (Or.inr rfl) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

/-- Joining the discs depends on the set of points alone. -/
theorem joinsDiscs_of_carrier_eq {T T' : BalancedTangle n c} (h : T.carrier = T'.carrier)
    (hT' : JoinsDiscs T') : JoinsDiscs T := fun i hi => by
  obtain ⟨j, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := exists_arc_of_carrier_eq h i <;> rw [h0, h1] at hi
  exacts [hT' j hi, hT' j hi.symm]

/-- Property. Whether every arc joins the two discs is an invariant of isotopy. -/
theorem joinsDiscs_iff_of_isotopic {T T' : BalancedTangle n c} (h : T.Isotopic T') :
    JoinsDiscs T ↔ JoinsDiscs T' := by
  induction h with
  | rel T T' h =>
    obtain ⟨F, hF, -, h0, h1, -⟩ := h
    have key : JoinsDiscs (F 0) ↔ JoinsDiscs (F 1) := by
      refine forall_congr' fun i => ?_
      rw [eq_of_zero_or_one (f := fun s => ((F s).arc i 0).2)
          (continuous_snd.comp ((hF i).continuous.comp (continuous_id.prodMk continuous_const)))
          (fun s => (height_end (F s) i).1) 0 1,
        eq_of_zero_or_one (f := fun s => ((F s).arc i 1).2)
          (continuous_snd.comp ((hF i).continuous.comp (continuous_id.prodMk continuous_const)))
          (fun s => (height_end (F s) i).2) 0 1]
    exact ⟨fun hT => joinsDiscs_of_carrier_eq h1.symm
        (key.1 (joinsDiscs_of_carrier_eq h0 hT)),
      fun hT => joinsDiscs_of_carrier_eq h0.symm (key.2 (joinsDiscs_of_carrier_eq h1 hT))⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Example. The cup under the cap is isotopic to no braid. -/
theorem cupCap_not_isotopic_braid (B : BalancedTangle 2 0) (hB : B.IsBraid) :
    ¬ cupCap.Isotopic B := fun h => by
  have hj : JoinsDiscs B := fun i he => zero_ne_one
    (injOn_height B hB.2.1 i (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) he)
  exact (joinsDiscs_iff_of_isotopic h).2 hj 0 (by simp [cupCap])

/-- A diffeomorphism of the cylinder keeps different points different. -/
theorem injOn_of_isCylinderDiffeomorphism {h : ℂ × ℝ → ℂ × ℝ} (hh : IsCylinderDiffeomorphism h) :
    InjOn h cylinder := by
  obtain ⟨-, -, g, -, -, hg⟩ := hh
  exact hg.1.injOn

/-- Property. An isotopy relative to the boundary keeps the points on the boundary. -/
theorem mem_carrier_iff_of_isotopicRelBoundary {T T' : BalancedTangle n c}
    (h : T.IsotopicRelBoundary T') {x : ℂ × ℝ} (hx : x ∈ cylinder \ openCylinder) :
    x ∈ T.carrier ↔ x ∈ T'.carrier := by
  obtain ⟨H, -, hd, -, hfix, himg⟩ := h
  have h1 : H (x, 1) = x := hfix 1 (right_mem_Icc.2 zero_le_one) x hx
  rw [← himg]
  refine ⟨fun hT => ⟨x, hT, h1⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  rwa [← injOn_of_isCylinderDiffeomorphism (hd 1 (right_mem_Icc.2 zero_le_one))
    (carrier_subset T hy) hx.1 (hyx.trans h1.symm)]

/-- Property. Every tangle is isotopic to itself relative to the boundary. -/
theorem isotopicRelBoundary_refl (T : BalancedTangle n c) : T.IsotopicRelBoundary T :=
  ⟨Prod.fst, contDiff_fst.contDiffOn, fun _ _ => ⟨contDiff_id.contDiffOn, mapsTo_id _, id,
    contDiff_id.contDiffOn, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
    fun _ _ _ _ => rfl, by simp⟩

/-- The centre of the disc is inside. -/
theorem norm_zero_lt : ‖(0 : ℂ)‖ < 1 := by simp

/-- The point `1/2` of the disc is inside. -/
theorem norm_half_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num

/-- Example. Strands over different points are isotopic, as ends may move, and are not isotopic
relative to the boundary. -/
theorem strandOver_isotopic :
    (strandOver 0 norm_zero_lt).Isotopic (strandOver (1 / 2) norm_half_lt) ∧
      ¬ (strandOver 0 norm_zero_lt).IsotopicRelBoundary (strandOver (1 / 2) norm_half_lt) := by
  have hs : ∀ s : ℝ, ‖((2 * turnSize s : ℝ) : ℂ)‖ < 1 := fun s => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(turnSize_mem s).1, (turnSize_mem s).2]
  refine ⟨Relation.EqvGen.rel _ _ ⟨fun s => strandOver (2 * turnSize s : ℝ) (hs s),
    fun i => ?_, fun j => j.elim0, ?_, ?_, keepsEndOrder_one _⟩, fun h => ?_⟩
  · simp only [strandOver, vertical, turnSize]
    exact (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      2 * (Real.sin (Real.pi * p.1 / 2) ^ 2 / 4) by fun_prop)).prodMk contDiff_snd
  · simp [carrier, strandOver, vertical, turnSize]
  · norm_num [carrier, strandOver, vertical, turnSize]
  · have hmem : ((0 : ℂ), (0 : ℝ)) ∈ (strandOver 0 norm_zero_lt).carrier := by
      simp [carrier, strandOver, vertical]
    have h' := (mem_carrier_iff_of_isotopicRelBoundary h (x := ((0 : ℂ), (0 : ℝ)))
      ⟨by simp [cylinder], by simp [openCylinder]⟩).1 hmem
    simp [carrier, strandOver, vertical] at h'

/-- The angle of the twist of the cylinder: zero on the whole boundary. -/
def twistAngle (p : ℂ × ℝ) : ℝ :=
  (1 - (p.1.re * p.1.re + p.1.im * p.1.im)) * (p.2 * (1 - p.2))

/-- The twist of the cylinder at time `u`: rotation of each level by `u` times the twist angle. -/
def twist (u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.exp ((u * twistAngle p : ℝ) * Complex.I) * p.1, p.2)

/-- The twist keeps the distance from the axis and the height. -/
theorem twist_invariants (u : ℝ) (p : ℂ × ℝ) :
    ‖(twist u p).1‖ = ‖p.1‖ ∧ (twist u p).2 = p.2 := by
  constructor
  · rw [twist, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rfl

/-- The twist keeps its own angle. -/
theorem twistAngle_twist (u : ℝ) (p : ℂ × ℝ) : twistAngle (twist u p) = twistAngle p := by
  have h := congrArg (· ^ 2) (twist_invariants u p).1
  simp only [Complex.sq_norm, Complex.normSq_apply] at h
  simp only [twistAngle, (twist_invariants u p).2, h]

/-- The strand that the twist makes of the vertical strand over `1/2`. -/
def bent : BalancedTangle 1 0 where
  arc _ t := twist 1 (1 / 2, t)
  circle j := j.elim0
  arc_contDiff _ := by
    simp only [twist, twistAngle]
    refine ContDiff.prodMk ?_ contDiff_id
    exact (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ fun t : ℝ =>
        1 * ((1 - ((1 / 2 : ℂ).re * (1 / 2 : ℂ).re + (1 / 2 : ℂ).im * (1 / 2 : ℂ).im)) *
          (t * (1 - t))) by fun_prop)).mul contDiff_const)).mul contDiff_const
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h := by
    have hd : DifferentiableAt ℝ (fun t : ℝ => twist 1 (1 / 2, t)) t := by
      simp only [twist, twistAngle]; fun_prop
    have h2 : HasDerivAt (fun t : ℝ => t) (deriv (fun t : ℝ => twist 1 (1 / 2, t)) t).2 t :=
      hd.hasDerivAt.snd
    rw [h] at h2
    exact zero_ne_one (h2.unique (hasDerivAt_id' t))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h :=
    ⟨Subsingleton.elim i i', by simpa [twist] using congrArg Prod.snd h⟩
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder _ t ht := ⟨by
    rw [mem_ball_zero_iff, (twist_invariants 1 _).1]; norm_num,
    by rw [(twist_invariants 1 _).2]; exact ht⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem _ := ⟨by rw [mem_ball_zero_iff, (twist_invariants 1 _).1]; norm_num,
    by simp [twist]⟩
  arc_one_mem _ := ⟨by rw [mem_ball_zero_iff, (twist_invariants 1 _).1]; norm_num,
    by simp [twist]⟩
  arc_zero_transverse i h := by
    have hd : DifferentiableAt ℝ (fun t : ℝ => twist 1 (1 / 2, t)) 0 := by
      simp only [twist, twistAngle]; fun_prop
    have h2 : HasDerivAt (fun t : ℝ => t) (deriv (fun t : ℝ => twist 1 (1 / 2, t)) 0).2 0 :=
      hd.hasDerivAt.snd
    rw [h] at h2
    exact zero_ne_one (h2.unique (hasDerivAt_id' 0))
  arc_one_transverse i h := by
    have hd : DifferentiableAt ℝ (fun t : ℝ => twist 1 (1 / 2, t)) 1 := by
      simp only [twist, twistAngle]; fun_prop
    have h2 : HasDerivAt (fun t : ℝ => t) (deriv (fun t : ℝ => twist 1 (1 / 2, t)) 1).2 1 :=
      hd.hasDerivAt.snd
    rw [h] at h2
    exact zero_ne_one (h2.unique (hasDerivAt_id' 1))
  balanced := by
    have h : {p : Fin 1 × Bool | (twist 1 (1 / 2, bif p.2 then (1 : ℝ) else 0)).2 = 0} =
        {((0 : Fin 1), false)} := by
      ext ⟨i, b⟩
      cases b <;> simp [twist, Fin.fin_one_eq_zero i]
    rw [h, ncard_singleton]

/-- The twist depends smoothly on the point and the time. -/
theorem contDiff_twist : ContDiff ℝ ∞ fun p : (ℂ × ℝ) × ℝ => twist p.2 p.1 := by
  simp only [twist, twistAngle]
  refine ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_fst)
  have hre : ContDiff ℝ ∞ fun p : (ℂ × ℝ) × ℝ => p.1.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have him : ContDiff ℝ ∞ fun p : (ℂ × ℝ) × ℝ => p.1.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  exact (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul
      ((contDiff_const.sub ((hre.mul hre).add (him.mul him))).mul (by fun_prop)))).mul
        contDiff_const)).mul (contDiff_fst.comp contDiff_fst)

/-- The twist at one time is smooth. -/
theorem contDiff_twist_at (v : ℝ) : ContDiff ℝ ∞ (twist v) :=
  contDiff_twist.comp (contDiff_id.prodMk (contDiff_const (c := v)))

/-- The twist maps the cylinder into itself. -/
theorem mapsTo_twist (u : ℝ) : MapsTo (twist u) cylinder cylinder := fun p hp =>
  ⟨by rw [mem_closedBall_zero_iff, (twist_invariants u p).1]
      exact mem_closedBall_zero_iff.1 hp.1,
    by rw [(twist_invariants u p).2]; exact hp.2⟩

/-- The opposite twist undoes the twist. -/
theorem twist_neg_twist (u : ℝ) (p : ℂ × ℝ) : twist (-u) (twist u p) = p := by
  refine Prod.ext ?_ rfl
  show Complex.exp _ * (twist u p).1 = p.1
  rw [twistAngle_twist, show (twist u p).1 = Complex.exp ((u * twistAngle p : ℝ) * Complex.I) *
    p.1 from rfl, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The twist is the identity on the boundary of the cylinder. -/
theorem twist_eq_self (u : ℝ) {p : ℂ × ℝ} (hp : p ∈ cylinder \ openCylinder) : twist u p = p := by
  obtain ⟨⟨hz, ht⟩, hout⟩ := hp
  have h0 : twistAngle p = 0 := by
    rw [mem_closedBall_zero_iff] at hz
    rcases hz.eq_or_lt with h1 | h1
    · have h2 := congrArg (· ^ 2) h1
      simp only [Complex.sq_norm, Complex.normSq_apply] at h2
      simp [twistAngle, h2]
    · have ht' : p.2 = 0 ∨ p.2 = 1 := by
        by_contra h2
        push Not at h2
        exact hout ⟨mem_ball_zero_iff.2 h1, lt_of_le_of_ne ht.1 (Ne.symm h2.1),
          lt_of_le_of_ne ht.2 h2.2⟩
      rcases ht' with h2 | h2 <;> simp [twistAngle, h2]
  simp [twist, h0]

/-- The twist at all times up to `a` is an isotopy relative to the boundary to any tangle that is
the image of the first. -/
theorem isotopicRelBoundary_twist {n c : ℕ} (a : ℝ) {T T' : BalancedTangle n c}
    (h : twist a '' T.carrier = T'.carrier) : T.IsotopicRelBoundary T' := by
  refine ⟨fun q => twist (a * q.2) q.1, ?_, fun u _ => ?_, fun p _ => by simp [twist],
    fun u _ p hp => twist_eq_self _ hp, by simpa using h⟩
  · have hu : ContDiff ℝ ∞ fun q : (ℂ × ℝ) × ℝ => a * q.2 := contDiff_const.mul contDiff_snd
    have hp : ContDiff ℝ ∞ fun q : (ℂ × ℝ) × ℝ => (q.1, a * q.2) := contDiff_fst.prodMk hu
    have hc : ContDiff ℝ ∞ ((fun p : (ℂ × ℝ) × ℝ => twist p.2 p.1) ∘
        fun q : (ℂ × ℝ) × ℝ => (q.1, a * q.2)) := contDiff_twist.comp hp
    exact hc.contDiffOn
  · show IsCylinderDiffeomorphism (twist (a * u))
    refine ⟨(contDiff_twist_at (a * u)).contDiffOn, mapsTo_twist (a * u), twist (-(a * u)),
      (contDiff_twist_at (-(a * u))).contDiffOn, mapsTo_twist (-(a * u)),
      fun p _ => twist_neg_twist (a * u) p, fun p _ => ?_⟩
    have h' := twist_neg_twist (-(a * u)) p
    rwa [neg_neg] at h'

/-- Example. An isotopy relative to the boundary may move every inner point: the vertical strand
over `1/2` goes to a different set of points, and back. -/
theorem strandOver_isotopicRelBoundary_bent :
    (strandOver (1 / 2) norm_half_lt).IsotopicRelBoundary bent ∧
      bent.IsotopicRelBoundary (strandOver (1 / 2) norm_half_lt) ∧
      (strandOver (1 / 2) norm_half_lt).carrier ≠ bent.carrier := by
  have himg : twist 1 '' (strandOver (1 / 2) norm_half_lt).carrier = bent.carrier := by
    simp only [carrier, iUnion_of_empty, union_empty, image_iUnion, image_image]
    rfl
  refine ⟨isotopicRelBoundary_twist 1 himg, isotopicRelBoundary_twist (-1) ?_, fun h => ?_⟩
  · rw [← himg, image_image]
    simp [twist_neg_twist]
  · have hmem : bent.arc 0 (1 / 2) ∈ bent.carrier :=
      Or.inl (mem_iUnion.2 ⟨0, 1 / 2, by norm_num, rfl⟩)
    rw [← h] at hmem
    simp [carrier, strandOver, vertical, bent, twist, twistAngle] at hmem
    obtain ⟨-, hz⟩ := hmem
    have him := congrArg Complex.im hz
    have hs : 0 < Real.sin (3 / 16) := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
      (by linarith [Real.pi_gt_three])
    norm_num [Complex.exp_im] at him
    linarith


/-- Property. Isotopy relative to the boundary is symmetric: the isotopy is run backwards after the
inverse of its end. -/
theorem isotopicRelBoundary_symm {T T' : BalancedTangle n c} (h : T.IsotopicRelBoundary T') :
    T'.IsotopicRelBoundary T := by
  obtain ⟨H, hH, hd, h0, hfix, himg⟩ := h
  have one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨-, -, g, hg, hgm, hinv⟩ := hd 1 one_mem
  have hgfix : ∀ x ∈ cylinder \ openCylinder, g x = x := fun x hx => by
    have h' := hinv.1 hx.1
    simp only [hfix 1 one_mem x hx] at h'
    exact h'
  have hop : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun q => H (g q.1, 1 - q.2), ?_, fun u hu => ?_, fun x hx => ?_, fun u hu x hx => ?_,
    ?_⟩
  · exact hH.comp ((hg.comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk
      (contDiff_const.sub contDiff_snd).contDiffOn) fun q hq => ⟨hgm hq.1, hop _ hq.2⟩
  · obtain ⟨hs, hm, k, hk, hkm, hki⟩ := hd (1 - u) (hop u hu)
    obtain ⟨hs₁, hm₁, -⟩ := hd 1 one_mem
    exact ⟨hs.comp hg hgm, hm.comp hgm, fun x => H (k x, 1), hs₁.comp hk hkm, hm₁.comp hkm,
      (InvOn.symm hinv).comp hki hgm hkm⟩
  · simpa using hinv.2 hx
  · simp only [hgfix x hx]
    exact hfix _ (hop u hu) x hx
  · rw [← himg, image_image]
    refine (image_congr fun x hx => ?_).trans (image_id' _)
    have hx' := carrier_subset T hx
    simp only [sub_self]
    rw [h0 _ (hgm ((hd 1 one_mem).2.1 hx'))]
    exact hinv.1 hx'

/-- Property. Isotopy relative to the boundary is transitive: the two isotopies are composed at
each time. -/
theorem isotopicRelBoundary_trans {T T' T'' : BalancedTangle n c}
    (h : T.IsotopicRelBoundary T') (h' : T'.IsotopicRelBoundary T'') :
    T.IsotopicRelBoundary T'' := by
  obtain ⟨H, hH, hd, h0, hfix, himg⟩ := h
  obtain ⟨K, hK, kd, k0, kfix, kimg⟩ := h'
  refine ⟨fun q => K (H q, q.2), hK.comp (hH.prodMk contDiff_snd.contDiffOn)
    fun q hq => ⟨(hd q.2 hq.2).2.1 hq.1, hq.2⟩, fun u hu => ?_, fun x hx => ?_,
    fun u hu x hx => ?_, ?_⟩
  · obtain ⟨hs, hm, g, hg, hgm, hgi⟩ := hd u hu
    obtain ⟨ks, km, g', hg', hgm', hgi'⟩ := kd u hu
    exact ⟨ks.comp hs hm, km.comp hm, g ∘ g', hg.comp hg' hgm', hgm.comp hgm',
      hgi.comp hgi' hm hgm'⟩
  · simp only [h0 x hx]
    exact k0 x hx
  · simp only [hfix u hu x hx]
    exact kfix u hu x hx
  · rw [← kimg, ← himg, image_image]

/-- The axis of the cylinder with the horizontal circle of centre `a` and radius `r` at height
`1/2`, for a circle that misses the axis. -/
def axisLoop (a r : ℝ) (hr : 0 < r) (hb : |a| + r < 1) (hne : |a| ≠ r) : BalancedTangle 1 1 where
  arc _ t := (0, t)
  circle _ t := ((a : ℂ) + r • (Circle.exp (2 * Real.pi * t) : ℂ), 1 / 2)
  arc_contDiff _ := contDiff_const.prodMk contDiff_id
  circle_contDiff _ := by
    simp only [Circle.coe_exp, Complex.real_smul]
    exact (contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)).prodMk contDiff_const
  circle_periodic _ t := by
    simp [mul_add, Circle.exp_add, Circle.exp_two_pi]
  arc_deriv_ne_zero i t _ := by
    rw [hasDerivAt_pair (hasDerivAt_const t (0 : ℂ)) (hasDerivAt_id' t)]
    simp
  circle_deriv_ne_zero _ t h := by
    simp only [Circle.coe_exp, Complex.real_smul] at h
    rw [hasDerivAt_pair ((((((hasDerivAt_id' t).const_mul (2 * Real.pi)).ofReal_comp).mul_const
      Complex.I).cexp.const_mul (r : ℂ)).const_add (a : ℂ)) (hasDerivAt_const t (1 / 2 : ℝ))] at h
    simp [hr.ne', Real.pi_ne_zero, Complex.I_ne_zero] at h
  arc_injective i i' t _ t' _ h := ⟨Subsingleton.elim i i', congrArg Prod.snd h⟩
  circle_injective j j' t ht t' ht' h := by
    refine ⟨Subsingleton.elim j j', ?_⟩
    have h1 := congrArg Prod.fst h
    simp only [add_right_inj] at h1
    have h2 : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') :=
      Circle.ext (smul_right_injective ℂ hr.ne' h1)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
    have hk' : t - t' = k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hlt : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have hgt : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    have : k = 0 := by
      have a : k < 1 := by exact_mod_cast hlt
      have b : -1 < k := by exact_mod_cast hgt
      omega
    simp [this] at hk'
    linarith
  arc_ne_circle i j t _ t' h := by
    have h1 := congrArg (fun q : ℂ × ℝ => ‖(a : ℂ) - q.1‖) h
    simp [Circle.norm_coe, abs_of_pos hr, hne, -Circle.coe_exp] at h1
  arc_mem_openCylinder i t ht := mem_openCylinder.2 ⟨by simp, ht.1, ht.2⟩
  circle_mem_openCylinder j t := mem_openCylinder.2
    ⟨lt_of_le_of_lt (norm_add_le _ _) (by simpa [norm_smul, Circle.norm_coe, abs_of_pos hr, -Circle.coe_exp] using hb),
      by norm_num, by norm_num⟩
  arc_zero_mem i := mem_endDiscs.2 ⟨by simp, Or.inl rfl⟩
  arc_one_mem i := mem_endDiscs.2 ⟨by simp, Or.inr rfl⟩
  arc_zero_transverse i := by
    rw [hasDerivAt_pair (hasDerivAt_const 0 (0 : ℂ)) (hasDerivAt_id' 0)]
    simp
  arc_one_transverse i := by
    rw [hasDerivAt_pair (hasDerivAt_const 1 (0 : ℂ)) (hasDerivAt_id' 1)]
    simp
  balanced := by
    have h : {p : Fin 1 × Bool | ((0 : ℂ), (bif p.2 then (1 : ℝ) else 0)).2 = 0} =
        {((0 : Fin 1), false)} := by
      ext ⟨i, b⟩
      cases b <;> simp [Subsingleton.elim i 0]
    rw [h, ncard_singleton]

/-- A circle beside the axis. -/
def besideAxis : BalancedTangle 1 1 :=
  axisLoop (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- A circle around the axis. -/
def aroundAxis : BalancedTangle 1 1 :=
  axisLoop 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Membership in the tangle of the axis and a circle. -/
theorem mem_axisLoop {a r : ℝ} (hr : 0 < r) (hb : |a| + r < 1) (hne : |a| ≠ r) {p : ℂ × ℝ} :
    p ∈ (axisLoop a r hr hb hne).carrier ↔
      (p.1 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1) ∨ (‖p.1 - a‖ = r ∧ p.2 = 1 / 2) := by
  obtain ⟨z, s⟩ := p
  simp only [carrier, axisLoop, iUnion_const, mem_union, mem_image, mem_range, Prod.mk.injEq]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨s, hs, rfl, rfl⟩
  · rintro ⟨t, rfl, rfl⟩
    simp [Circle.norm_coe, abs_of_pos hr, -Circle.coe_exp]
  · rintro ⟨hz, rfl⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective
      ⟨r⁻¹ • (z - a), by simp [Submonoid.unitSphere, hz, abs_of_pos hr, hr.ne']⟩
    refine ⟨θ / (2 * Real.pi), ?_, rfl⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
    simp [hr.ne']

/-- Non-example. A circle around the axis is not isotopic relative to the boundary to a circle
beside it, although the ends agree and the circle beside is the image of the circle around under a
map fixing the boundary: a diffeomorphism of the cylinder that carries one tangle onto the other
would carry the disc of the circle beside off the axis, and contract the circle around off it. -/
theorem not_isotopicRelBoundary_besideAxis_aroundAxis :
    besideAxis.HasMatchedEnds ∧ aroundAxis.HasMatchedEnds ∧
      (∀ z : ℂ, (z, (0 : ℝ)) ∈ besideAxis.carrier ↔ (z, (0 : ℝ)) ∈ aroundAxis.carrier) ∧
      ¬ besideAxis.IsotopicRelBoundary aroundAxis := by
  refine ⟨fun z => by simp [besideAxis, mem_axisLoop],
    fun z => by simp [aroundAxis, mem_axisLoop],
    fun z => by simp [besideAxis, aroundAxis, mem_axisLoop], ?_⟩
  rintro ⟨H, hH, hd, -, hfix, himg⟩
  have one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hs, hm, g, hg, hgm, hinv⟩ := hd 1 one_mem
  obtain ⟨h, hdef⟩ : ∃ h : ℂ × ℝ → ℂ × ℝ, h = fun x => H (x, 1) := ⟨_, rfl⟩
  have hinj : InjOn h cylinder := hdef ▸ injOn_of_isCylinderDiffeomorphism (hd 1 one_mem)
  have hfix1 : ∀ x ∈ cylinder \ openCylinder, h x = x := hdef ▸ hfix 1 one_mem
  rw [← hdef] at hs hm hinv himg
  clear hd hfix hH hdef H
  -- the axis goes onto itself
  have haxis : ∀ s ∈ Icc (0 : ℝ) 1, (h ((0 : ℂ), s)).1 = 0 := by
    intro s hs01
    by_contra hne
    have hpath : ContinuousOn (fun t : ℝ => ‖(h ((0 : ℂ), t)).1‖) (Icc 0 s) :=
      (continuous_fst.comp_continuousOn (hs.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
          ⟨by simp, ht.1, ht.2.trans hs01.2⟩)).norm
    have hval : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(h ((0 : ℂ), t)).1‖ = 0 ∨ ‖(h ((0 : ℂ), t)).1‖ = 1 / 2 := fun t ht => by
      have ht' : h ((0 : ℂ), t) ∈ aroundAxis.carrier := himg ▸ ⟨_,
        (show ((0 : ℂ), t) ∈ besideAxis.carrier from (mem_axisLoop _ _ _).2 (Or.inl ⟨rfl, ht⟩)),
          rfl⟩
      rcases (mem_axisLoop _ _ _).1 ht' with h' | h'
      · exact Or.inl (by simp [h'.1])
      · exact Or.inr (by simpa using h'.1)
    have h00 : ‖(h ((0 : ℂ), 0)).1‖ = 0 := by
      have h' := hfix1 ((0 : ℂ), 0) ⟨by simp [cylinder], by simp [openCylinder]⟩
      simp [h']
    rcases hval s hs01 with h' | h'
    · exact hne (norm_eq_zero.1 h')
    · obtain ⟨t, ht, htv⟩ := intermediate_value_Icc hs01.1 hpath
        (show (1 / 4 : ℝ) ∈ Icc _ _ from ⟨by rw [h00]; norm_num, by rw [h']; norm_num⟩)
      rcases hval t ⟨ht.1, ht.2.trans hs01.2⟩ with h'' | h'' <;>
        norm_num [show ‖(h ((0 : ℂ), t)).1‖ = 1 / 4 from htv] at h''
  -- the circle around comes from the circle beside
  let w : Circle → ℂ × ℝ := fun u => ((1 / 2 : ℝ) • (u : ℂ), 1 / 2)
  have hwc : ∀ u, w u ∈ cylinder := fun u => by norm_num [w, cylinder, norm_smul, Circle.norm_coe]
  have hw : ∀ u, ‖(g (w u)).1 - (1 / 2 : ℂ)‖ = 1 / 4 ∧ (g (w u)).2 = 1 / 2 := fun u => by
    have hu : w u ∈ aroundAxis.carrier := (mem_axisLoop _ _ _).2 (Or.inr (by norm_num [w, norm_smul, Circle.norm_coe]))
    rw [← himg] at hu
    obtain ⟨y, hy, hyw⟩ := hu
    have hgy : g (w u) = y := by rw [← hyw]; exact hinv.1 (carrier_subset _ hy)
    rw [hgy]
    rcases (mem_axisLoop _ _ _).1 hy with h' | h'
    · obtain ⟨z, t⟩ := y
      obtain ⟨rfl, ht⟩ := h'
      have h' := haxis t ht
      rw [show h ((0 : ℂ), t) = w u from hyw] at h'
      simpa [w] using congrArg norm h'
    · simpa using h'
  have hgc : Continuous fun u => g (w u) := hg.continuousOn.comp_continuous
    (((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).const_smul (1 / 2 : ℝ)).prodMk continuous_const) hwc
  -- contract it in the disc beside the axis and carry the contraction back
  let D : unitInterval × Circle → ℂ × ℝ := fun p =>
    ((1 / 2 : ℂ) + (1 - (p.1 : ℝ)) • ((g (w p.2)).1 - (1 / 2 : ℂ)), 1 / 2)
  have hDc : Continuous D := by
    refine Continuous.prodMk ?_ continuous_const
    exact continuous_const.add (Continuous.smul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      (((continuous_fst.comp hgc).comp continuous_snd).sub continuous_const))
  have hD : ∀ p, ‖(D p).1 - (1 / 2 : ℂ)‖ ≤ 1 / 4 := fun p => by
    simp only [D, add_sub_cancel_left, norm_smul, (hw p.2).1, Real.norm_eq_abs]
    nlinarith [p.1.2.1, p.1.2.2, abs_of_nonneg (show (0 : ℝ) ≤ 1 - (p.1 : ℝ) by linarith [p.1.2.2])]
  have hDm : ∀ p, D p ∈ cylinder := fun p => by
    have h' := norm_le_insert' (D p).1 (1 / 2 : ℂ)
    have := hD p
    norm_num at h'
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), by norm_num [D]⟩
  have hne : ∀ p, (h (D p)).1 ≠ 0 := fun p hp => by
    have hmem : ((0 : ℂ), (h (D p)).2) ∈ aroundAxis.carrier :=
      (mem_axisLoop _ _ _).2 (Or.inl ⟨rfl, (hm (hDm p)).2⟩)
    rw [← himg] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    obtain rfl := hinj (carrier_subset _ hy) (hDm p)
      (hye.trans (Prod.ext hp.symm rfl))
    have h1 := hD p
    rcases (mem_axisLoop _ _ _).1 hy with h' | h'
    · norm_num [h'.1] at h1
    · have h2 : ‖(h (D p)).1‖ = 0 := by simp [hp]
      have hc : h (D p) ∈ aroundAxis.carrier := himg ▸ ⟨_, hy, rfl⟩
      rcases (mem_axisLoop _ _ _).1 hc with h'' | h''
      · -- a point of the circle beside would go to the axis, which is the image of the axis
        obtain ⟨t, ht, hte⟩ : ∃ t ∈ Icc (0 : ℝ) 1, h ((0 : ℂ), t) = h (D p) := by
          have hax : ContinuousOn (fun t : ℝ => (h ((0 : ℂ), t)).2) (Icc 0 1) :=
            continuous_snd.comp_continuousOn (hs.continuousOn.comp
              (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨by simp, ht⟩)
          have e0 := hfix1 ((0 : ℂ), 0) ⟨by simp [cylinder], by simp [openCylinder]⟩
          have e1 := hfix1 ((0 : ℂ), 1) ⟨by simp [cylinder], by simp [openCylinder]⟩
          obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hax
            (show (h (D p)).2 ∈ Icc _ _ by
              simpa [show h ((0 : ℂ), 0) = _ from e0, show h ((0 : ℂ), 1) = _ from e1] using h''.2)
          exact ⟨t, ht, Prod.ext ((haxis t ht).trans hp.symm) htv⟩
        have h3 := hinj
          (show ((0 : ℂ), t) ∈ cylinder from ⟨by simp, ht⟩) (hDm p) hte
        norm_num [← h3] at h1
      · linarith [show ‖(h (D p)).1‖ = 1 / 2 by simpa using h''.1]
  have hhc : Continuous fun p => (h (D p)).1 :=
    continuous_fst.comp (hs.continuousOn.comp_continuous hDc hDm)
  let N : unitInterval × Circle → Circle := fun p =>
    ⟨‖(h (D p)).1‖⁻¹ • (h (D p)).1,
      by simp [Submonoid.unitSphere, norm_ne_zero_iff.2 (hne p)]⟩
  have hNc : Continuous N :=
    ((hhc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hhc).subtype_mk _
  have hN0 : ∀ u, N (0, u) = u := fun u => by
    have hD0 : D (0, u) = g (w u) := Prod.ext (by simp [D]) (by simp [D, (hw u).2])
    apply Circle.ext
    show ‖(h (D (0, u))).1‖⁻¹ • (h (D (0, u))).1 = (u : ℂ)
    rw [hD0, show h (g (w u)) = w u from hinv.2 (hwc u)]
    simp [w, Circle.norm_coe]
  have hN1 : ∀ u, N (1, u) = N (1, 1) := fun u => by
    apply Circle.ext
    simp [N, D]
  have hhom : ContinuousMap.Homotopic (ContinuousMap.id Circle)
      (ContinuousMap.const Circle (N (1, 1))) :=
    ⟨⟨⟨N, hNc⟩, hN0, hN1⟩⟩
  simpa [Circle.degree_id, Circle.degree_const] using Circle.degree_eq_of_homotopic hhom

/-! ### Ends at the standard points of the real axis -/

/-- The point number `k` of `n` evenly spaced points of the interval `(-1, 1)`. -/
def stdPoint (n : ℕ) (k : Fin n) : ℝ := -1 + 2 * ((k : ℝ) + 1) / (n + 1)

/-- The set `P_n` of `n` evenly spaced points on the real axis in the open disc. -/
def stdEnds (n : ℕ) : Set ℂ := range fun k => (stdPoint n k : ℂ)

/-- The evenly spaced points are increasing and inside the disc. -/
theorem stdPoint_spec (n : ℕ) :
    StrictMono (stdPoint n) ∧ ∀ k, |stdPoint n k| < 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · have h : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
    simp only [stdPoint, add_lt_add_iff_left]
    exact div_lt_div_of_pos_right (by linarith) hn
  · have h : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h1 : 0 < 2 * (((k : ℕ) : ℝ) + 1) / (n + 1) := by positivity
    have h2 : 2 * (((k : ℕ) : ℝ) + 1) / (n + 1) < 2 := by
      rw [div_lt_iff₀ hn]
      linarith
    simp only [stdPoint, abs_lt]
    constructor <;> linarith

/-- A smooth increasing function takes prescribed increasing values at given points of `(-1, 1)`
and keeps the closed interval away from its ends. -/
theorem exists_increasing_fit {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxr : ∀ k, |x k| < 1) (hyr : ∀ k, |y k| < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ k, g (x k) = y k) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, |g t| < 1 := by
  cases n with
  | zero =>
    refine ⟨fun t => t / 2, by fun_prop, fun t => ?_, fun k => k.elim0, fun t ht => ?_⟩
    · simp
    · rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  | succ m =>
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        (∀ k : Fin m, ε * (x k.succ - x k.castSucc) < y k.succ - y k.castSucc) ∧
          y (Fin.last m) + 2 * ε < 1 ∧ -1 < y 0 - 2 * ε := by
      refine ((Filter.eventually_all.2 fun k => ?_).and (Filter.Eventually.and ?_ ?_)).filter_mono
        nhdsWithin_le_nhds
      · refine (by fun_prop : Continuous fun ε : ℝ => ε * (x k.succ - x k.castSucc)).tendsto' 0 0
          (zero_mul _) |>.eventually (eventually_lt_nhds ?_)
        exact sub_pos.2 (hy k.castSucc_lt_succ)
      · refine (by fun_prop : Continuous fun ε : ℝ => y (Fin.last m) + 2 * ε).tendsto' 0 _
          (by ring) |>.eventually (eventually_lt_nhds (abs_lt.1 (hyr _)).2)
      · refine (by fun_prop : Continuous fun ε : ℝ => y 0 - 2 * ε).tendsto' 0 _
          (by ring) |>.eventually (eventually_gt_nhds (abs_lt.1 (hyr _)).1)
    obtain ⟨ε, ⟨hεk, hε1, hε0⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    set δ : Fin m → ℝ := fun k => y k.succ - y k.castSucc - ε * (x k.succ - x k.castSucc) with hδ
    set S : Fin m → ℝ → ℝ := fun j t =>
      Real.smoothTransition ((t - x j.castSucc) / (x j.succ - x j.castSucc)) with hS
    set g : ℝ → ℝ := fun t => y 0 + ε * (t - x 0) + ∑ j, δ j * S j t with hg
    have hΔ : ∀ j : Fin m, 0 < x j.succ - x j.castSucc := fun j =>
      sub_pos.2 (hx j.castSucc_lt_succ)
    have hS0 : ∀ j t, t ≤ x j.castSucc → S j t = 0 := fun j t ht =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (hΔ j).le)
    have hS1 : ∀ j t, x j.succ ≤ t → S j t = 1 := fun j t ht =>
      Real.smoothTransition.one_of_one_le ((one_le_div (hΔ j)).2 (by linarith))
    have hSm : ∀ j, Monotone (S j) := fun j a b hab =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (hΔ j).le)
    have hSd : ∀ j, ContDiff ℝ ∞ (S j) := fun j =>
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hδ0 : ∀ j, 0 ≤ δ j := fun j => by linarith [hεk j]
    have hval : ∀ k, g (x k) = y k := by
      intro k
      induction k using Fin.induction with
      | zero =>
        rw [hg]
        simp only
        rw [Finset.sum_eq_zero fun j _ => by
          rw [hS0 j _ (hx.monotone (Fin.zero_le _)), mul_zero]]
        ring
      | succ i ih =>
        have hd : ∑ j, δ j * S j (x i.succ) - ∑ j, δ j * S j (x i.castSucc) = δ i := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · rw [hS1 i _ le_rfl, hS0 i _ le_rfl]
            ring
          · intro j _ hji
            rcases lt_or_gt_of_ne hji with h | h
            · rw [hS1 j _ (hx.monotone (Fin.succ_le_castSucc_iff.2 h)),
                hS1 j _ (hx.monotone (Fin.succ_le_succ_iff.2 h.le)), sub_self]
            · rw [hS0 j _ (hx.monotone (Fin.castSucc_le_castSucc_iff.2 h.le)),
                hS0 j _ (hx.monotone (Fin.succ_le_castSucc_iff.2 h)), sub_self]
          · exact fun h => absurd (Finset.mem_univ i) h
        simp only [hg] at ih ⊢
        simp only [hδ] at hd ih ⊢
        linarith
    have hderiv : ∀ t, 0 < deriv g t := fun t => by
      have hd : HasDerivAt g (ε * 1 + ∑ j, δ j * deriv (S j) t) t :=
        ((((hasDerivAt_id' t).sub_const _).const_mul ε).const_add _).add
          (HasDerivAt.fun_sum fun j _ =>
            (((hSd j).differentiable (by simp) t).hasDerivAt).const_mul (δ j))
      rw [hd.deriv]
      exact add_pos_of_pos_of_nonneg (by simpa using hε)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hδ0 j) (hSm j).deriv_nonneg)
    have hmono : Monotone g := (strictMono_of_deriv_pos hderiv).monotone
    refine ⟨g, contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)) |>.add
      (ContDiff.sum fun j _ => contDiff_const.mul (hSd j)), hderiv, hval, fun t ht => ?_⟩
    have hlo : y 0 - 2 * ε ≤ g (-1) := by
      have h0 : ∀ j : Fin m, S j (-1) = 0 := fun j => hS0 j _ (abs_lt.1 (hxr _)).1.le
      simp only [hg, h0, mul_zero, Finset.sum_const_zero, add_zero]
      nlinarith [hε, (abs_lt.1 (hxr 0)).2]
    have hhi : g 1 ≤ y (Fin.last m) + 2 * ε := by
      have h1 : ∀ j : Fin m, S j 1 = S j (x (Fin.last m)) := fun j => by
        rw [hS1 j _ (abs_lt.1 (hxr _)).2.le, hS1 j _ (hx.monotone (Fin.le_last _))]
      rw [← hval (Fin.last m)]
      simp only [hg, h1]
      nlinarith [hε, (abs_lt.1 (hxr (Fin.last m))).1]
    rw [abs_lt]
    exact ⟨by linarith [hmono ht.1], by linarith [hmono ht.2]⟩

/-- The image of a tangle under a smooth map that keeps heights and is injective on it. -/
def pushBy (T : BalancedTangle n c) (Φ : ℂ × ℝ → ℂ × ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (hh : ∀ p, (Φ p).2 = p.2) (hinj : InjOn Φ T.carrier) (hn : ∀ p ∈ T.carrier, ‖(Φ p).1‖ < 1)
    (hd : ∀ f : ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → ∀ t, f t ∈ T.carrier → deriv f t ≠ 0 →
      ((deriv f t).2 ≠ 0 ∨ f t ∈ openCylinder) → deriv (Φ ∘ f) t ≠ 0) :
    BalancedTangle n c where
  arc i := Φ ∘ T.arc i
  circle j := Φ ∘ T.circle j
  arc_contDiff i := hΦ.comp (T.arc_contDiff i)
  circle_contDiff j := hΦ.comp (T.circle_contDiff j)
  circle_periodic j := (T.circle_periodic j).comp Φ
  arc_deriv_ne_zero i t ht := by
    refine hd _ (T.arc_contDiff i) t (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
      (T.arc_deriv_ne_zero i t ht) ?_
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl (T.arc_zero_transverse i)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inl (T.arc_one_transverse i)
    exact Or.inr (T.arc_mem_openCylinder i t ⟨h0, h1⟩)
  circle_deriv_ne_zero j t := hd _ (T.circle_contDiff j) t (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))
    (T.circle_deriv_ne_zero j t) (Or.inr (T.circle_mem_openCylinder j t))
  arc_injective i i' t ht t' ht' h := T.arc_injective i i' t ht t' ht'
    (hinj (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)) (Or.inl (mem_iUnion.2 ⟨i', t', ht', rfl⟩)) h)
  circle_injective j j' t ht t' ht' h := T.circle_injective j j' t ht t' ht'
    (hinj (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)) (Or.inr (mem_iUnion.2 ⟨j', t', rfl⟩)) h)
  arc_ne_circle i j t ht t' h := T.arc_ne_circle i j t ht t'
    (hinj (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)) (Or.inr (mem_iUnion.2 ⟨j, t', rfl⟩)) h)
  arc_mem_openCylinder i t ht :=
    ⟨mem_ball_zero_iff.2 (hn _ (Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩))),
      (hh (T.arc i t)).symm ▸ (T.arc_mem_openCylinder i t ht).2⟩
  circle_mem_openCylinder j t :=
    ⟨mem_ball_zero_iff.2 (hn _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))),
      (hh (T.circle j t)).symm ▸ (T.circle_mem_openCylinder j t).2⟩
  arc_zero_mem i :=
    ⟨mem_ball_zero_iff.2 (hn _ (Or.inl (mem_iUnion.2 ⟨i, 0, by simp, rfl⟩))),
      (hh (T.arc i 0)).symm ▸ (T.arc_zero_mem i).2⟩
  arc_one_mem i :=
    ⟨mem_ball_zero_iff.2 (hn _ (Or.inl (mem_iUnion.2 ⟨i, 1, by simp, rfl⟩))),
      (hh (T.arc i 1)).symm ▸ (T.arc_one_mem i).2⟩
  arc_zero_transverse i := by
    have h := hasDerivAt_height (hΦ.comp (T.arc_contDiff i)) 0
    simp only [Function.comp_apply, hh] at h
    rw [h.unique (hasDerivAt_height (T.arc_contDiff i) 0)]
    exact T.arc_zero_transverse i
  arc_one_transverse i := by
    have h := hasDerivAt_height (hΦ.comp (T.arc_contDiff i)) 1
    simp only [Function.comp_apply, hh] at h
    rw [h.unique (hasDerivAt_height (T.arc_contDiff i) 1)]
    exact T.arc_one_transverse i
  balanced := by
    simp only [Function.comp_apply, hh]
    exact T.balanced

/-- The points of the image of a tangle are the images of its points. -/
theorem carrier_pushBy (T : BalancedTangle n c) (Φ : ℂ × ℝ → ℂ × ℝ) (hΦ hh hinj hn hd) :
    (pushBy T Φ hΦ hh hinj hn hd).carrier = Φ '' T.carrier := by
  simp only [carrier, pushBy, image_union, image_iUnion, image_comp, range_comp]

/-- The rotation of the disc by the angle `θ`. -/
def rotBy (θ : ℝ) (z : ℂ) : ℂ := Complex.exp ((θ : ℝ) * Complex.I) * z

/-- A rotation keeps the distance from the axis. -/
theorem norm_rotBy (θ : ℝ) (z : ℂ) : ‖rotBy θ z‖ = ‖z‖ := by
  rw [rotBy, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A point of a tangle at an end level is an end. -/
theorem mem_range_endOf_of_level (T : BalancedTangle n c) {p : ℂ × ℝ} (hp : p ∈ T.carrier)
    (hp2 : p.2 = 0 ∨ p.2 = 1) : p ∈ range (endOf T) :=
  mem_range_endOf T hp fun h => by
    have h2 := h.2
    rcases hp2 with e | e <;> simp [e] at h2

/-- Some small rotation clockwise puts the real parts of the ends in the order of the ends at all
times of a deformation. -/
theorem exists_rotation_ordered {F : ℝ → BalancedTangle n c}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) (hk : KeepsEndOrder F) :
    ∃ θ < 0, ∀ α ∈ Ico θ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ (F u).carrier, ∀ q ∈ (F u).carrier,
      p.2 = q.2 → (p.2 = 0 ∨ p.2 = 1) → Precedes p.1 q.1 → (rotBy α p.1).re < (rotBy α q.1).re := by
  have hre : ∀ (θ : ℝ) z, (rotBy θ z).re = Real.cos θ * z.re - Real.sin θ * z.im := fun θ z => by
    rw [rotBy, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hc : ∀ a, Continuous fun u => endOf (F u) a := fun a =>
    (hF a.1).continuous.comp (continuous_id.prodMk continuous_const)
  have hlev : ∀ a u v, (endOf (F u) a).2 = (endOf (F v) a).2 := fun a =>
    eq_of_zero_or_one (continuous_snd.comp (hc a)) fun u => (endOf_mem (F u) a).2.2
  have hmem : ∀ b : Bool, (bif b then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ) := fun b => by
    cases b <;> simp
  have hev : ∀ᶠ α in nhds (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, α < 0 → ∀ a b : Fin n × Bool,
      (endOf (F u) a).2 = (endOf (F u) b).2 → Precedes (endOf (F u) a).1 (endOf (F u) b).1 →
        (rotBy α (endOf (F u) a).1).re < (rotBy α (endOf (F u) b).1).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have hab : ∀ a b, ∀ᶠ z : ℝ × ℝ in nhds (0, u), z.1 < 0 →
        (endOf (F z.2) a).2 = (endOf (F z.2) b).2 →
          Precedes (endOf (F z.2) a).1 (endOf (F z.2) b).1 →
            (rotBy z.1 (endOf (F z.2) a).1).re < (rotBy z.1 (endOf (F z.2) b).1).re := by
      intro a b
      by_cases h : (endOf (F u) a).2 = (endOf (F u) b).2 ∧
          Precedes (endOf (F u) a).1 (endOf (F u) b).1
      · have hca : ∀ a, Continuous fun z : ℝ × ℝ => (endOf (F z.2) a).1 := fun a =>
          continuous_fst.comp ((hc a).comp continuous_snd)
        rcases h.2 with h1 | ⟨-, h1⟩
        · have hcr : Continuous fun z : ℝ × ℝ =>
              (rotBy z.1 (endOf (F z.2) b).1).re - (rotBy z.1 (endOf (F z.2) a).1).re := by
            have := hca a
            have := hca b
            simp only [hre]
            fun_prop
          refine ((hcr.tendsto' (0, u) _ rfl).eventually (eventually_gt_nhds (b := 0) ?_)).mono
            fun z hz _ _ _ => sub_pos.1 hz
          simpa [hre] using h1
        · have hci : Continuous fun z : ℝ × ℝ =>
              (endOf (F z.2) b).1.im - (endOf (F z.2) a).1.im :=
            (Complex.continuous_im.comp (hca b)).sub (Complex.continuous_im.comp (hca a))
          filter_upwards [(hci.tendsto' (0, u) _ rfl).eventually (eventually_gt_nhds (b := 0)
            (sub_pos.2 h1)), (continuous_fst.tendsto' (0, u) (0 : ℝ) rfl).eventually
              (eventually_gt_nhds (neg_lt_zero.2 (half_pos Real.pi_pos)))] with z hz hz1 hz0 _ hp
          have h2 := Real.sin_neg_of_neg_of_neg_pi_lt hz0 (by linarith [Real.pi_pos])
          have h3 := Real.cos_pos_of_mem_Ioo ⟨hz1, by linarith [Real.pi_pos]⟩
          have h4 : (endOf (F z.2) a).1.re ≤ (endOf (F z.2) b).1.re := by
            rcases hp with hp | hp
            exacts [hp.le, hp.1.le]
          rw [hre, hre]
          nlinarith [mul_nonneg h3.le (sub_nonneg.2 h4), mul_pos (neg_pos.2 h2) hz]
      · refine Filter.Eventually.of_forall fun z _ he hp => absurd ⟨?_, ?_⟩ h
        · rw [hlev a u z.2, hlev b u z.2, he]
        · exact hk z.2 u a.1 b.1 _ (hmem a.2) _ (hmem b.2) he hp
    exact (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hab a b).mono
      fun z hz h0 a b => hz a b h0
  obtain ⟨δ, hδ, hδα⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨-(δ / 2), by linarith, fun α hα u hu p hp q hq hpq hp2 h => ?_⟩
  obtain ⟨a, rfl⟩ := mem_range_endOf_of_level (F u) hp hp2
  obtain ⟨b, rfl⟩ := mem_range_endOf_of_level (F u) hq (hpq ▸ hp2)
  exact hδα (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hα.1, hα.2])
    u hu hα.2 a b hpq h

/-- After the rotation by `θ` different ends of one level have different real parts. -/
def Separates (θ : ℝ) (T : BalancedTangle n c) : Prop :=
  ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = q.2 → (p.2 = 0 ∨ p.2 = 1) →
    (rotBy θ p.1).re = (rotBy θ q.1).re → p = q

/-- Ends whose real parts are in the order of the ends are different. -/
theorem separates_of_ordered {θ : ℝ} {T : BalancedTangle n c}
    (h : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = q.2 → (p.2 = 0 ∨ p.2 = 1) → Precedes p.1 q.1 →
      (rotBy θ p.1).re < (rotBy θ q.1).re) : Separates θ T := fun p hp q hq he h2 hre => by
  by_contra hne
  rcases precedes_or_precedes fun e => hne (Prod.ext e he) with h' | h'
  exacts [(h p hp q hq he h2 h').ne hre, (h q hq p hp he.symm (he ▸ h2) h').ne hre.symm]

/-- An increasing function moves the rotated ends of one level to the standard points. -/
theorem exists_level_fit (T : BalancedTangle n c) {θ : ℝ} (hsep : Separates θ T) {v : ℝ}
    (hv : v = 0 ∨ v = 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, |g t| < 1) ∧
      (fun p : ℂ × ℝ => g (rotBy θ p.1).re) '' {p ∈ T.carrier | p.2 = v} = range (stdPoint n) := by
  have hfin : {p ∈ T.carrier | p.2 = v}.Finite :=
    (finite_range (endOf T)).subset fun p hp =>
      mem_range_endOf_of_level T hp.1 (hp.2.symm ▸ hv)
  have hinj : InjOn (fun p : ℂ × ℝ => (rotBy θ p.1).re) {p ∈ T.carrier | p.2 = v} :=
    fun p hp q hq h => hsep p hp.1 q hq.1 (hp.2.trans hq.2.symm) (hp.2.symm ▸ hv) h
  have hfi := hfin.image fun p : ℂ × ℝ => (rotBy θ p.1).re
  have hcard : hfi.toFinset.card = n := by
    rw [← ncard_eq_toFinset_card _ hfi, hinj.ncard_image]
    rcases hv with rfl | rfl
    exacts [(ncard_levels T).1, (ncard_levels T).2]
  obtain ⟨g, hg, hg', hgx, hgr⟩ := exists_increasing_fit
    (Finset.orderEmbOfFin _ hcard) (stdPoint n) (Finset.orderEmbOfFin _ hcard).strictMono
    (stdPoint_spec n).1 (fun k => by
      obtain ⟨p, hp, hpk⟩ := (Finite.mem_toFinset hfi).1 (Finset.orderEmbOfFin_mem _ hcard k)
      exact hpk ▸ (Complex.abs_re_le_norm _).trans_lt
        ((norm_rotBy θ p.1).trans_lt (norm_lt_one T hp.1))) (stdPoint_spec n).2
  refine ⟨g, hg, hg', hgr, ?_⟩
  rw [show (fun p : ℂ × ℝ => g (rotBy θ p.1).re) = g ∘ fun p : ℂ × ℝ => (rotBy θ p.1).re from rfl,
    image_comp, ← Finite.coe_toFinset hfi, ← Finset.range_orderEmbOfFin _ hcard, ← range_comp]
  exact congrArg range (funext hgx)

/-- The position of the real coordinate `x` at height `t` when the disc has been moved. -/
def moveRe (g₀ g₁ : ℝ → ℝ) (σ t x : ℝ) : ℝ :=
  (1 - σ) * x + σ * ((1 - t) * g₀ x + t * g₁ x)

/-- The factor of the imaginary coordinate at height `t`: it is `0` only at the end levels at the
last time. -/
def moveIm (κ σ t : ℝ) : ℝ := (1 - σ) + σ * ((1 - Real.cos (Real.pi * t) ^ 2) * κ)

/-- The motion of the cylinder at time `σ` that makes ends real: each level is turned and then
moved coordinatewise. -/
def standardise (θ κ : ℝ) (g₀ g₁ : ℝ → ℝ) (σ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ((moveRe g₀ g₁ σ p.2 (rotBy (σ * θ) p.1).re : ℂ) +
    ((moveIm κ σ p.2 * (rotBy (σ * θ) p.1).im : ℝ) : ℂ) * Complex.I, p.2)

/-- The coordinates of the moved point. -/
theorem standardise_coord (θ κ : ℝ) (g₀ g₁ : ℝ → ℝ) (σ : ℝ) (p : ℂ × ℝ) :
    (standardise θ κ g₀ g₁ σ p).1.re = moveRe g₀ g₁ σ p.2 (rotBy (σ * θ) p.1).re ∧
      (standardise θ κ g₀ g₁ σ p).1.im = moveIm κ σ p.2 * (rotBy (σ * θ) p.1).im := by
  simp [standardise]

/-- The imaginary factor is non-negative, and `0` only at the end levels at time `1`. -/
theorem moveIm_spec {κ σ t : ℝ} (hκ : 0 < κ) (hσ : σ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ moveIm κ σ t ∧ (moveIm κ σ t = 0 → σ = 1 ∧ (t = 0 ∨ t = 1)) := by
  have h' : 0 ≤ σ * ((1 - Real.cos (Real.pi * t) ^ 2) * κ) :=
    mul_nonneg hσ.1 (mul_nonneg (sub_nonneg.2 (Real.cos_sq_le_one _)) hκ.le)
  refine ⟨by simp only [moveIm]; linarith [hσ.2], fun h => ?_⟩
  simp only [moveIm] at h
  have hs : σ = 1 := by linarith [hσ.2]
  refine ⟨hs, ?_⟩
  rw [hs, sub_self, zero_add, one_mul] at h
  by_contra hne
  push Not at hne
  have hsin : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (ht.1.lt_of_ne' hne.1))
    (by nlinarith [Real.pi_pos, ht.2.lt_of_ne hne.2])
  have := (mul_eq_zero.1 h).resolve_right hκ.ne'
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]

/-- A convex mean of a positive number with `1` is positive. -/
theorem mean_pos {σ a : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (ha : 0 < a) : 0 < (1 - σ) * 1 + σ * a := by
  rcases hσ.1.eq_or_lt with e | e
  · rw [← e]; norm_num
  · nlinarith [hσ.2]

/-- At every time and height the real coordinate moves increasingly. -/
theorem moveRe_strictMono {g₀ g₁ : ℝ → ℝ} (h₀ : Differentiable ℝ g₀) (h₁ : Differentiable ℝ g₁)
    (h₀' : ∀ x, 0 < deriv g₀ x) (h₁' : ∀ x, 0 < deriv g₁ x) {σ t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono (moveRe g₀ g₁ σ t) := by
  refine strictMono_of_deriv_pos fun x => ?_
  have hd : HasDerivAt (moveRe g₀ g₁ σ t)
      ((1 - σ) * 1 + σ * ((1 - t) * deriv g₀ x + t * deriv g₁ x)) x :=
    ((hasDerivAt_id' x).const_mul _).fun_add
      ((((h₀ x).hasDerivAt.const_mul _).fun_add ((h₁ x).hasDerivAt.const_mul _)).const_mul _)
  rw [hd.deriv]
  refine mean_pos hσ ?_
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]; simpa using h₀' x
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (h₀' x).le)
      (mul_pos e (h₁' x))

/-- The motion is smooth in time and place together. -/
theorem contDiff_standardise (θ κ : ℝ) {g₀ g₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ g₀)
    (h₁ : ContDiff ℝ ∞ g₁) :
    ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => standardise θ κ g₀ g₁ q.1 q.2 := by
  have hrd : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => rotBy (q.1 * θ) q.2.1 :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul
      contDiff_const).cexp.mul (contDiff_fst.comp contDiff_snd)
  have hre := Complex.reCLM.contDiff.comp hrd
  have him := Complex.imCLM.contDiff.comp hrd
  have ht : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 := contDiff_fst
  refine ContDiff.prodMk ((Complex.ofRealCLM.contDiff.comp ?_).add
    ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)) ht
  · exact ((contDiff_const.sub hσ).mul hre).add (hσ.mul
      (((contDiff_const.sub ht).mul (h₀.comp hre)).add (ht.mul (h₁.comp hre))))
  · exact ((contDiff_const.sub hσ).add (hσ.mul ((contDiff_const.sub
      ((contDiff_const.mul ht).cos.pow 2)).mul contDiff_const))).mul him

/-- The motion keeps different points of the tangle different. -/
theorem standardise_injOn (T : BalancedTangle n c) {θ κ σ : ℝ} {g₀ g₁ : ℝ → ℝ}
    (hκ : 0 < κ) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (moveRe g₀ g₁ σ t)) (hsep : Separates θ T) :
    InjOn (standardise θ κ g₀ g₁ σ) T.carrier := by
  intro p hp q hq h
  have h2 : p.2 = q.2 := (congrArg Prod.snd h :)
  have hr := congrArg (fun w : ℂ × ℝ => w.1.re) h
  have hi := congrArg (fun w : ℂ × ℝ => w.1.im) h
  simp only [(standardise_coord θ κ g₀ g₁ σ _).1, (standardise_coord θ κ g₀ g₁ σ _).2,
    ← h2] at hr hi
  have ht := (carrier_subset T hp).2
  have hx := (hmono _ ht).injective hr
  rcases eq_or_ne (moveIm κ σ p.2) 0 with hz | hz
  · obtain ⟨rfl, hp2⟩ := (moveIm_spec hκ hσ ht).2 hz
    exact hsep p hp q hq h2 hp2 (by simpa using hx)
  · exact Prod.ext (mul_left_cancel₀ (Complex.exp_ne_zero _)
      (Complex.ext hx (mul_left_cancel₀ hz hi))) h2

/-- The motion keeps the tangle off the side of the cylinder. -/
theorem norm_standardise_lt (T : BalancedTangle n c) {θ b σ : ℝ} {g₀ g₁ : ℝ → ℝ} (hb : b < 1)
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hg : ∀ x ∈ Icc (-1 : ℝ) 1, |g₀ x| ≤ b ∧ |g₁ x| ≤ b)
    {p : ℂ × ℝ} (hp : p ∈ T.carrier) : ‖(standardise θ (1 - b) g₀ g₁ σ p).1‖ < 1 := by
  set w := rotBy (σ * θ) p.1 with hw
  set v : ℂ := ((1 - p.2) * g₀ w.re + p.2 * g₁ w.re : ℝ) +
    (((1 - Real.cos (Real.pi * p.2) ^ 2) * (1 - b) * w.im : ℝ) : ℂ) * Complex.I with hv
  have he : (standardise θ (1 - b) g₀ g₁ σ p).1 = (1 - σ) • w + σ • v :=
    Complex.ext (by simp [standardise, moveRe, hv, ← hw, -Complex.ofReal_cos,
        -Complex.ofReal_mul, -Complex.ofReal_pow]; ring)
      (by simp [standardise, moveIm, hv, ← hw, -Complex.ofReal_cos, -Complex.ofReal_mul,
        -Complex.ofReal_pow]; ring)
  have hwn : ‖w‖ < 1 := (norm_rotBy _ _).trans_lt (norm_lt_one T hp)
  obtain ⟨ht0, ht1⟩ := (carrier_subset T hp).2
  obtain ⟨hm0, hm1⟩ := hg w.re (abs_le.1 ((Complex.abs_re_le_norm w).trans hwn.le))
  have hvn : ‖v‖ < 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im v).trans_lt ?_
    have him1 : |w.im| < 1 := (Complex.abs_im_le_norm w).trans_lt hwn
    have hc := Real.cos_sq_le_one (Real.pi * p.2)
    have h1 : |(1 - p.2) * g₀ w.re + p.2 * g₁ w.re| ≤ b := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
      nlinarith
    have h2 : |(1 - Real.cos (Real.pi * p.2) ^ 2) * (1 - b) * w.im| < 1 - b := by
      rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 hb), abs_of_nonneg (sub_nonneg.2 hc)]
      calc (1 - Real.cos (Real.pi * p.2) ^ 2) * (1 - b) * |w.im|
          ≤ 1 * (1 - b) * |w.im| := by
            have := sq_nonneg (Real.cos (Real.pi * p.2))
            gcongr
            linarith
        _ < 1 - b := by nlinarith [sub_pos.2 hb]
    simp only [hv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, mul_one, sub_self, add_zero, zero_add]
    linarith
  rw [he]
  exact mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1) (mem_ball_zero_iff.2 hwn)
    (mem_ball_zero_iff.2 hvn) (sub_nonneg.2 hσ.2) hσ.1 (by ring))

/-- The motion keeps the components immersed. -/
theorem deriv_standardise_ne_zero {θ κ σ : ℝ} {g₀ g₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ g₀)
    (h₁ : ContDiff ℝ ∞ g₁) (h₀' : ∀ x, 0 < deriv g₀ x) (h₁' : ∀ x, 0 < deriv g₁ x) (hκ : 0 < κ)
    (hσ : σ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hne : deriv f t ≠ 0) (hor : (deriv f t).2 ≠ 0 ∨ f t ∈ openCylinder) :
    deriv (standardise θ κ g₀ g₁ σ ∘ f) t ≠ 0 := by
  intro h0
  have hsm : ContDiff ℝ ∞ (standardise θ κ g₀ g₁ σ ∘ f) :=
    ((contDiff_standardise θ κ h₀ h₁).comp (contDiff_const.prodMk contDiff_id)).comp hf
  have hh := hasDerivAt_height hsm t
  rw [h0] at hh
  simp only [Function.comp_apply, standardise, Prod.snd_zero] at hh
  have hb : (deriv f t).2 = 0 := (hasDerivAt_height hf t).unique hh
  have hopen : f t ∈ openCylinder := hor.resolve_left (not_not.2 hb)
  have hf1 : HasDerivAt (fun r => (f r).1) (deriv f t).1 t :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hf.differentiable (by simp) t).hasDerivAt
  set e := Complex.exp ((σ * θ : ℝ) * Complex.I) with he
  have hwre : HasDerivAt (fun r => (rotBy (σ * θ) (f r).1).re) (e * (deriv f t).1).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf1.const_mul e)
  have hwim : HasDerivAt (fun r => (rotBy (σ * θ) (f r).1).im) (e * (deriv f t).1).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf1.const_mul e)
  have hft : HasDerivAt (fun r => (f r).2) 0 t := hb ▸ hasDerivAt_height hf t
  have hd0 : HasDerivAt (standardise θ κ g₀ g₁ σ ∘ f) 0 t :=
    h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt
  have hd1 : HasDerivAt (fun r => (standardise θ κ g₀ g₁ σ (f r)).1) 0 t :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd0
  have hdre : HasDerivAt (fun r => (standardise θ κ g₀ g₁ σ (f r)).1.re) 0 t := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd1
  have hdim : HasDerivAt (fun r => (standardise θ κ g₀ g₁ σ (f r)).1.im) 0 t := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd1
  simp only [(standardise_coord θ κ g₀ g₁ σ _).1, moveRe] at hdre
  simp only [(standardise_coord θ κ g₀ g₁ σ _).2, moveIm] at hdim
  set x := (rotBy (σ * θ) (f t).1).re
  have hG0 := (h₀.differentiable (by simp) x).hasDerivAt.comp t hwre
  have hG1 := (h₁.differentiable (by simp) x).hasDerivAt.comp t hwre
  have er := hdre.unique ((hwre.const_mul (1 - σ)).fun_add
    ((((hft.const_sub 1).fun_mul hG0).fun_add (hft.fun_mul hG1)).const_mul σ))
  have ei := hdim.unique (((((((hft.const_mul Real.pi).cos.fun_pow 2).const_sub 1).mul_const
    κ).const_mul σ).const_add (1 - σ)).fun_mul hwim)
  simp only [Function.comp_apply, neg_zero, zero_mul, mul_zero, zero_add] at er ei
  have hApos : 0 < moveIm κ σ (f t).2 :=
    (moveIm_spec hκ hσ (Ioo_subset_Icc_self hopen.2)).1.lt_of_ne' fun hz => by
      rcases ((moveIm_spec hκ hσ (Ioo_subset_Icc_self hopen.2)).2 hz).2 with e | e
      · exact hopen.2.1.ne' e
      · exact hopen.2.2.ne e
  refine hne (Prod.ext (mul_left_cancel₀ (Complex.exp_ne_zero _ : e ≠ 0) ?_) hb)
  rw [Prod.fst_zero, mul_zero]
  refine Complex.ext ((mul_eq_zero.1 ?_).resolve_left (mean_pos hσ (add_pos
    (mul_pos (sub_pos.2 hopen.2.2) (h₀' x)) (mul_pos hopen.2.1 (h₁' x)))).ne')
    ((mul_eq_zero.1 ?_).resolve_left hApos.ne')
  · linear_combination -er
  · simp only [moveIm]
    linear_combination -ei

/-- The images of a tangle keep the order of its ends if every single map keeps it. -/
theorem keepsEndOrder_of_image {F : ℝ → BalancedTangle n c} {T : BalancedTangle n c}
    {Φ : ℝ → ℂ × ℝ → ℂ × ℝ} (hF : ∀ u i t, (F u).arc i t = Φ u (T.arc i t))
    (hh : ∀ u p, (Φ u p).2 = p.2)
    (hΦ : ∀ u, ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = q.2 → (p.2 = 0 ∨ p.2 = 1) →
      Precedes p.1 q.1 → Precedes (Φ u p).1 (Φ u q).1) : KeepsEndOrder F := by
  intro u v i j s hs t ht he h
  rw [hF, hF, hh, hh] at he
  rw [hF, hF] at h ⊢
  have hend : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), T.arc i s ∈ T.carrier ∧
      ((T.arc i s).2 = 0 ∨ (T.arc i s).2 = 1) := by
    rintro i s (rfl | rfl)
    exacts [⟨(endOf_mem T (i, false)).1, (T.arc_zero_mem i).2⟩,
      ⟨(endOf_mem T (i, true)).1, (T.arc_one_mem i).2⟩]
  obtain ⟨hp, hp2⟩ := hend i s hs
  obtain ⟨hq, hq2⟩ := hend j t ht
  refine hΦ v _ hp _ hq he hp2 ?_
  have hne : (T.arc i s).1 ≠ (T.arc j t).1 := fun e => by
    rw [show T.arc i s = T.arc j t from Prod.ext e he] at h
    exact not_precedes_self _ h
  exact (precedes_or_precedes hne).resolve_right fun h' =>
    not_precedes_self _ (h.trans (hΦ u _ hq _ hp he.symm hq2 h'))

/-- Property. Every balanced tangle is isotopic to one with boundary `(P_n × {0}) ∪ (P_n × {1})`,
which has matched ends, all of them on the real axis. -/
theorem exists_isotopic_standard_ends (T : BalancedTangle n c) :
    ∃ T' : BalancedTangle n c, T.Isotopic T' ∧ T'.HasMatchedEnds ∧
      ∀ z, (z, (0 : ℝ)) ∈ T'.carrier ↔ z ∈ stdEnds n := by
  obtain ⟨θ, hθ, hord⟩ := exists_rotation_ordered (F := fun _ => T)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) fun _ _ _ _ _ _ _ _ _ h => h
  have hsep : Separates θ T := separates_of_ordered (hord θ ⟨le_rfl, hθ⟩ 0 (by simp))
  obtain ⟨g₀, hg₀, hg₀', hg₀r, hg₀i⟩ := exists_level_fit T hsep (Or.inl rfl : (0 : ℝ) = 0 ∨ _)
  obtain ⟨g₁, hg₁, hg₁', hg₁r, hg₁i⟩ := exists_level_fit T hsep (Or.inr rfl : (1 : ℝ) = 0 ∨ _)
  obtain ⟨B, hB, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (hg₀.continuous.abs.max hg₁.continuous.abs).continuousOn
  set b : ℝ := max |g₀ B| |g₁ B| with hb
  have hb1 : b < 1 := max_lt (hg₀r B hB) (hg₁r B hB)
  have hgb : ∀ x ∈ Icc (-1 : ℝ) 1, |g₀ x| ≤ b ∧ |g₁ x| ≤ b := fun x hx => max_le_iff.1 (hmax hx)
  have hσ : ∀ s, 4 * turnSize s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [(turnSize_mem s).1], by linarith [(turnSize_mem s).2]⟩
  have hjoint := contDiff_standardise θ (1 - b) hg₀ hg₁
  let F : ℝ → BalancedTangle n c := fun s =>
    pushBy T (standardise θ (1 - b) g₀ g₁ (4 * turnSize s))
      (hjoint.comp (contDiff_const.prodMk contDiff_id)) (fun _ => rfl)
      (standardise_injOn T (sub_pos.2 hb1) (hσ s) (fun t ht => moveRe_strictMono
        (hg₀.differentiable (by simp)) (hg₁.differentiable (by simp)) hg₀' hg₁' (hσ s) ht) hsep)
      (fun p hp => norm_standardise_lt T hb1 (hσ s) hgb hp)
      (fun f hf t _ hne hor =>
        deriv_standardise_ne_zero hg₀ hg₁ hg₀' hg₁' (sub_pos.2 hb1) (hσ s) hf hne hor)
  have hlev : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ z, (z, v) ∈ (F 1).carrier ↔ z ∈ stdEnds n := by
    intro v hv z
    have hσ1 : 4 * turnSize 1 = 1 := by simp [turnSize]
    have key : ∀ g : ℝ → ℝ, (∀ x, moveRe g₀ g₁ 1 v x = g x) →
        (fun p : ℂ × ℝ => g (rotBy θ p.1).re) '' {p ∈ T.carrier | p.2 = v} = range (stdPoint n) →
        ((z, v) ∈ (F 1).carrier ↔ z ∈ stdEnds n) := by
      intro g hg himg
      have hval : ∀ p : ℂ × ℝ, p.2 = v →
          standardise θ (1 - b) g₀ g₁ (4 * turnSize 1) p = ((g (rotBy θ p.1).re : ℂ), v) := by
        intro p hp
        have h0 : moveIm (1 - b) 1 v = 0 := by rcases hv with rfl | rfl <;> simp [moveIm]
        simp [standardise, hσ1, hp, hg, h0]
      rw [show (F 1).carrier = _ from carrier_pushBy ..]
      constructor
      · rintro ⟨p, hp, h⟩
        have hp2 : p.2 = v := congrArg Prod.snd h
        rw [hval p hp2] at h
        obtain ⟨k, hk⟩ := himg.subset ⟨p, ⟨hp, hp2⟩, rfl⟩
        exact ⟨k, (congrArg ((↑) : ℝ → ℂ) hk).trans (congrArg Prod.fst h)⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨p, ⟨hp, hp2⟩, h⟩ := himg.superset ⟨k, rfl⟩
        exact ⟨p, hp, by rw [hval p hp2]; exact congrArg (fun x : ℝ => ((x : ℂ), v)) h⟩
    rcases hv with rfl | rfl
    · exact key g₀ (fun x => by simp [moveRe]) hg₀i
    · exact key g₁ (fun x => by simp [moveRe]) hg₁i
  have hsmooth : ∀ f : ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      standardise θ (1 - b) g₀ g₁ (4 * turnSize q.1) (f q.2) := fun f hf =>
    hjoint.comp (((show ContDiff ℝ ∞ fun s : ℝ => 4 * turnSize s by unfold turnSize; fun_prop).comp
      contDiff_fst).prodMk (hf.comp contDiff_snd))
  have hid : ∀ p, standardise θ (1 - b) g₀ g₁ 0 p = p := fun p =>
    Prod.ext (Complex.ext (by simp [standardise, moveRe, rotBy])
      (by simp [standardise, moveIm, rotBy])) rfl
  refine ⟨F 1, Relation.EqvGen.rel _ _ ⟨F, fun i => hsmooth _ (T.arc_contDiff i),
    fun j => hsmooth _ (T.circle_contDiff j), ?_, rfl, keepsEndOrder_of_image (T := T)
      (Φ := fun u => standardise θ (1 - b) g₀ g₁ (4 * turnSize u)) (fun _ _ _ => rfl)
      (fun _ _ => rfl) fun u p hp q hq he h2 h => ?_⟩,
    fun z => (hlev 0 (Or.inl rfl) z).trans (hlev 1 (Or.inr rfl) z).symm, hlev 0 (Or.inl rfl)⟩
  · rw [show (F 0).carrier = _ from carrier_pushBy ..]
    refine (image_congr fun p _ => ?_).trans (image_id _)
    simpa [turnSize] using hid p
  · rcases (hσ u).1.eq_or_lt with h0 | h0
    · rwa [← h0, hid, hid]
    · left
      rw [(standardise_coord ..).1, (standardise_coord ..).1, ← he]
      exact moveRe_strictMono (hg₀.differentiable (by simp)) (hg₁.differentiable (by simp)) hg₀'
        hg₁' (hσ u) (carrier_subset T hp).2 (hord (4 * turnSize u * θ)
          ⟨by nlinarith [(hσ u).2], by nlinarith⟩ 0 (by simp) p hp q hq he h2 h)

/-- Example. The vertical strands over the standard points have the standard ends. -/
theorem vertical_stdEnds (n : ℕ) :
    let T := vertical (fun k => (stdPoint n k : ℂ))
      (fun _ _ h => (stdPoint_spec n).1.injective (Complex.ofReal_inj.1 h))
      (fun k => by rw [Complex.norm_real]; exact (stdPoint_spec n).2 k)
    T.HasMatchedEnds ∧ ∀ z, (z, (0 : ℝ)) ∈ T.carrier ↔ z ∈ stdEnds n :=
  ⟨(vertical_isBraid _ _ _).2.2, fun z => by simp [carrier, vertical, stdEnds]⟩

/-- The path of one strand of the half twist. -/
def crossingPath (a : ℂ) (t : ℝ) : ℂ × ℝ := (a * Complex.exp ((Real.pi * t : ℝ) * Complex.I), t)

/-- The path of a strand of the half twist is smooth and rises with unit speed. -/
theorem crossingPath_spec (a : ℂ) :
    ContDiff ℝ ∞ (crossingPath a) ∧ ∀ t, (deriv (crossingPath a) t).2 = 1 := by
  have h : ContDiff ℝ ∞ (crossingPath a) :=
    (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp).prodMk contDiff_id
  exact ⟨h, fun t => (hasDerivAt_height h t).unique (hasDerivAt_id' t)⟩

/-- The half twist of two strands, the tangle `Σ_1`: the strands over `±1/2` change places. -/
def crossing : BalancedTangle 2 0 where
  arc i := crossingPath (if i = 0 then 1 / 2 else -1 / 2)
  circle j := j.elim0
  arc_contDiff i := (crossingPath_spec _).1
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h :=
    one_ne_zero (((crossingPath_spec _).2 t).symm.trans (congrArg Prod.snd h))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := by
    obtain rfl : t = t' := congrArg Prod.snd h
    refine ⟨?_, rfl⟩
    have h1 := mul_right_cancel₀ (Complex.exp_ne_zero _) (congrArg Prod.fst h)
    fin_cases i <;> fin_cases i' <;> first | rfl | norm_num at h1
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder i t ht := mem_openCylinder.2 ⟨by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    fin_cases i <;> norm_num, ht.1, ht.2⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := mem_endDiscs.2 ⟨by fin_cases i <;> norm_num, Or.inl rfl⟩
  arc_one_mem i := mem_endDiscs.2 ⟨by fin_cases i <;> norm_num, Or.inr rfl⟩
  arc_zero_transverse i := by simp [(crossingPath_spec _).2]
  arc_one_transverse i := by simp [(crossingPath_spec _).2]
  balanced := by
    have h : {p : Fin 2 × Bool | (bif p.2 then (1 : ℝ) else 0) = 0} =
        (fun i => (i, false)) '' univ := by
      ext ⟨i, b⟩
      cases b <;> simp
    simp only [crossingPath]
    rw [h, ncard_image_of_injective _ fun a b hab => congrArg Prod.fst hab, ncard_univ,
      Nat.card_fin]

/-- Example. The crossing is an oriented braid with matched ends whose first strand leaves at
the point under which the second one starts. -/
theorem crossing_properties :
    crossing.IsUpwardOriented ∧ crossing.HasMatchedEnds ∧
      ((crossing.arc 0 1).1 = (crossing.arc 1 0).1 ∧
        (crossing.arc 0 0).1 ≠ (crossing.arc 0 1).1) := by
  refine ⟨fun i => ⟨rfl, rfl⟩, fun z => ?_, ?_, ?_⟩
  · simp only [carrier, crossing, crossingPath, iUnion_of_empty, union_empty, mem_iUnion, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨i, t, -, hz, rfl⟩
      fin_cases i <;> [refine ⟨1, 1, by simp, ?_, rfl⟩; refine ⟨0, 1, by simp, ?_, rfl⟩] <;>
        simp [← hz, Complex.exp_pi_mul_I] <;> norm_num
    · rintro ⟨i, t, -, hz, rfl⟩
      fin_cases i <;> [refine ⟨1, 0, by simp, ?_, rfl⟩; refine ⟨0, 0, by simp, ?_, rfl⟩] <;>
        simp [← hz, Complex.exp_pi_mul_I] <;> norm_num
  · simp [crossing, crossingPath, Complex.exp_pi_mul_I]
    norm_num
  · simp [crossing, crossingPath, Complex.exp_pi_mul_I]
    norm_num

/-- Of two arcs that join the discs the one that has the first end at the bottom has the first end
at the top. -/
def IsParallel (T : BalancedTangle n c) : Prop :=
  ∀ i j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ), (T.arc i s).2 = 0 → (T.arc j t).2 = 0 →
    (T.arc i (1 - s)).2 = 1 → (T.arc j (1 - t)).2 = 1 → Precedes (T.arc i s).1 (T.arc j t).1 →
      Precedes (T.arc i (1 - s)).1 (T.arc j (1 - t)).1

/-- The order in which the arcs arrive depends on the set of points alone. -/
theorem isParallel_of_carrier_eq {T T' : BalancedTangle n c} (h : T.carrier = T'.carrier)
    (hT' : IsParallel T') : IsParallel T := by
  have key : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), ∃ j, ∃ t ∈ ({0, 1} : Set ℝ),
      T.arc i s = T'.arc j t ∧ T.arc i (1 - s) = T'.arc j (1 - t) := by
    rintro i s (rfl | rfl) <;> obtain ⟨j, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := exists_arc_of_carrier_eq h i
    exacts [⟨j, 0, by simp, by simp [h0, h1]⟩, ⟨j, 1, by simp, by simp [h0, h1]⟩,
      ⟨j, 1, by simp, by simp [h0, h1]⟩, ⟨j, 0, by simp, by simp [h0, h1]⟩]
  intro i j s hs t ht
  obtain ⟨i', s', hs', e1, e2⟩ := key i s hs
  obtain ⟨j', t', ht', e3, e4⟩ := key j t ht
  rw [e1, e2, e3, e4]
  exact hT' i' j' s' hs' t' ht'

/-- Property. The order in which arcs arrive at the top is an invariant of isotopy, as the ends do
not pass each other. -/
theorem isParallel_iff_of_isotopic {T T' : BalancedTangle n c} (h : T.Isotopic T') :
    IsParallel T ↔ IsParallel T' := by
  induction h with
  | rel T T' h =>
    obtain ⟨F, hF, -, h0, h1, hk⟩ := h
    have hlev : ∀ u v i, ∀ s ∈ ({0, 1} : Set ℝ), ((F u).arc i s).2 = ((F v).arc i s).2 := by
      refine fun u v i s hs => eq_of_zero_or_one (f := fun u => ((F u).arc i s).2)
        (continuous_snd.comp ((hF i).continuous.comp (continuous_id.prodMk continuous_const)))
        (fun u => ?_) u v
      rcases hs with rfl | rfl
      exacts [(height_end (F u) i).1, (height_end (F u) i).2]
    have hop : ∀ s ∈ ({0, 1} : Set ℝ), 1 - s ∈ ({0, 1} : Set ℝ) := by
      rintro s (rfl | rfl) <;> simp
    have key : ∀ u v, IsParallel (F u) → IsParallel (F v) := fun u v hu i j s hs t ht a b a' b' h =>
      hk u v i j _ (hop s hs) _ (hop t ht)
        (((hlev u v i _ (hop s hs)).trans a').trans ((hlev u v j _ (hop t ht)).trans b').symm)
        (hu i j s hs t ht ((hlev u v i s hs).trans a) ((hlev u v j t ht).trans b)
          ((hlev u v i _ (hop s hs)).trans a') ((hlev u v j _ (hop t ht)).trans b')
          (hk v u i j s hs t ht (a.trans b.symm) h))
    exact ⟨fun hT => isParallel_of_carrier_eq h1.symm (key 0 1 (isParallel_of_carrier_eq h0 hT)),
      fun hT => isParallel_of_carrier_eq h0.symm (key 1 0 (isParallel_of_carrier_eq h1 hT))⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Non-example. The half twist is not isotopic to vertical strands: an isotopy does not turn the
ends of the strands around each other. -/
theorem crossing_not_isotopic_vertical (x : Fin 2 → ℂ) (hx : Function.Injective x)
    (hb : ∀ i, ‖x i‖ < 1) : ¬ crossing.Isotopic (vertical x hx hb) := fun h => by
  have hp : IsParallel (vertical x hx hb) := fun i j s _ t _ _ _ _ _ h => h
  have h1 := (isParallel_iff_of_isotopic h).2 hp 1 0 0 (by simp) 0 (by simp) rfl rfl
    (by simp [crossing, crossingPath]) (by simp [crossing, crossingPath])
    (Or.inl (by norm_num [crossing, crossingPath]))
  norm_num [crossing, crossingPath, Precedes, Complex.exp_pi_mul_I] at h1

/-- Property. For tangles with the same ends isotopy, in which the ends may move, is isotopy of
`D × I` relative to its boundary. -/
theorem isotopicRelBoundary_iff_isotopic (T T' : BalancedTangle n c) : T.IsotopicRelBoundary T' ↔
    T.Isotopic T' ∧ T.carrier ∩ endDiscs = T'.carrier ∩ endDiscs :=
  RefinedNotions.BalancedTangle.isotopicRelBoundary_iff

/-- Non-example. The slanted strand from `-1/4` to `1/4` has no matched ends, although, as every
tangle, it is isotopic to one that has: matched ends are no isotopy invariant. -/
theorem turned_not_hasMatchedEnds : ¬ (turned 0).HasMatchedEnds := fun h => by
  have hmem : (((-1 / 4 : ℝ) : ℂ), (0 : ℝ)) ∈ (turned 0).carrier := by
    refine Or.inl (mem_iUnion.2 ⟨0, 0, by simp, ?_⟩)
    simp [turned, turnedBy]
    norm_num
  have h1 := (h _).1 hmem
  simp [carrier, turned, turnedBy, turnSize] at h1
  norm_num at h1

/-! ### Ends that stay on the real axis -/

/-- Property. A tangle is isotopic to a braid exactly when it is isotopic to a braid relative to
the boundary, and exactly when smooth families of tangles, whose ends may also turn around each
other, lead to a braid.  So neither the motion of the ends nor their order matters for being a
braid. -/
theorem isotopic_braid_tfae (T : BalancedTangle n c) : List.TFAE [
    ∃ B : BalancedTangle n c, B.IsBraid ∧ T.Isotopic B,
    ∃ B : BalancedTangle n c, B.IsBraid ∧ T.IsotopicRelBoundary B,
    ∃ B : BalancedTangle n c, B.IsBraid ∧ Relation.EqvGen IsMovedTo T B] := by
  tfae_have 1 → 3 := fun ⟨B, hB, hT⟩ => ⟨B, hB, hT.eqvGen_isMovedTo⟩
  tfae_have 3 → 2 := fun ⟨B, hB, hT⟩ => by
    obtain rfl := hB.circle_isEmpty
    exact FurtherTheorems.BraidDetection.exists_braid_isotopicRelBoundary hB hT
  tfae_have 2 → 1 := fun ⟨B, hB, hT⟩ =>
    ⟨B, hB, FurtherTheorems.BraidDetection.isotopic_of_isotopicRelBoundary hT⟩
  tfae_finish

/-- The ends of the arcs lie on the real axis of their discs. -/
def HasRealEnds (T : BalancedTangle n c) : Prop :=
  ∀ i, (T.arc i 0).1.im = 0 ∧ (T.arc i 1).1.im = 0

/-- Isotopy through tangles whose ends lie on the real axis. -/
def RealIsotopic (T T' : BalancedTangle n c) : Prop :=
  Relation.EqvGen (fun S S' => ∃ F : ℝ → BalancedTangle n c,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧
    (F 0).carrier = S.carrier ∧ (F 1).carrier = S'.carrier ∧ ∀ u, HasRealEnds (F u)) T T'

/-- On the real axis moving ends keep their order. -/
theorem keepsEndOrder_of_hasRealEnds {F : ℝ → BalancedTangle n c}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) (hr : ∀ u, HasRealEnds (F u)) :
    KeepsEndOrder F := by
  intro u v i j s hs t ht he h
  have him : ∀ u i, ∀ s ∈ ({0, 1} : Set ℝ), ((F u).arc i s).1.im = 0 := by
    rintro u i s (rfl | rfl)
    exacts [(hr u i).1, (hr u i).2]
  have hc : ∀ i s, Continuous fun u => (F u).arc i s := fun i s =>
    (hF i).continuous.comp (continuous_id.prodMk continuous_const)
  have hlev : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), ∀ w, ((F w).arc i s).2 = ((F u).arc i s).2 := by
    rintro i s hs w
    refine eq_of_zero_or_one (continuous_snd.comp (hc i s)) (fun w => ?_) w u
    rcases hs with rfl | rfl
    exacts [((F w).arc_zero_mem i).2, ((F w).arc_one_mem i).2]
  have hne : ∀ w, ((F w).arc i s).1.re ≠ ((F w).arc j t).1.re := fun w e => by
    have e' : (F w).arc i s = (F w).arc j t := Prod.ext (Complex.ext e
      ((him w i s hs).trans (him w j t ht).symm)) (by rw [hlev i s hs, hlev j t ht, he])
    obtain ⟨rfl, rfl⟩ := (F w).arc_injective i j s (by rcases hs with rfl | rfl <;> simp) t
      (by rcases ht with rfl | rfl <;> simp) e'
    exact not_precedes_self _ h
  refine Or.inl (lt_of_not_ge fun hge => ?_)
  have hlt : ((F u).arc i s).1.re < ((F u).arc j t).1.re :=
    h.resolve_right fun h' => hne u h'.1
  have hcd : Continuous fun w => ((F w).arc i s).1.re - ((F w).arc j t).1.re :=
    (Complex.continuous_re.comp (continuous_fst.comp (hc i s))).sub
      (Complex.continuous_re.comp (continuous_fst.comp (hc j t)))
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hcd ⟨u, (sub_neg.2 hlt).le⟩
    ⟨v, sub_nonneg.2 hge⟩
  exact hne w (sub_eq_zero.1 hw)

/-- An isotopy through tangles whose ends lie on the real axis is an isotopy. -/
theorem RealIsotopic.isotopic {T T' : BalancedTangle n c} (h : RealIsotopic T T') : T.Isotopic T' :=
  h.mono fun _ _ ⟨F, harc, hcircle, h0, h1, hr⟩ =>
    ⟨F, harc, hcircle, h0, h1, keepsEndOrder_of_hasRealEnds harc hr⟩

/-- The map that rotates the cylinder by `θ` and then presses the ends onto the real axis. -/
def flatten (θ : ℝ) : ℂ × ℝ → ℂ × ℝ :=
  standardise θ (1 - 1 / 2) (fun x => x / 2) (fun x => x / 2) 1

/-- The time `4 turnSize s` runs from `0` to `1`. -/
theorem time_mem (s : ℝ) : 4 * turnSize s ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [(turnSize_mem s).1], by linarith [(turnSize_mem s).2]⟩

/-- The time is a smooth function. -/
theorem contDiff_time : ContDiff ℝ ∞ fun s => 4 * turnSize s := by
  unfold turnSize
  fun_prop

/-- The image of a tangle under a motion that halves the real parts. -/
def halved (T : BalancedTangle n c) {θ σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (h : Separates θ T) :
    BalancedTangle n c :=
  pushBy T (standardise θ (1 - 1 / 2) (fun x => x / 2) (fun x => x / 2) σ)
    ((contDiff_standardise θ _ (by fun_prop) (by fun_prop)).comp
      (contDiff_const.prodMk contDiff_id)) (fun _ => rfl)
    (standardise_injOn T (by norm_num) hσ (fun t ht => moveRe_strictMono (by fun_prop) (by fun_prop)
      (fun x => by simp) (fun x => by simp) hσ ht) h)
    (fun p hp => norm_standardise_lt T (by norm_num) hσ (fun x hx => by
      rw [abs_div, abs_two]
      have := abs_le.2 hx
      constructor <;> linarith) hp)
    fun f hf t _ hne hor => deriv_standardise_ne_zero (by fun_prop) (by fun_prop)
      (fun x => by simp) (fun x => by simp) (by norm_num) hσ hf hne hor

/-- **Flattening a family.** The flattened members of a family of tangles are isotopic through
tangles whose ends lie on the real axis. -/
theorem realIsotopic_flatten {S : ℝ → BalancedTangle n c}
    (hS : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (S p.1).arc i p.2)
    (hS' : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (S p.1).circle j p.2) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hsep : ∀ s, Separates (θ s) (S s)) {R R' : BalancedTangle n c}
    (h0 : R.carrier = flatten (θ 0) '' (S 0).carrier)
    (h1 : R'.carrier = flatten (θ 1) '' (S 1).carrier) : RealIsotopic R R' := by
  have hrot : ∀ θ p, flatten θ p = flatten 0 (rotBy θ p.1, p.2) := fun θ p => by
    simp only [flatten, standardise, one_mul, show ∀ z, rotBy 0 z = z by simp [rotBy]]
  have hsm : ∀ f : ℝ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => flatten (θ q.1) (f q) := fun f hf => by
    have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => rotBy (θ q.1) (f q).1 :=
      ((Complex.ofRealCLM.contDiff.comp (hθ.comp contDiff_fst)).mul contDiff_const).cexp.mul
        (contDiff_fst.comp hf)
    rw [show (fun q : ℝ × ℝ => flatten (θ q.1) (f q)) =
      fun q => flatten 0 (rotBy (θ q.1) (f q).1, (f q).2) from funext fun q => hrot _ _]
    exact (contDiff_standardise 0 (1 - 1 / 2) (g₀ := fun x => x / 2) (g₁ := fun x => x / 2)
      (by fun_prop) (by fun_prop)).comp
        ((contDiff_const (c := (1 : ℝ))).prodMk (hr.prodMk (contDiff_snd.comp hf)))
  refine .rel _ _ ⟨fun s => halved (S s) ⟨zero_le_one, le_rfl⟩ (hsep s), fun i => hsm _ (hS i),
    fun j => hsm _ (hS' j), (carrier_pushBy ..).trans h0.symm, (carrier_pushBy ..).trans h1.symm,
    fun s i => ⟨?_, ?_⟩⟩
  · refine (standardise_coord ..).2.trans ?_
    rcases ((S s).arc_zero_mem i).2 with h | h <;>
      simp [moveIm, show ((S s).arc i 0).2 = _ from h]
  · refine (standardise_coord ..).2.trans ?_
    rcases ((S s).arc_one_mem i).2 with h | h <;>
      simp [moveIm, show ((S s).arc i 1).2 = _ from h]

/-- The tangle `R` is `T`, flattened after a small rotation. -/
def IsFlattened (T R : BalancedTangle n c) : Prop :=
  ∃ θ < 0, (∀ α ∈ Ico θ 0, Separates α T) ∧ R.carrier = flatten θ '' T.carrier

/-- Every tangle can be flattened. -/
theorem exists_isFlattened (T : BalancedTangle n c) :
    ∃ R : BalancedTangle n c, IsFlattened T R := by
  obtain ⟨θ, hθ, h⟩ := exists_rotation_ordered (F := fun _ => T)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) fun _ _ _ _ _ _ _ _ _ h => h
  have hsep : ∀ α ∈ Ico θ 0, Separates α T := fun α hα => separates_of_ordered (h α hα 0 (by simp))
  exact ⟨halved T ⟨zero_le_one, le_rfl⟩ (hsep θ ⟨le_rfl, hθ⟩), θ, hθ, hsep, carrier_pushBy ..⟩

/-- Two ways to flatten a tangle are joined through the rotations between them. -/
theorem realIsotopic_of_isFlattened {T R R' : BalancedTangle n c} (h : IsFlattened T R)
    (h' : IsFlattened T R') : RealIsotopic R R' := by
  obtain ⟨θ, hθ, hsep, hR⟩ := h
  obtain ⟨θ', hθ', hsep', hR'⟩ := h'
  refine realIsotopic_flatten (S := fun _ => T) (θ := fun s => θ + 4 * turnSize s * (θ' - θ))
    (fun i => (T.arc_contDiff i).comp contDiff_snd)
    (fun j => (T.circle_contDiff j).comp contDiff_snd)
    (contDiff_const.add (contDiff_time.mul contDiff_const)) (fun s => ?_)
    (by simpa [turnSize] using hR) (by simpa [turnSize] using hR')
  obtain ⟨h0, h1⟩ := time_mem s
  rcases le_total θ θ' with h | h
  · exact hsep _ ⟨by nlinarith, by nlinarith⟩
  · exact hsep' _ ⟨by nlinarith, by nlinarith⟩

/-- Isotopic tangles are isotopic through tangles with real ends once they are flattened. -/
theorem realIsotopic_of_isotopic {T T' : BalancedTangle n c} (h : T.Isotopic T') :
    ∀ R R', IsFlattened T R → IsFlattened T' R' → RealIsotopic R R' := by
  induction h with
  | rel T T' h =>
    obtain ⟨F, hF, hF', h0, h1, hk⟩ := h
    intro R R' hR hR'
    obtain ⟨θ, hθ, hord⟩ := exists_rotation_ordered hF hk
    have hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ α ∈ Ico θ 0, Separates α (F u) := fun u hu α hα =>
      separates_of_ordered (hord α hα u hu)
    have hfl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ T : BalancedTangle n c, (F u).carrier = T.carrier →
        ∃ R : BalancedTangle n c, IsFlattened T R ∧ R.carrier = flatten θ '' (F u).carrier :=
      fun u hu T hT => ⟨halved (F u) ⟨zero_le_one, le_rfl⟩ (hsep u hu θ ⟨le_rfl, hθ⟩),
        ⟨θ, hθ, fun α hα => by simpa only [Separates, hT] using hsep u hu α hα,
          hT ▸ carrier_pushBy ..⟩, carrier_pushBy ..⟩
    obtain ⟨R₀, hR₀, e₀⟩ := hfl 0 ⟨le_rfl, zero_le_one⟩ T h0
    obtain ⟨R₁, hR₁, e₁⟩ := hfl 1 ⟨zero_le_one, le_rfl⟩ T' h1
    have hG : ∀ f : ℝ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        f (4 * turnSize p.1, p.2) := fun f hf =>
      hf.comp ((contDiff_time.comp contDiff_fst).prodMk contDiff_snd)
    have hm : RealIsotopic R₀ R₁ := realIsotopic_flatten (S := fun s => F (4 * turnSize s))
      (fun i => hG _ (hF i)) (fun j => hG _ (hF' j)) (contDiff_const (c := θ))
      (fun s => hsep _ (time_mem s) θ ⟨le_rfl, hθ⟩) (by simpa [turnSize] using e₀)
      (by simpa [turnSize] using e₁)
    exact ((realIsotopic_of_isFlattened hR hR₀).trans _ _ _ hm).trans _ _ _
      (realIsotopic_of_isFlattened hR₁ hR')
  | refl T => exact fun R R' => realIsotopic_of_isFlattened
  | symm _ _ _ ih => exact fun R R' hR hR' => (ih R' R hR' hR).symm
  | trans T T' T'' _ _ ih ih' =>
    intro R R' hR hR'
    obtain ⟨S, hS⟩ := exists_isFlattened T'
    exact (ih R S hR hS).trans _ _ _ (ih' S R' hS hR')

/-- A tangle whose ends lie on the real axis is flattened through such tangles. -/
theorem exists_isFlattened_realIsotopic {T : BalancedTangle n c} (hT : HasRealEnds T) :
    ∃ R, IsFlattened T R ∧ RealIsotopic T R := by
  have him : ∀ p ∈ T.carrier, p.2 = 0 ∨ p.2 = 1 → p.1.im = 0 := fun p hp hp2 => by
    obtain ⟨⟨i, b⟩, rfl⟩ := mem_range_endOf_of_level T hp hp2
    cases b
    exacts [(hT i).1, (hT i).2]
  have hrot0 : ∀ z, rotBy 0 z = z := by simp [rotBy]
  have hsep0 : Separates 0 T := fun p hp q hq he h2 hre => by
    rw [hrot0, hrot0] at hre
    exact Prod.ext (Complex.ext hre ((him p hp h2).trans (him q hq (he ▸ h2)).symm)) he
  obtain ⟨R, θ, hθ, hsep, hR⟩ := exists_isFlattened T
  refine ⟨R, ⟨θ, hθ, hsep, hR⟩, ?_⟩
  set g : ℝ → ℝ := fun x => x / 2
  have hsm : ∀ f : ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      standardise 0 (1 - 1 / 2) g g (4 * turnSize q.1) (f q.2) := fun f hf =>
    (contDiff_standardise 0 (1 - 1 / 2) (by fun_prop) (by fun_prop)).comp
      ((contDiff_time.comp contDiff_fst).prodMk (hf.comp contDiff_snd))
  have h1 : RealIsotopic T (halved T ⟨zero_le_one, le_rfl⟩ hsep0) := by
    refine .rel _ _ ⟨fun s => halved T (time_mem s) hsep0, fun i => hsm _ (T.arc_contDiff i),
      fun j => hsm _ (T.circle_contDiff j), ?_, ?_, fun s i => ⟨?_, ?_⟩⟩
    · refine (carrier_pushBy ..).trans ((image_congr fun p _ => ?_).trans (image_id _))
      exact Prod.ext (Complex.ext (by simp [standardise, moveRe, turnSize, rotBy])
        (by simp [standardise, moveIm, turnSize, rotBy])) rfl
    · refine (carrier_pushBy ..).trans (Eq.trans ?_ (carrier_pushBy ..).symm)
      simp [turnSize]
    · refine (standardise_coord ..).2.trans ?_
      rw [mul_zero, hrot0, (hT i).1, mul_zero]
    · refine (standardise_coord ..).2.trans ?_
      rw [mul_zero, hrot0, (hT i).2, mul_zero]
  refine h1.trans _ _ _ (realIsotopic_flatten (S := fun _ => T) (θ := fun s => 4 * turnSize s * θ)
    (fun i => (T.arc_contDiff i).comp contDiff_snd)
    (fun j => (T.circle_contDiff j).comp contDiff_snd)
    (contDiff_time.mul contDiff_const) (fun s => ?_) ?_ (by simpa [turnSize] using hR))
  · obtain ⟨h0, h1⟩ := time_mem s
    rcases h0.eq_or_lt with h | h
    · rwa [← h, zero_mul]
    · exact hsep _ ⟨by nlinarith, by nlinarith⟩
  · refine (carrier_pushBy ..).trans ?_
    simp [turnSize, flatten]

/-- Property. Two tangles whose ends lie on the real axis, as those of the source do, are isotopic
exactly when they are isotopic through tangles of this kind. -/
theorem isotopic_iff_realIsotopic {T T' : BalancedTangle n c} (hT : HasRealEnds T)
    (hT' : HasRealEnds T') : T.Isotopic T' ↔ RealIsotopic T T' := by
  refine ⟨fun h => ?_, RealIsotopic.isotopic⟩
  obtain ⟨R, hR, hTR⟩ := exists_isFlattened_realIsotopic hT
  obtain ⟨R', hR', hTR'⟩ := exists_isFlattened_realIsotopic hT'
  exact (hTR.trans _ _ _ (realIsotopic_of_isotopic h R R' hR hR')).trans _ _ _ (hTR'.symm _ _)

/-- Property. A tangle whose ends lie on the real axis is isotopic to a braid exactly when it is
so through tangles whose ends lie on the real axis. -/
theorem isotopic_braid_iff_realIsotopic (T : BalancedTangle n c) (hT : HasRealEnds T) :
    (∃ B : BalancedTangle n c, B.IsBraid ∧ T.Isotopic B) ↔
      ∃ B : BalancedTangle n c, B.IsBraid ∧ RealIsotopic T B := by
  constructor
  · intro h
    obtain ⟨B, hB, hTB⟩ := ((isotopic_braid_tfae T).out 0 1).1 h
    obtain ⟨F, harc, hcircle, h0, h1, hend⟩ :=
      FurtherTheorems.BraidDetection.exists_family_of_isotopicRelBoundary hTB
    exact ⟨B, hB, Relation.EqvGen.rel _ _ ⟨F, harc, hcircle, h0, h1, fun u i => by
      rw [(hend u i).1, (hend u i).2]
      exact hT i⟩⟩
  · rintro ⟨B, hB, h⟩
    exact ⟨B, hB, h.isotopic⟩

end

end BalancedTangleSanity

end BalancedTangle

end Knot
