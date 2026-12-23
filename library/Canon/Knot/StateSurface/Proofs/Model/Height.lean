/-
A link in diagram position over the boxes of a plane diagram.
-/
import Canon.Knot.StateSurface.Proofs.Model.Boxes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A link in diagram position

Over a system of boxes a plane diagram is the projection of a link which is in the plane off the
boxes and has the height `δ β u` over the first axis of a box and `-δ β v` over the second one, `β`
a fixed even bump which is flat at the ends of the axes.

## Main definitions

* `SkeinStructure.StateSurface.profile`: the bump `β`.
* `SkeinStructure.StateSurface.BoxSystem.box`: the chart of a box.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_link`: the link, with crossing boxes.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ}

/-- An even bump, positive inside the interval from `-1` to `1` and zero outside. -/
def profile (u : ℝ) : ℝ := expNegInvGlue (1 - u ^ 2)

/-- The bump is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- The bump is even. -/
theorem profile_neg (u : ℝ) : profile (-u) = profile u := by simp [profile]

/-- The bump at the absolute value of a number is the bump at the number. -/
theorem profile_abs (u : ℝ) : profile |u| = profile u := by simp [profile]

/-- The bump is nowhere negative. -/
theorem profile_nonneg (u : ℝ) : 0 ≤ profile u := expNegInvGlue.nonneg _

/-- The bump vanishes outside the interval. -/
theorem profile_eq_zero {u : ℝ} (h : 1 ≤ |u|) : profile u = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (by simpa using one_le_sq_iff_one_le_abs u |>.2 h))

/-- The bump is positive inside the interval. -/
theorem profile_pos {u : ℝ} (h : |u| < 1) : 0 < profile u :=
  expNegInvGlue.pos_of_pos (sub_pos.2 (by simpa using sq_lt_one_iff_abs_lt_one u |>.2 h))

/-- The bump decreases away from the middle. -/
theorem profile_le_of_abs_le {u v : ℝ} (h : |u| ≤ |v|) : profile v ≤ profile u :=
  expNegInvGlue.monotone (sub_le_sub_left (sq_le_sq.2 h) 1)

/-- The bump is at most linear in the distance to the ends of the interval. -/
theorem exists_profile_le : ∃ C > 0, ∀ u, |u| ≤ 1 → profile u ≤ C * (1 - |u|) := by
  obtain ⟨K, hK⟩ := (contDiff_profile.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz
    |>.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  refine ⟨K + 1, by positivity, fun u hu => ?_⟩
  have h1 := hK.dist_le_mul (|u|) ⟨by linarith [abs_nonneg u], hu⟩ 1 ⟨by norm_num, le_rfl⟩
  have h2 : profile |u| = profile u := by
    rcases abs_choice u with e | e <;> rw [e]
    exact profile_neg u
  rw [h2, profile_eq_zero (u := (1 : ℝ)) (by simp), Real.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (profile_nonneg u), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu)] at h1
  nlinarith

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The chart of the box about a crossing. -/
def box (x : D.crossings) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  crossChart D x (X.overComp x) (X.underComp x) (X.overParam x) (X.underParam x) (X.sgn x)
    (X.unit • p)

/-- The first axis of a box runs along the overcrossing branch. -/
theorem box_fst (x : D.crossings) (u : ℝ) :
    X.box x (u, 0) = D (X.overComp x) (X.overParam x + X.unit * u) := by
  simp [box, crossChart, X.apply_under]

/-- The second axis of a box runs along the undercrossing branch. -/
theorem box_snd (x : D.crossings) (v : ℝ) :
    X.box x (0, v) = D (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) := by
  simp [box, crossChart, X.apply_over]

/-- The middle of a box is its crossing. -/
theorem box_zero (x : D.crossings) : X.box x (0, 0) = x := by
  rw [X.box_fst, mul_zero, add_zero, X.apply_over]

/-- The charts of the boxes are smooth. -/
theorem contDiff_box (x : D.crossings) : ContDiff ℝ ∞ (X.box x) :=
  (contDiff_crossChart D x _ _ _ _ _).comp (contDiff_id.const_smul X.unit)

/-- The charts of the boxes are continuous. -/
theorem continuous_box (x : D.crossings) : Continuous (X.box x) := (X.contDiff_box x).continuous

/-- The sign of the second axis squares to one. -/
theorem sgn_mul_sgn (x : D.crossings) : X.sgn x * X.sgn x = 1 := by
  rcases X.sgn_eq x with h | h <;> rw [h] <;> norm_num

/-- The two partial derivatives of the chart of a box. -/
theorem fderiv_box (x : D.crossings) (p q : ℝ × ℝ) :
    fderiv ℝ (X.box x) p q =
      (X.unit * q.1) • deriv (D (X.overComp x)) (X.overParam x + X.unit * p.1) +
      (X.unit * q.2) • (X.sgn x • deriv (D (X.underComp x))
        (X.underParam x + X.sgn x * (X.unit * p.2))) := by
  have h : HasFDerivAt (X.box x) _ p := (hasFDerivAt_crossChart D x (X.overComp x) (X.underComp x)
    (X.overParam x) (X.underParam x) (X.sgn x) (X.unit • p)).comp p
      ((hasFDerivAt_id p).const_smul X.unit)
  rw [h.fderiv]
  simp [smul_smul, mul_comm]
  ring_nf

/-- The charts of the boxes preserve the orientation. -/
theorem planeDet_fderiv_box_pos (x : D.crossings) {p : ℝ × ℝ} (hp : p ∈ wide) :
    0 < planeDet (fderiv ℝ (X.box x) p (1, 0)) (fderiv ℝ (X.box x) p (0, 1)) := by
  have h := mul_pos (mul_pos X.unit_pos X.unit_pos) (X.det_pos x p hp)
  simp only [planeDet, fderiv_box, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
    mul_zero, zero_mul, add_zero, zero_add] at h ⊢
  linarith

/-- The charts of the boxes are injective on the wide square. -/
theorem injOn_box (x : D.crossings) : InjOn (X.box x) wide := by
  intro p hp q hq he
  obtain ⟨κ, hκ, h⟩ := X.antilipschitz
  have h1 := h x p hp q hq
  change κ * ‖p - q‖ ≤ ‖X.box x p - X.box x q‖ at h1
  rw [he, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 hκ)
    (norm_nonneg _)))

/-- Boxes of different crossings are disjoint. -/
theorem disjoint_box {x y : D.crossings} (h : x ≠ y) :
    Disjoint (X.box x '' wide) (X.box y '' wide) := X.disjoint h

/-- A point of the curves in a box is on one of the axes. -/
theorem axes_of_mem (x : D.crossings) {p : ℝ × ℝ} (hp : p ∈ wide) {i : Fin n} {r : ℝ}
    (h : D i r = X.box x p) :
    p.2 = 0 ∧ SameParam i (X.overComp x) r (X.overParam x + X.unit * p.1) ∨
      p.1 = 0 ∧ SameParam i (X.underComp x) r (X.underParam x + X.sgn x * (X.unit * p.2)) :=
  X.params x p hp i r h

/-- A crossing parameter is one of the two parameters of its crossing, and the curve runs from it
along an axis of the box. -/
theorem axis_of_crossing {i : Fin n} {s : ℝ} (h : D i s ∈ D.crossings) :
    ∃ x : D.crossings, D i s = x ∧
      ((D.IsOver i s ∧ ∀ ϑ, D i (s + ϑ) = X.box x (ϑ / X.unit, 0)) ∨
        (¬ D.IsOver i s ∧ ∀ ϑ, D i (s + ϑ) = X.box x (0, X.sgn x * ϑ / X.unit))) := by
  refine ⟨⟨_, h⟩, rfl, ?_⟩
  set x : D.crossings := ⟨_, h⟩
  have he := X.unit_pos.ne'
  have hiff : ∀ {i j : Fin n} {s t : ℝ}, SameParam i j s t → (D.IsOver i s ↔ D.IsOver j t) := by
    rintro i _ s t ⟨rfl, k, hk⟩
    rw [show t = s - k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith, D.isOver_sub_zsmul]
  rcases X.axes_of_mem x (p := (0, 0)) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    (i := i) (r := s) (X.box_zero x).symm with ⟨-, hs⟩ | ⟨-, hs⟩
  · rw [mul_zero, add_zero] at hs
    refine Or.inl ⟨(hiff hs).2 (X.isOver x), fun ϑ => ?_⟩
    rw [X.box_fst, show X.unit * (ϑ / X.unit) = ϑ by field_simp]
    obtain ⟨hc, k, hk⟩ := hs
    exact D.apply_eq_of_sameParam ⟨hc, k, by linarith⟩
  · rw [mul_zero, mul_zero, add_zero] at hs
    refine Or.inr ⟨fun h => X.not_isOver x ((hiff hs).1 h), fun ϑ => ?_⟩
    rw [X.box_snd, show X.sgn x * (X.unit * (X.sgn x * ϑ / X.unit)) = X.sgn x * X.sgn x * ϑ by
      field_simp, X.sgn_mul_sgn, one_mul]
    obtain ⟨hc, k, hk⟩ := hs
    exact D.apply_eq_of_sameParam ⟨hc, k, by linarith⟩

/-- A point within two units of a crossing parameter is in the wide box of its crossing. -/
theorem mem_wide_of_abs_le {ϑ : ℝ} (h : |ϑ| ≤ 2 * X.unit) (x : D.crossings) :
    ((ϑ / X.unit, 0) : ℝ × ℝ) ∈ wide ∧ ((0, X.sgn x * ϑ / X.unit) : ℝ × ℝ) ∈ wide := by
  have h1 : |ϑ / X.unit| ≤ 2 := by
    rw [abs_div, abs_of_pos X.unit_pos, div_le_iff₀ X.unit_pos]
    exact h
  have h2 : |X.sgn x * ϑ / X.unit| ≤ 2 := by
    rcases X.sgn_eq x with e | e <;> rw [e] <;> simpa [neg_div] using h1
  exact ⟨⟨⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩, by norm_num, by norm_num⟩,
    ⟨⟨by norm_num, by norm_num⟩, (abs_le.1 h2).1, (abs_le.1 h2).2⟩⟩

/-- Different crossing parameters of one circle are four units apart. -/
theorem separated {i : Fin n} {s t : ℝ} (hs : D i s ∈ D.crossings) (ht : D i t ∈ D.crossings)
    (hne : ¬ SameParam i i s t) (k : ℤ) : 4 * X.unit ≤ |s - t - k * (2 * Real.pi)| := by
  by_contra hlt
  push Not at hlt
  set h := (s - t - k * (2 * Real.pi)) / 2 with hh
  have habs : |h| ≤ 2 * X.unit := by
    rw [hh, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hm : D i (s + -h) = D i (t + h) :=
    D.apply_eq_of_sameParam ⟨rfl, k, by rw [hh]; ring⟩
  have he := X.unit_pos.ne'
  obtain ⟨x, hx, hxs⟩ := X.axis_of_crossing hs
  obtain ⟨y, hy, hyt⟩ := X.axis_of_crossing ht
  have hw := X.mem_wide_of_abs_le (ϑ := -h) (by rwa [abs_neg]) x
  have hw' := X.mem_wide_of_abs_le habs y
  have hxy : ∀ {p q : ℝ × ℝ}, p ∈ wide → q ∈ wide → X.box x p = X.box y q → x = y ∧ p = q := by
    intro p q hp hq e
    have : x = y := by
      by_contra hc
      exact disjoint_left.1 (X.disjoint_box hc) ⟨p, hp, rfl⟩ ⟨q, hq, e.symm⟩
    subst this
    exact ⟨rfl, X.injOn_box x hp hq e⟩
  have hz : h ≠ 0 := fun h0 => hne ⟨rfl, k, by rw [hh] at h0; linarith⟩
  have hsx : X.sgn x ≠ 0 := fun h => by simpa [h] using X.sgn_mul_sgn x
  rcases hxs with ⟨-, f⟩ | ⟨-, f⟩ <;> rcases hyt with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [f, g] at hm
  · obtain ⟨rfl, e⟩ := hxy hw.1 hw'.1 hm
    exact hz (by have := congrArg Prod.fst e; field_simp at this; linarith)
  · obtain ⟨rfl, e⟩ := hxy hw.1 hw'.2 hm
    exact hz (by simpa [he] using congrArg Prod.fst e)
  · obtain ⟨rfl, e⟩ := hxy hw.2 hw'.1 hm
    exact hz (by simpa [he] using (congrArg Prod.fst e).symm)
  · obtain ⟨rfl, e⟩ := hxy hw.2 hw'.2 hm
    have := congrArg Prod.snd e
    field_simp at this
    exact hz (by linarith)

/-- **A link in diagram position**: over each box it is above the plane along the first axis and
below it along the second, off the boxes it lies in the plane. -/
theorem exists_link {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧
      (∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
        L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
        L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
          lift (X.box x (0, u)) (-(δ * profile u))) ∧
      (∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0) ∧
      ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) (fun s => δ * profile s)
        (fun s => -(δ * profile s)) := by
  have he := X.unit_pos.ne'
  set ζ := fun y : ℝ => δ * profile (2 * y) with hζ
  have hζc : ContDiff ℝ ∞ ζ :=
    contDiff_const.mul (contDiff_profile.comp (contDiff_const.mul contDiff_id))
  have hζ0 : ∀ y, 3 / 4 ≤ |y| → ζ y = 0 := fun y hy => by
    simp only [hζ]
    rw [profile_eq_zero (by rw [abs_mul, abs_two]; linarith), mul_zero]
  have hπ : 2 * X.unit < Real.pi := by linarith [Real.two_le_pi, X.unit_lt]
  have hcr : ∀ {i : Fin n} {s : ℝ}, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) →
      D i s ∈ D.crossings := fun {i s} ⟨j, u, h, hn⟩ => ⟨i, j, s, u, rfl, h.symm, hn⟩
  obtain ⟨L, hL, hval, hzero⟩ := D.exists_isProjectionOf_of_bumps (ζo := ζ) (ζu := fun y => -ζ y)
    hζc hζc.neg hζ0 (fun y hy => by rw [hζ0 y hy, neg_zero])
    (by
      have h1 : 0 < ζ 0 := mul_pos hδ (profile_pos (by simp))
      linarith)
    (show 0 < 2 * X.unit by linarith [X.unit_pos]) hπ
    (fun i s t hs ht hne k => by linarith [X.separated (hcr hs) (hcr ht) hne k])
  have hlift : ∀ i r, L i r = lift (D i r) (L i r 2) := fun i r => by
    rw [hL.1 i r]
    ext l
    fin_cases l <;> simp [lift, vertProj]
  have hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
        lift (X.box x (0, u)) (-(δ * profile u)) := by
    intro x u hu
    have hab : |X.unit * u| ≤ 2 * X.unit := by
      rw [abs_mul, abs_of_pos X.unit_pos]
      nlinarith [X.unit_pos]
    have hab' : |X.sgn x * (X.unit * u)| ≤ 2 * X.unit := by
      rcases X.sgn_eq x with e | e <;> rw [e] <;> simpa using hab
    refine ⟨?_, ?_⟩
    · rw [hlift, X.box_fst, hval _ _ (exists_partner D (X.apply_over x ▸ x.2)) _ hab,
        if_pos (X.isOver x)]
      rw [hζ]
      simp only []
      congr 3
      field_simp
    · rw [hlift, X.box_snd, hval _ _ (exists_partner D (X.apply_under x ▸ x.2)) _ hab',
        if_neg (X.not_isOver x)]
      congr 1
      rcases X.sgn_eq x with e | e <;> rw [e] <;> simp only [hζ]
      · congr 3
        field_simp
      · rw [← profile_neg u]
        congr 3
        field_simp
  refine ⟨L, hL, hax, fun i r hr => ?_, fun x => ?_⟩
  · rw [hlift]
    congr 1
    by_cases hs : ∀ s, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) → 2 * X.unit ≤ |r - s|
    · exact hzero i r hs
    · push Not at hs
      obtain ⟨s, hs, hrs⟩ := hs
      have key : X.unit ≤ |r - s| := by
        by_contra hlt
        push Not at hlt
        obtain ⟨x, -, hx⟩ := X.axis_of_crossing (hcr hs)
        have h1 : |(r - s) / X.unit| ≤ 1 := by
          rw [abs_div, abs_of_pos X.unit_pos, div_le_one X.unit_pos]
          exact hlt.le
        have h2 : |X.sgn x * (r - s) / X.unit| ≤ 1 := by
          rcases X.sgn_eq x with e | e <;> rw [e]
          · rwa [one_mul]
          · rwa [neg_one_mul, neg_div, abs_neg]
        rcases hx with ⟨-, f⟩ | ⟨-, f⟩
        · exact hr x ⟨((r - s) / X.unit, 0),
            ⟨⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩, by norm_num, by norm_num⟩,
            by rw [← f, add_sub_cancel]⟩
        · exact hr x ⟨(0, X.sgn x * (r - s) / X.unit),
            ⟨⟨by norm_num, by norm_num⟩, (abs_le.1 h2).1, (abs_le.1 h2).2⟩,
            by rw [← f, add_sub_cancel]⟩
      have hz : ζ ((r - s) / (2 * X.unit)) = 0 := by
        simp only [hζ]
        rw [profile_eq_zero, mul_zero]
        rw [show 2 * ((r - s) / (2 * X.unit)) = (r - s) / X.unit by field_simp, abs_div,
          abs_of_pos X.unit_pos, le_div_iff₀ X.unit_pos, one_mul]
        exact key
      have h3 := hval i s hs (r - s) hrs.le
      rw [add_sub_cancel] at h3
      simpa [hz] using h3
  · refine ⟨X.box_zero x, X.contDiff_box x, (X.injOn_box x).mono square_subset_wide,
      fun p hp => X.planeDet_fderiv_box_pos x (square_subset_wide hp),
      (contDiff_const.mul contDiff_profile).continuous,
      (contDiff_const.mul contDiff_profile).neg.continuous, ?_, ?_, ?_, ?_, fun s hs => ?_, ?_⟩
    iterate 4 simp [profile_eq_zero]
    · have hp := mul_pos hδ (profile_pos (abs_lt.2 ⟨hs.1, hs.2⟩))
      exact ⟨hp, neg_neg_of_pos hp⟩
    · have hproj : ∀ (i : Fin n) (r : ℝ), vertProj (L i r) = D i r := fun i r => (hL.1 i r).symm
      have hper : ∀ {i j : Fin n} {r r' : ℝ}, SameParam i j r r' → L i r = L j r' := by
        rintro i _ r r' ⟨rfl, k, hk⟩
        rw [show r = r' + k * (2 * Real.pi) by linarith]
        exact (L.periodic i).int_mul k r'
      refine Subset.antisymm ?_ ?_
      · rintro q ⟨hq, p, hp, hpq⟩
        obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hq
        rw [hproj] at hpq
        rcases X.axes_of_mem x (square_subset_wide hp) hpq.symm with ⟨h0, hsame⟩ | ⟨h0, hsame⟩
        · refine Or.inl ⟨p.1, hp.1, ?_⟩
          rw [hper hsame, (hax x p.1 (by
            rw [abs_le]; exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)).1]
        · refine Or.inr ⟨p.2, hp.2, ?_⟩
          rw [hper hsame, (hax x p.2 (by
            rw [abs_le]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)).2]
      · rintro q (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;>
          have hs2 : |s| ≤ 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · exact ⟨mem_iUnion.2 ⟨_, _, (hax x s hs2).1⟩, (s, 0), ⟨hs, by norm_num, by norm_num⟩,
            by simp only []; rw [← (hax x s hs2).1, hproj, X.box_fst]⟩
        · exact ⟨mem_iUnion.2 ⟨_, _, (hax x s hs2).2⟩, (0, s), ⟨⟨by norm_num, by norm_num⟩, hs⟩,
            by simp only []; rw [← (hax x s hs2).2, hproj, X.box_snd]⟩

end BoxSystem

end SkeinStructure.StateSurface
