/-
The circle around a hook, based in front of the clasps.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Front
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Meridian

/-!
# The circle around a hook, based in front of the clasps

The path beside a leg from the foot of a hook to the foot of the other hook of its slab is in front
of the clasps.  So the circle around the middle of a hook, based in front through its leg, is the
loop along the other hook, based there in front through its two feet.

## Main results

* `FiniteTypeFoundations.Clasp.mk_conj_hook`.
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

variable {g : ℕ}

/-- The side, in the view of a face, of the other hook along which a leg of its hook leads. -/
def viewSign : Bool → ℝ
  | true => -1
  | false => 1

theorem abs_viewSign (top : Bool) : |viewSign top| = 1 := by
  cases top <;> simp [viewSign]

/-- A point in turned coordinates beside both of the legs. -/
def IsBeside (q : ℝ × ℝ × ℝ) : Prop :=
  q.1 ∈ Icc 20 120 ∧ q.2.1 ∈ Icc (-240) (-20) ∧ q.2.2 ∈ Icc (-240) 240

theorem legPoint_of_isBeside {top : Bool} {q : ℝ × ℝ × ℝ} (h : IsBeside q) :
    legPoint top (viewSign top) (faceTurn top q) = faceTurn top q := by
  obtain ⟨hX, hY, hZ⟩ := h
  have hb : InBox q := ⟨abs_le.2 ⟨by linarith [hX.1], hX.2⟩,
    abs_le.2 ⟨hY.1, by linarith [hY.2]⟩, abs_le.2 hZ⟩
  refine legPoint_eq_self (abs_viewSign top) (by rwa [faceTurn_faceTurn]) ?_ ?_
  all_goals cases top
  · simp only [faceTurn, turnHalf_apply, viewSign]
    linarith [(radiusScale_mem (-q.2.2)).2, hY.2]
  · simp only [faceTurn, Homeomorph.refl_apply, id_eq, viewSign]
    linarith [(radiusScale_mem q.2.2).2, hX.1]
  · simp only [faceTurn, turnHalf_apply, viewSign]
    exact Or.inl (by linarith [hX.1])
  · simp only [faceTurn, Homeomorph.refl_apply, id_eq, viewSign]
    exact Or.inl (by linarith [hY.2])

theorem planeAngle_floor : planeAngle (-240) = 0 := by
  rw [planeAngle, smoothTransition.zero_of_nonpos (by norm_num),
    smoothTransition.one_of_one_le (by norm_num)]
  ring

theorem planeAngle_ceiling : planeAngle 240 = π / 2 := by
  rw [planeAngle, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num)]
  ring

theorem isFront_viewPoint {i : Fin g} {top : Bool} {p : ℝ × ℝ × ℝ}
    (h : |(faceTurn top p).2.2| = 240 ∧ (planeTurn (-1) (faceTurn top p)).2.1 ≤ -20 ∨
      (planeTurn (-1) (faceTurn top p)).2.1 ≤ -120) : IsFront (viewPoint i top p) := by
  have e : ∀ c : ℝ × ℝ × ℝ, ((chart i).symm c) 1 = c.2.1 / 240 ∧
      ((chart i).symm c) 2 = c.2.2 / 240 := fun c => by
    have hc := (chart i).apply_symm_apply c
    rw [chart_apply, Prod.ext_iff, Prod.ext_iff] at hc
    constructor <;> linarith [hc.2.1, hc.2.2]
  obtain ⟨e1, e2⟩ := e (planeTurn (-1) (faceTurn top p))
  show viewPoint i top p 1 ≤ frontLimit (viewPoint i top p 2)
  rw [viewPoint, e1, e2]
  rcases h with ⟨hz, hy⟩ | hy
  · rw [frontLimit_of_one_le]
    · linarith
    · show 1 ≤ |(faceTurn top p).2.2 / 240|
      rw [abs_div, hz]; norm_num
  · linarith [neg_half_le_frontLimit ((planeTurn (-1) (faceTurn top p)).2.2 / 240)]

/-- Turned back, a point beside both legs at the height of a face is in front. -/
theorem planeTurn_snd_le {q : ℝ × ℝ × ℝ} (hq : IsBeside q) (hz : |q.2.2| = 240) :
    (planeTurn (-1) q).2.1 ≤ -20 := by
  obtain ⟨⟨hX, -⟩, ⟨-, hY⟩, -⟩ := hq
  set τ := turnTaper √(q.1 ^ 2 + q.2.1 ^ 2) with hτ
  have h0 : 0 ≤ τ := le_max_left _ _
  have h1 : τ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  obtain ⟨θ, hθ, hθ0, hθ1⟩ : ∃ θ, θ = -1 * planeAngle q.2.2 * τ ∧ -(π / 2) ≤ θ ∧ θ ≤ 0 := by
    refine ⟨_, rfl, ?_⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 240)).1 hz with e | e <;> rw [e]
    · rw [planeAngle_ceiling]; constructor <;> nlinarith [pi_pos]
    · rw [planeAngle_floor]; constructor <;> linarith [pi_pos]
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨hθ0, by linarith [pi_pos]⟩
  have hs : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hθ1 (by linarith [pi_pos])
  show q.1 * sin (-1 * planeAngle q.2.2 * τ) + q.2.1 * cos (-1 * planeAngle q.2.2 * τ) ≤ -20
  rw [← hθ]
  have hsum : 1 ≤ cos θ - sin θ := by nlinarith [sin_sq_add_cos_sq θ]
  nlinarith

/-- Beside the legs at the height of a face, or far out, a point is in front. -/
theorem isFront_of_isBeside {i : Fin g} {top : Bool} {q : ℝ × ℝ × ℝ} (hq : IsBeside q)
    (h : |q.2.2| = 240 ∨ q.2.1 ≤ -120) : IsFront (viewPoint i top (faceTurn top q)) := by
  refine isFront_viewPoint ?_
  rw [faceTurn_faceTurn]
  rcases h with h | h
  · exact Or.inl ⟨h, planeTurn_snd_le hq h⟩
  · refine Or.inr ?_
    rw [planeTurn_of_far (Or.inr (le_abs.2 (Or.inr (by linarith))))]
    exact h

theorem spacePoint_slabChart {V : Type*} [TopologicalSpace V] {i : Fin g} {top : Bool}
    {r : V → ℝ × ℝ × ℝ} {hr : Continuous r}
    {h : ∀ v, InBox (faceTurn top (r v)) ∧ IsClear (r v)} (v : V) :
    spacePoint (slabChart i top r hr h v : (claspBottomTop g).carrier) = viewPoint i top (r v) :=
  spacePoint_extPoint (inExterior_viewPoint i top (h v).1 (h v).2)

/-- **The path beside the legs**, from the foot at the floor of a view to the one at its ceiling,
is in front and in the region beside the leg. -/
theorem exists_besidePath (i : Fin g) (top : Bool) :
    ∃ J : Path (viewExt i top (-viewSign top * 60, viewSign top * 20, -240))
        (viewExt i top (-viewSign top * 20, viewSign top * 60, 240)),
      InFront J ∧ LiftsTo (legChart i top (abs_viewSign top)) J
        (-viewSign top * 60, viewSign top * 20, -240)
        (-viewSign top * 20, viewSign top * 60, 240) := by
  set s : ℝ := if top then 1 else -1 with hs
  let A : ℝ × ℝ × ℝ := faceTurn top (30, -200, -240 * s)
  let B : ℝ × ℝ × ℝ := faceTurn top (30, -200, 240 * s)
  set a : ℝ × ℝ × ℝ := (-viewSign top * 60, viewSign top * 20, -240) with ha
  set b : ℝ × ℝ × ℝ := (-viewSign top * 20, viewSign top * 60, 240) with hb
  let R : Set (ℝ × ℝ × ℝ) := {q | IsBeside q ∧ (|q.2.2| = 240 ∨ q.2.1 ≤ -120)}
  let Φ := legChart i top (abs_viewSign top)
  let c : Path a b := ((Path.segment a A).trans (Path.segment A B)).trans (Path.segment B b)
  have hseg : ∀ (u v : ℝ × ℝ × ℝ), faceTurn top u ∈ R → faceTurn top v ∈ R →
      ((faceTurn top u).2.2 = (faceTurn top v).2.2 ∨
        (faceTurn top u).2.1 ≤ -120 ∧ (faceTurn top v).2.1 ≤ -120) →
      ∀ t, faceTurn top (Path.segment u v t) ∈ R := by
    intro u v hu hv hcase t
    have e : faceTurn top (Path.segment u v t) =
        ((1 - (t : ℝ)) * (faceTurn top u).1 + t * (faceTurn top v).1,
          (1 - (t : ℝ)) * (faceTurn top u).2.1 + t * (faceTurn top v).2.1,
          (1 - (t : ℝ)) * (faceTurn top u).2.2 + t * (faceTurn top v).2.2) := by
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      cases top <;>
        simp only [faceTurn, turnHalf_apply, Homeomorph.refl_apply, id_eq, Prod.smul_fst,
          Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, Prod.mk.injEq] <;>
        first | exact ⟨trivial, trivial, by ring⟩ | exact ⟨trivial, trivial, trivial⟩ | rfl
    rw [e]
    obtain ⟨⟨hX, hY, hZ⟩, hu'⟩ := hu
    obtain ⟨⟨hX', hY', hZ'⟩, hv'⟩ := hv
    have key : ∀ (x y l r : ℝ), x ∈ Icc l r → y ∈ Icc l r →
        (1 - (t : ℝ)) * x + t * y ∈ Icc l r := fun x y l r hx hy =>
      convex_Icc l r hx hy (by linarith [t.2.2]) t.2.1 (by ring)
    refine ⟨⟨key _ _ _ _ hX hX', key _ _ _ _ hY hY', key _ _ _ _ hZ hZ'⟩, ?_⟩
    rcases hcase with h | ⟨h, h'⟩
    · rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
      all_goals first
        | (left; rw [← h, ← add_mul, sub_add_cancel, one_mul]; assumption)
        | (left; rw [h, ← add_mul, sub_add_cancel, one_mul]; assumption)
        | (right; exact (key _ _ _ _ ⟨hY.1, hu'⟩ ⟨hY'.1, hv'⟩).2)
    · exact Or.inr (key _ _ _ _ ⟨hY.1, h⟩ ⟨hY'.1, h'⟩).2
  have hA : faceTurn top A = (30, -200, -240 * s) := faceTurn_faceTurn _ _
  have hB : faceTurn top B = (30, -200, 240 * s) := faceTurn_faceTurn _ _
  have hmem : faceTurn top a ∈ R ∧ faceTurn top A ∈ R ∧ faceTurn top B ∈ R ∧
      faceTurn top b ∈ R := by
    rw [hA, hB]
    cases top <;>
      simp [R, IsBeside, ha, hb, hs, faceTurn, turnHalf_apply, viewSign] <;> norm_num
  have hc : ∀ t, faceTurn top (c t) ∈ R := by
    obtain ⟨m0, m1, m2, m3⟩ := hmem
    intro t
    have ht : c t ∈ range (Path.segment a A) ∪ range (Path.segment A B) ∪
        range (Path.segment B b) := by
      rw [← Path.trans_range, ← Path.trans_range]; exact mem_range_self t
    rcases ht with (⟨t', e⟩ | ⟨t', e⟩) | ⟨t', e⟩ <;> rw [← e]
    · refine hseg a A m0 m1 (Or.inl ?_) t'
      rw [hA]
      cases top <;> simp [ha, hs, faceTurn, turnHalf_apply]
    · exact hseg A B m1 m2 (Or.inr ⟨by rw [hA]; norm_num, by rw [hB]; norm_num⟩) t'
    · refine hseg B b m2 m3 (Or.inl ?_) t'
      rw [hB]
      cases top <;> simp [hb, hs, faceTurn, turnHalf_apply]
  have hfix : ∀ q, faceTurn top q ∈ R → legPoint top (viewSign top) q = q := fun q hq => by
    simpa [faceTurn_faceTurn] using legPoint_of_isBeside (top := top) hq.1
  have hΦ : ∀ t, Φ (c t) = viewExt i top (c t) := fun t => by
    show extPoint g (viewPoint i top (legPoint top _ (c t))) = _
    rw [hfix _ (hc t)]
    rfl
  refine ⟨liftedPath Φ c ?_ ?_, fun t => ?_, c, liftedPath_apply Φ c _ _⟩
  · have := hΦ 0; rw [c.source] at this; exact this.symm
  · have := hΦ 1; rw [c.target] at this; exact this.symm
  · rw [liftedPath_apply]
    show IsFront (spacePoint (slabChart i top _ _ _ (c t) : (claspBottomTop g).carrier))
    rw [spacePoint_slabChart, hfix _ (hc t), ← faceTurn_faceTurn top (c t)]
    exact isFront_of_isBeside (hc t).1 (hc t).2

/-- The segment under the bar between the feet of the other hook is in front. -/
theorem exists_lowSegment (i : Fin g) (top : Bool) :
    ∃ S : Path (viewExt i top (-viewSign top * 60, viewSign top * 20, -240))
        (viewExt i top (viewSign top * 60, viewSign top * 20, -240)),
      InFront S ∧ LiftsTo (lowChart i top (abs_viewSign top)) S
        (-viewSign top * 60, viewSign top * 20, -240)
        (viewSign top * 60, viewSign top * 20, -240) := by
  set a : ℝ × ℝ × ℝ := (-viewSign top * 60, viewSign top * 20, -240) with ha
  set b : ℝ × ℝ × ℝ := (viewSign top * 60, viewSign top * 20, -240) with hb
  have hval : ∀ t, ∃ x ∈ Icc (-60 : ℝ) 60,
      Path.segment a b t = (x, viewSign top * 20, -240) := fun t => by
    refine ⟨viewSign top * (60 * (2 * (t : ℝ) - 1)), ?_, ?_⟩
    · have := t.2.1; have := t.2.2
      cases top <;> simp only [viewSign] <;> constructor <;> linarith
    · rw [ha, hb, Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
  have hfix : ∀ t, lowPoint top (viewSign top) (Path.segment a b t) = Path.segment a b t :=
    fun t => by
    obtain ⟨x, hx, e⟩ := hval t
    rw [e]
    refine lowPoint_eq_self (inBox_of_bounds ?_ ?_ (by norm_num)) rfl (by norm_num)
    · exact le_trans (abs_le.2 hx) (by cases top <;> norm_num)
    · cases top <;> norm_num [viewSign]
  let Φ := lowChart i top (abs_viewSign top)
  have hΦ : ∀ t, Φ (Path.segment a b t) = viewExt i top (Path.segment a b t) := fun t => by
    show extPoint g (viewPoint i top (lowPoint top _ _)) = _
    rw [hfix t]
    rfl
  refine ⟨liftedPath Φ (Path.segment a b) ?_ ?_, fun t => ?_, _, liftedPath_apply Φ _ _ _⟩
  · have := hΦ 0; rw [Path.source] at this; exact this.symm
  · have := hΦ 1; rw [Path.target] at this; exact this.symm
  · rw [liftedPath_apply]
    show IsFront (spacePoint (slabChart i top _ _ _ (Path.segment a b t) :
      (claspBottomTop g).carrier))
    rw [spacePoint_slabChart, hfix t]
    obtain ⟨x, hx, e⟩ := hval t
    rw [e]
    refine isFront_viewPoint (Or.inl ?_)
    cases top
    · refine ⟨by simp [faceTurn, turnHalf_apply], ?_⟩
      simp only [faceTurn, turnHalf_apply, viewSign, neg_neg, one_mul]
      have hr : turnTaper √((20 : ℝ) ^ 2 + x ^ 2) = 1 := by
        have : √((20 : ℝ) ^ 2 + x ^ 2) ≤ 106 := by
          rw [sqrt_le_left (by norm_num)]; nlinarith [hx.1, hx.2]
        rw [turnTaper, min_eq_left ((le_div_iff₀ (by norm_num)).2 (by linarith)),
          max_eq_right zero_le_one]
      simp only [planeTurn, planeAngle_ceiling, hr, mul_one, neg_mul, one_mul, sin_neg, cos_neg,
        sin_pi_div_two, cos_pi_div_two, mul_zero, add_zero, mul_neg, le_refl]
    · refine ⟨by simp [faceTurn], ?_⟩
      simp [faceTurn, planeTurn, planeAngle_floor, viewSign]

/-- **The circle around a hook, based in front through its leg, is the loop along the other hook,
based in front through its feet.** -/
theorem mk_conj_hook (i : Fin g) (top : Bool) {base : (claspBottomTop g).exterior}
    (A : Path base (viewExt i top (-viewSign top * 20, viewSign top * 60, 240))) (hA : InFront A)
    (K : Path (viewExt i top (-viewSign top * 20, viewSign top * 60, 240))
      (viewExt i top (-viewSign top * 5, 0, -36)))
    (hK : LiftsTo (legChart i top (abs_viewSign top)) K
      (-viewSign top * 20, viewSign top * 60, 240) (-viewSign top * 5, 0, -36))
    (C : Path (viewExt i top (-viewSign top * 5, 0, -36))
      (viewExt i top (-viewSign top * 5, 0, -36)))
    (hC : ∀ t, C t = viewExt i top
      (-viewSign top * (5 * cos (2 * π * t)), 0, -36 - 3 * sin (2 * π * t)))
    (U : Path base (viewExt i top (-viewSign top * 60, viewSign top * 20, -240))) (hU : InFront U)
    (W : Path base (viewExt i top (viewSign top * 60, viewSign top * 20, -240))) (hW : InFront W)
    (P : Path (viewExt i top (viewSign top * 60, viewSign top * 20, -240))
      (viewExt i top (-viewSign top * 60, viewSign top * 20, -240)))
    (hP : LiftsTo (bandChart i top (abs_viewSign top)) P
      (viewSign top * 60, viewSign top * 20, -240) (-viewSign top * 60, viewSign top * 20, -240)) :
    Path.Homotopic.Quotient.mk (((A.trans K).trans C).trans (A.trans K).symm) =
      Path.Homotopic.Quotient.mk ((W.trans P).trans U.symm) := by
  obtain ⟨J, hJ, hJ'⟩ := exists_besidePath i top
  obtain ⟨S, hS, hS'⟩ := exists_lowSegment i top
  have E1 := mk_conj_middleCircle i top (abs_viewSign top) (J.trans K) (hJ'.trans hK) C hC S hS'
    P hP
  have E2 := mk_eq_of_inFront hA (hU.trans hJ)
  have E3 := mk_eq_of_inFront hW (hU.trans hS)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at E1 E2 E3 ⊢
  rw [E2, E3]
  generalize Path.Homotopic.Quotient.mk U = u
  generalize Path.Homotopic.Quotient.mk J = j at E1 ⊢
  generalize Path.Homotopic.Quotient.mk K = k at E1 ⊢
  generalize Path.Homotopic.Quotient.mk C = c at E1 ⊢
  generalize Path.Homotopic.Quotient.mk S = s at E1 ⊢
  generalize Path.Homotopic.Quotient.mk P = p at E1 ⊢
  have hu : (u.trans (j.trans k)).symm = (j.trans k).symm.trans u.symm := by
    induction u using Path.Homotopic.Quotient.ind with | mk u =>
    induction j using Path.Homotopic.Quotient.ind with | mk j =>
    induction k using Path.Homotopic.Quotient.ind with | mk k =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  rw [Path.Homotopic.Quotient.trans_assoc u j k, hu,
    Path.Homotopic.Quotient.trans_assoc u (j.trans k) c,
    Path.Homotopic.Quotient.trans_assoc u _ ((j.trans k).symm.trans u.symm),
    ← Path.Homotopic.Quotient.trans_assoc ((j.trans k).trans c) _ u.symm, E1]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end Clasp

end FiniteTypeFoundations

end
