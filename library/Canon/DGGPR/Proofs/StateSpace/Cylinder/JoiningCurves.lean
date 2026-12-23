/-
Handle curves on the standard surface.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideArcs
import Canon.Surface.HandleCurves
import Canon.Surface.Wajnryb.Proofs.Relations.RimCurve

/-!
# Handle curves on the standard surface

On the standard surface of genus `g + 1` the closed curves across the holes on the positive side
of the axis, the rims of the holes and the ovals over the inner gaps cross as handle curves do.
All of them are smooth, so there are twists about each for either orientation.

## Main results

* `Canon.StandardSurface.crossOnce_arcCurve_rimCircle`
* `Canon.StandardSurface.isHandleCurves_arcCurve`
* `Canon.StandardSurface.exists_isDehnTwist_handleCurves`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeOrientation)

variable {g k l : ℕ}

/-- The abscissae of the rim of a hole are within one of its centre. -/
theorem rimCircle_coord (hl : l < g) {p : Surface g} (hp : p ∈ rimCircle g l) :
    (incl p 0 - holeAbscissa l) ^ 2 + incl p 1 ^ 2 = 1 := by
  have h := hp.2
  simp [holeAt, hl, factor] at h
  rw [holeAbscissa]
  linarith

/-- A curve across a hole crosses the rim of the hole once. -/
theorem crossOnce_arcCurve_rimCircle (hk : k < g) (s : Bool) :
    _root_.Surface.CrossOnce (arcCurve g s hk).range (rimCircle g k) := by
  refine crossOnce_bandCore (isAnnularBand_arcBand hk s) (1 / 2) (fun σ t hσ => ⟨fun h => ?_,
    fun h => ?_⟩) ?_
  · obtain ⟨-, -, hr, hS⟩ := arcPlane_mem hk ((1 / 2 + σ, t) : ℝ × ℝ)
    have hz := h.1
    rw [incl_arcBand hk] at hz
    refine (sin_turn_eq_zero_iff (s₀ := 1 / 2) (.inr rfl) hσ).1 ?_
    have hz' : arcRadius g k (arcAbscissa k t) * Real.sin (2 * π * (1 / 2 + σ)) *
        √(arcStretch g k (arcPlane g k (1 / 2 + σ, t))) = 0 := by simpa [arcPoint] using hz
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hz').resolve_right (Real.sqrt_pos.2 hS).ne')).resolve_left
      hr.ne'
  · subst h
    have hp : (2 * π * 2⁻¹ : ℝ) = π := by ring
    obtain ⟨-, -, hA, -⟩ := holeEdge_lt_rim (g := g) hk (abs_arcAbscissa (k := k) t)
    refine ⟨?_, ?_⟩
    · simp [incl_arcBand hk, arcPoint, hp]
    · simp [holeAt, hk, factor, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius, sign, hp]
      rw [show 3 * ((k : ℝ) + 1) = holeAbscissa k from rfl]
      have e : holeEdge k (arcAbscissa k t) ^ 2 = 1 - (arcAbscissa k t - holeAbscissa k) ^ 2 :=
        Real.sq_sqrt hA.le
      cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linear_combination e
  · rintro p ⟨⟨x, rfl⟩, hr⟩
    have h2 : incl (arcBand g k s (x, 0)) 0 = holeAbscissa k ∧
        0 < sign s * incl (arcBand g k s (x, 0)) 1 := arcCurve_coord hk ⟨x, rfl⟩
    have hsq : (incl (arcBand g k s (x, 0)) 0 - holeAbscissa k) ^ 2 +
        incl (arcBand g k s (x, 0)) 1 ^ 2 = 1 := rimCircle_coord hk hr
    rw [h2.1, sub_self] at hsq
    have hy : incl (arcBand g k s (x, 0)) 1 = sign s := by
      have := h2.2
      cases s <;> simp [sign] at this ⊢ <;> nlinarith
    have h0 : arcAbscissa k 0 = holeAbscissa k := by simp [arcAbscissa]
    have hp : (2 * π * 2⁻¹ : ℝ) = π := by ring
    refine mem_singleton_iff.2 (isEmbedding_incl.injective ?_)
    ext i
    fin_cases i
    · show incl (arcBand g k s (x, 0)) 0 = _
      rw [h2.1]
      simp [incl_arcBand hk, arcPoint, arcPlane, h0]
    · show incl (arcBand g k s (x, 0)) 1 = _
      rw [hy]
      simp [incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius, h0, holeEdge, sign, hp]
      ring_nf
    · show incl (arcBand g k s (x, 0)) 2 = _
      rw [hr.1]
      simp [incl_arcBand hk, arcPoint, hp]

/-- A curve across a hole misses the rims of the others. -/
theorem disjoint_arcCurve_rimCircle (hk : k < g) (hl : l < g) (h : k ≠ l) (s : Bool) :
    Disjoint (arcCurve g s hk).range (rimCircle g l) :=
  disjoint_left.2 fun p hp hr => by
    have hsq := rimCircle_coord hl hr
    rw [(arcCurve_coord hk hp).1] at hsq
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      have : ((k : ℤ) - l) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs this
    have h2 : (1 : ℝ) ≤ ((k : ℝ) - l) ^ 2 := by
      rw [← sq_abs]; nlinarith
    simp only [holeAbscissa] at hsq
    nlinarith

/-- A curve across a hole misses the ovals over the gaps. -/
theorem disjoint_arcCurve_gapOval (hk : k < g) (l : ℕ) (s : Bool) :
    Disjoint (arcCurve g s hk).range (gapOval g l) :=
  disjoint_left.2 fun p hp hr => by
    have h := (arcCurve_coord hk hp).2
    rw [show incl p 1 = 0 from hr.2, mul_zero] at h
    exact h.false

/-- Curves across different holes are disjoint. -/
theorem disjoint_arcCurve (hk : k < g) (hl : l < g) (h : k ≠ l) (s t : Bool) :
    Disjoint (arcCurve g s hk).range (arcCurve g t hl).range :=
  disjoint_left.2 fun p hp hp' => h (by
    have := (arcCurve_coord hk hp).1.symm.trans (arcCurve_coord hl hp').1
    simpa [holeAbscissa] using this)

/-- The two curves across one hole are disjoint. -/
theorem disjoint_arcCurve_not (hk : k < g) :
    Disjoint (arcCurve g true hk).range (arcCurve g false hk).range :=
  disjoint_left.2 fun p hp hp' => by
    have h1 := (arcCurve_coord hk hp).2
    have h2 := (arcCurve_coord hk hp').2
    simp [sign] at h1 h2
    linarith

/-- Each abscissa is continuous. -/
theorem continuous_incl_coord (i : Fin 3) : Continuous fun p : Surface g => incl p i := by
  have := isEmbedding_incl (f := regular g) |>.continuous
  fun_prop

/-- No point of the surface is over a centre of a hole. -/
theorem incl_one_ne_zero_of_centre (hk : k < g) {p : Surface g}
    (hp : incl p 0 = holeAbscissa k) : incl p 1 ≠ 0 := fun h => by
  have := factor_incl_nonneg p (some ⟨k, hk⟩)
  simp only [factor, hp, h, holeAbscissa] at this
  norm_num at this

/-- A point of the chord strictly between two centres is on the oval over their gap. -/
theorem mem_gapOval_of_coord {p : Surface g} (h0 : incl p 1 = 0)
    (h1 : holeAbscissa k < incl p 0) (h2 : incl p 0 < holeAbscissa (k + 1)) :
    p ∈ gapOval g (k + 1) := by
  refine ⟨⟨by simp [h0], fun _ => ?_, fun _ => ?_⟩, h0⟩
  · simp only [holeAbscissa] at h1
    push_cast
    linarith
  · simp only [holeAbscissa] at h2
    push_cast at h2 ⊢
    linarith

/-- Over the middle between two centres there are points on either side. -/
theorem exists_middle_point (hk : k + 1 < g) (s : Bool) :
    ∃ p : Surface g, incl p 0 = holeAbscissa k + 3 / 2 ∧ incl p 1 = sign s / 4 := by
  have hw : InRegion g (holeAbscissa k + 3 / 2, sign s / 4) := fun i => by
    have h4 : (sign s / 4) ^ 2 = 1 / 16 := by cases s <;> simp [sign] <;> norm_num
    have hk' : (k : ℝ) + 2 ≤ g := by exact_mod_cast hk
    rcases i with _ | i
    · simp only [factor, holeAbscissa]
      simp [h4]
      nlinarith [k.cast_nonneg (α := ℝ)]
    · simp only [factor, holeAbscissa]
      simp [h4]
      have : (0 : ℝ) ≤ ((k : ℝ) - i) * ((k : ℝ) - i + 1) := by
        rcases lt_or_ge k (i : ℕ) with h | h
        · have : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
          nlinarith
        · have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast h
          nlinarith
      nlinarith
  exact ⟨lift g true (holeAbscissa k + 3 / 2, sign s / 4), by simp [incl_lift _ hw],
    by simp [incl_lift _ hw]⟩

/-- No centre lies strictly between two neighbouring ones. -/
theorem holeAbscissa_not_between {x : ℝ} (h1 : holeAbscissa k < x) (h2 : x < holeAbscissa (k + 1))
    (h : x = holeAbscissa l) : False := by
  simp only [holeAbscissa, Nat.cast_add, Nat.cast_one] at h h1 h2
  subst h
  have h1' : (k : ℝ) < l := by linarith
  have h2' : (l : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
  norm_cast at h1' h2'
  omega

/-- Between two neighbouring centres, on either side, there is a piece cut off by the curves across
the two holes and the oval between them, which meets no curve across a hole and no oval. -/
theorem exists_pants (hk : k + 1 < g) (s : Bool) :
    ∃ p ∉ (arcCurve g s (show k < g by omega)).range ∪ gapOval g (k + 1) ∪
        (arcCurve g s hk).range,
      Disjoint (connectedComponentIn ((arcCurve g s (show k < g by omega)).range ∪
          gapOval g (k + 1) ∪ (arcCurve g s hk).range)ᶜ p)
        {q | (∃ l, incl q 0 = holeAbscissa l) ∨ incl q 1 = 0} := by
  obtain ⟨p, hp0, hp1⟩ := exists_middle_point hk s
  have hc : Continuous fun q : Surface g => sign s * incl q 1 :=
    continuous_const.mul (continuous_incl_coord 1)
  let W : Set (Surface g) :=
    {q | holeAbscissa k < incl q 0 ∧ incl q 0 < holeAbscissa (k + 1) ∧ 0 < sign s * incl q 1}
  have hW : IsOpen W := (isOpen_lt continuous_const (continuous_incl_coord 0)).inter
    ((isOpen_lt (continuous_incl_coord 0) continuous_const).inter (isOpen_lt continuous_const hc))
  have hcl : closure W ⊆ {q | holeAbscissa k ≤ incl q 0 ∧ incl q 0 ≤ holeAbscissa (k + 1) ∧
      0 ≤ sign s * incl q 1} := closure_minimal (fun q h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
    ((isClosed_le continuous_const (continuous_incl_coord 0)).inter
      ((isClosed_le (continuous_incl_coord 0) continuous_const).inter
        (isClosed_le continuous_const hc)))
  have hp : p ∈ W := by
    refine ⟨by linarith, by simp only [holeAbscissa] at hp0 ⊢; push_cast; linarith, ?_⟩
    rw [hp1, mul_div_assoc', sign_mul_self]; norm_num
  have hpT : p ∉ (arcCurve g s (show k < g by omega)).range ∪ gapOval g (k + 1) ∪
      (arcCurve g s hk).range := by
    rintro ((h | h) | h)
    · exact hp.1.ne' (arcCurve_coord _ h).1
    · exact hp.2.2.ne' (by rw [show incl p 1 = 0 from h.2, mul_zero])
    · exact hp.2.1.ne (arcCurve_coord _ h).1
  refine ⟨p, hpT, (disjoint_left.2 fun q hq hq' => ?_).mono_left
    (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW
      ⟨p, mem_connectedComponentIn hpT, hp⟩ ?_)⟩
  · rcases hq' with ⟨l, hl⟩ | h
    · exact holeAbscissa_not_between hq.1 hq.2.1 hl
    · exact hq.2.2.ne' (by rw [h, mul_zero])
  · rintro q ⟨hq, hqC⟩
    have hqT := connectedComponentIn_subset _ _ hqC
    simp only [mem_compl_iff, mem_union, not_or, mem_range_arcCurve_iff] at hqT
    obtain ⟨h1, h2, h3⟩ := hcl hq
    rcases h3.lt_or_eq with h3 | h3
    · exact ⟨h1.lt_of_ne fun e => hqT.1.1 ⟨e.symm, h3⟩,
        h2.lt_of_ne fun e => hqT.2 ⟨e, h3⟩, h3⟩
    · have h0 : incl q 1 = 0 := by cases s <;> simpa [sign] using h3.symm
      exact absurd (mem_gapOval_of_coord h0
        (h1.lt_of_ne fun e => incl_one_ne_zero_of_centre (by omega) e.symm h0)
        (h2.lt_of_ne fun e => incl_one_ne_zero_of_centre hk e h0)) hqT.1.2

/-- The piece left of the first centre and below the second is cut off by the upper curve across
the first hole, the oval after it and the lower curve across the second hole. -/
theorem exists_pants_first (h1g : 1 < g) :
    ∃ p ∉ (arcCurve g true (show 0 < g by omega)).range ∪ gapOval g 1 ∪
        (arcCurve g false h1g).range,
      Disjoint (connectedComponentIn ((arcCurve g true (show 0 < g by omega)).range ∪
          gapOval g 1 ∪ (arcCurve g false h1g).range)ᶜ p)
        {q | (∃ l, 1 ≤ l ∧ incl q 0 = holeAbscissa l) ∨
          incl q 0 = holeAbscissa 0 ∧ 0 < incl q 1 ∨ incl q 1 = 0 ∧ holeAbscissa 0 ≤ incl q 0} := by
  obtain ⟨p, hp0, hp1⟩ := exists_middle_point (k := 0) h1g false
  have e0 : holeAbscissa 0 = 3 := by simp [holeAbscissa]
  have e1 : holeAbscissa 1 = 6 := by simp [holeAbscissa]; norm_num
  rw [e0] at hp0
  rw [show sign false = -1 from rfl] at hp1
  let W : Set (Surface g) := {q | incl q 0 < 3 ∨ incl q 0 < 6 ∧ incl q 1 < 0}
  have c0 := continuous_incl_coord (g := g) 0
  have c1 := continuous_incl_coord (g := g) 1
  have hW : IsOpen W := (isOpen_lt c0 continuous_const).union
    ((isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const))
  have hcl : closure W ⊆ {q | incl q 0 ≤ 3 ∨ incl q 0 ≤ 6 ∧ incl q 1 ≤ 0} :=
    closure_minimal (fun q h => h.imp le_of_lt fun h => ⟨h.1.le, h.2.le⟩)
      ((isClosed_le c0 continuous_const).union
        ((isClosed_le c0 continuous_const).inter (isClosed_le c1 continuous_const)))
  have hp : p ∈ W := .inr ⟨by linarith, by linarith⟩
  have hpT : p ∉ (arcCurve g true (show 0 < g by omega)).range ∪ gapOval g 1 ∪
      (arcCurve g false h1g).range := by
    rintro ((h | h) | h)
    · linarith [(arcCurve_coord _ h).1]
    · linarith [show incl p 1 = 0 from h.2]
    · linarith [(arcCurve_coord _ h).1]
  refine ⟨p, hpT, (disjoint_left.2 fun q hq hq' => ?_).mono_left
    (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW
      ⟨p, mem_connectedComponentIn hpT, hp⟩ ?_)⟩
  · rcases hq' with ⟨l, hl, hq0⟩ | ⟨hq0, hq1⟩ | ⟨hq1, hq0⟩
    · have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      rw [holeAbscissa] at hq0
      rcases hq with h | ⟨h, -⟩ <;> linarith
    · rcases hq with h | ⟨-, h⟩ <;> linarith
    · rcases hq with h | ⟨-, h⟩ <;> linarith
  · rintro q ⟨hq, hqC⟩
    have hqT := connectedComponentIn_subset _ _ hqC
    simp only [mem_compl_iff, mem_union, not_or, mem_range_arcCurve_iff, sign, if_true,
        Bool.false_eq_true,
      if_false, one_mul, neg_mul, neg_pos, e0, e1] at hqT
    by_contra hW'
    simp only [W, mem_ofPred_eq, not_or, not_and, not_lt] at hW'
    obtain ⟨h3, h6⟩ := hW'
    rcases lt_trichotomy (incl q 1) 0 with hy | hy | hy
    · have h : incl q 0 ≤ 6 := by rcases hcl hq with h | ⟨h, -⟩ <;> linarith
      exact hqT.2 ⟨h.antisymm (not_lt.1 fun h' => (h6 h').not_gt hy), hy⟩
    · have h : incl q 0 ≤ 6 := by rcases hcl hq with h | ⟨h, -⟩ <;> linarith
      refine hqT.1.2 (mem_gapOval_of_coord hy ?_ ?_)
      · exact (e0.le.trans h3).lt_of_ne fun e =>
          incl_one_ne_zero_of_centre (by omega) e.symm hy
      · exact (h.trans e1.ge).lt_of_ne fun e => incl_one_ne_zero_of_centre h1g e hy
    · refine hqT.1.1 ⟨?_, hy⟩
      rcases hcl hq with h | ⟨-, h⟩
      · exact h.antisymm h3
      · exact absurd h hy.not_ge

variable (g) in
/-- **Handle curves on the standard surface.** -/
theorem isHandleCurves_arcCurve :
    _root_.Surface.IsHandleCurves (fun j : Fin (g + 1) => (arcCurve (g + 1) true j.2).range)
      (fun j => rimCircle (g + 1) j) (fun j : Fin g => gapOval (g + 1) (j + 1))
      (fun j : Fin (g + 1) => (arcCurve (g + 1) (decide (j = 0)) j.2).range) where
  isOfType := _root_.Surface.isOfType_of_homeomorph_standard
    (_root_.Surface.nonempty_homeomorph_closedModel_standard (g + 1)).some
  isSimpleClosedCurve_ab j :=
    ⟨SimpleClosedCurve.isSimpleClosedCurve_range _, isSimpleClosedCurve_rimCircle _ _⟩
  isSimpleClosedCurve_c j := isSimpleClosedCurve_gapOval (by omega) (by omega)
  isSimpleClosedCurve_e j := SimpleClosedCurve.isSimpleClosedCurve_range _
  e_zero := by simp
  crossOnce_ab j := crossOnce_arcCurve_rimCircle j.2 true
  crossOnce_eb j := crossOnce_arcCurve_rimCircle j.2 _
  crossOnce_cb j :=
    ⟨crossOnce_gapOval_rimCircle (by omega) (by omega) j.castSucc.2 (.inr rfl),
      crossOnce_gapOval_rimCircle (by omega) (by omega) j.succ.2 (.inl (by simp))⟩
  disjoint_handles j j' h :=
    have h' : (j : ℕ) ≠ j' := Fin.val_ne_iff.2 h
    ⟨disjoint_arcCurve j.2 j'.2 h' _ _, disjoint_arcCurve_rimCircle j.2 j'.2 h' _,
      disjoint_rimCircle j.2 j'.2 h', disjoint_arcCurve j.2 j'.2 h' _ _,
      disjoint_arcCurve_rimCircle j.2 j'.2 h' _, disjoint_arcCurve j.2 j'.2 h' _ _⟩
  disjoint_ae j h := by
    simpa [h] using disjoint_arcCurve_not j.2
  disjoint_c j := ⟨fun j' => ⟨(disjoint_arcCurve_gapOval j'.2 _ _).symm,
      (disjoint_arcCurve_gapOval j'.2 _ _).symm⟩, fun j' h1 h2 =>
    disjoint_gapOval_rimCircle (by omega) (by omega) j'.2
      (fun e => h2 (Fin.ext (by simpa using e)))
      (fun e => h1 (Fin.ext (by simpa using Nat.succ_injective e)))⟩
  disjoint_cc j j' h := disjoint_gapOval (by omega) (by omega)
    fun e => h (Fin.ext (Nat.succ_injective e))
  pants_a j := by
    have hjk : (j : ℕ) + 1 < g + 1 := by omega
    obtain ⟨p, hp, h⟩ := exists_pants hjk true
    refine ⟨p, hp, h.mono_right ?_⟩
    rintro q (hq | hq)
    · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hq <;> exact .inl ⟨i, (arcCurve_coord _ hi).1⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact .inr hi.2
  pants_e j := by
    have hjk : (j : ℕ) + 1 < g + 1 := by omega
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · obtain ⟨p, hp, h⟩ := exists_pants_first (g := g + 1) (by omega)
      obtain ⟨j, hjg⟩ := j
      obtain rfl : j = 0 := hj
      refine ⟨p, hp, h.mono_right ?_⟩
      rintro q (hq | hq)
      · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hq
        all_goals obtain ⟨hx, hy⟩ := arcCurve_coord _ hi
        all_goals rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi0
        · exact .inr (.inl ⟨by rw [hx, hi0], by simpa [sign] using hy⟩)
        · exact .inl ⟨i, hi0, hx⟩
        · exact .inr (.inl ⟨by rw [hx, hi0], by simpa [sign, show i = 0 from Fin.ext hi0] using hy⟩)
        · exact .inl ⟨i, hi0, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        refine .inr (.inr ⟨hi.2, ?_⟩)
        have := hi.1.2.1 (by omega)
        simp only [holeAbscissa, Nat.cast_zero]
        push_cast at this
        linarith [(i : ℕ).cast_nonneg (α := ℝ)]
    · obtain ⟨p, hp, h⟩ := exists_pants hjk false
      have hj' : decide (j.castSucc = 0) = false :=
        decide_eq_false fun e => hj.ne' (congrArg Fin.val e)
      simp only [hj', Fin.succ_ne_zero, decide_false]
      refine ⟨p, hp, h.mono_right ?_⟩
      rintro q (hq | hq)
      · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hq <;> exact .inl ⟨i, (arcCurve_coord _ hi).1⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact .inr hi.2

/-- There is a twist about every smooth simple closed curve, for either orientation. -/
theorem exists_isDehnTwist_range (o : Manifold.Orientation (𝓡 2) (Surface g))
    (a : SimpleClosedCurve (𝓡 2) (Surface g)) :
    ∃ τ, _root_.Surface.IsDehnTwist o ∅ a.range τ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, hpos⟩ := a.exists_band o.toOther planeOrientation
  rw [show a.range = range fun x : ℝ => e (x, 0) from congrArg range (funext hcore).symm]
  exact _root_.Surface.exists_isDehnTwist_of_band o he hpos (disjoint_empty _)

/-- An oval over an inner gap is a smooth curve. -/
theorem exists_smooth_gapOval (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ a : SimpleClosedCurve (𝓡 2) (Surface g), a.range = gapOval g k := by
  obtain ⟨e, he, -, -, hcore, -⟩ := exists_gapTwist (g := g) hk hk0
  exact ⟨he.parallel 0, hcore⟩

/-- There are twists about the handle curves, for either orientation. -/
theorem exists_isDehnTwist_handleCurves (o : Manifold.Orientation (𝓡 2) (Surface (g + 1))) :
    (∀ j : Fin (g + 1),
      (∃ τ, _root_.Surface.IsDehnTwist o ∅ (arcCurve (g + 1) true j.2).range τ) ∧
        ∃ τ, _root_.Surface.IsDehnTwist o ∅ (rimCircle (g + 1) j) τ) ∧
      ∀ j : Fin g, ∃ τ, _root_.Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) τ := by
  refine ⟨fun j => ⟨exists_isDehnTwist_range o _, ?_⟩, fun j => ?_⟩
  · obtain ⟨a, ha⟩ := exists_smooth_rimCircle (g + 1) j
    exact ha ▸ exists_isDehnTwist_range o a
  · obtain ⟨a, ha⟩ := exists_smooth_gapOval (g := g + 1) (k := (j : ℕ) + 1) (by omega) (by omega)
    exact ha ▸ exists_isDehnTwist_range o a

end Canon.StandardSurface

end
