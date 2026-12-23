/-
Hanging arcs with moving legs in a band, as blackboard tangles.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Leg
import Canon.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.GraphBraid.Family
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence

/-!
# Hanging arcs with moving legs

In the box of width `m + 1` and height `2` there hang `m` arcs, each with a scaled depth of the
model arc and pulled up by its own amount.  In the band of heights between `3/2` and `7/4` their
`2 m` legs move as given graphs, which are at the feet outside the band.  With the blackboard
framing they are framed tangles with standard ends, and paths of them are isotopies.

## Main definitions

* `FiniteTypeFoundations.LineCap.IsDrawing`, `IsDrawing.tangle`: the tangles.

## Main results

* `FiniteTypeFoundations.LineCap.freeEndIsotopic_drawing`: paths of drawings are isotopies.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- The stretched first coordinate of a foot. -/
def footPlace (e : Fin m × Bool) : ℝ := (e.1 : ℝ) + if e.2 then 5 / 4 else 3 / 4

/-- The data of a drawing: the scale of the depth, the amounts by which the arcs are pulled up,
and the motion of the legs in the band. -/
structure IsDrawing (σ : ℝ) (up : Fin m → ℝ) (Q : Fin m × Bool → ℝ → ℝ × ℝ) : Prop where
  scale : σ ∈ Icc (0 : ℝ) 1
  pull : ∀ a, up a ∈ Icc (0 : ℝ) (1 / 4)
  contDiff : ∀ e, ContDiff ℝ ∞ (Q e)
  outside : ∀ e z, z ≤ 1 / 2 ∨ 3 / 4 ≤ z → Q e z = (footPlace e, 0)
  mem : ∀ e z, (0 < (Q e z).1 ∧ (Q e z).1 < (m : ℝ) + 1) ∧ |(Q e z).2| < 1
  inj : ∀ e e' z, Q e z = Q e' z → e = e'

/-- The height of an arc pulled up by `l`. -/
def pulledHeight (l t : ℝ) : ℝ := 1 + (1 - l) * (legHeight t - 1)

/-- How far a leg is off its foot in the band. -/
def bandShift (up : Fin m → ℝ) (Q : Fin m × Bool → ℝ → ℝ × ℝ) (a : Fin m) (t : ℝ) : ℝ × ℝ :=
  if t < 1 / 2 then Q (a, false) (pulledHeight (up a) t) - (footPlace (a, false), 0)
  else Q (a, true) (pulledHeight (up a) t) - (footPlace (a, true), 0)

/-- The arc `a`. -/
def drawnArc (σ : ℝ) (up : Fin m → ℝ) (Q : Fin m × Bool → ℝ → ℝ × ℝ) (a : Fin m) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  ((a : ℝ) + 3 / 4 + legShift t + (bandShift up Q a t).1,
    σ * legDepth ((a : ℝ) + 3 / 4) t + (bandShift up Q a t).2, pulledHeight (up a) t + 1)

theorem abs_legDepth_lt (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |legDepth u t| < 1 := by
  have h1 := rightSide_nonneg (u + legShift t)
  have h2 := rightSide_le_one (u + legShift t)
  have h3 := bendDepth_nonneg t
  have h4 : bendDepth t ≤ 17 / 24 := by
    have := monotone_bendDepth ht.2
    rw [bendDepth_of_ge (show (1 : ℝ) / 3 ≤ 1 by norm_num)] at this
    linarith
  have h5 := le_legHeight t
  have h6 : legHeight t ≤ 1 := by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact legHeight_zero.le
    rcases eq_or_lt_of_le ht.2 with rfl | h1'
    · exact legHeight_one.le
    exact (legHeight_lt_one ⟨h0, h1'⟩).le
  rw [legDepth, abs_lt]
  unfold rightLevel
  constructor <;> nlinarith

theorem le_pulledHeight {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) (t : ℝ) :
    -1 / 2 ≤ pulledHeight l t := by
  unfold pulledHeight
  nlinarith [le_legHeight t, hl.1, hl.2]

/-- Above one half only the legs are met. -/
theorem legs_of_half_lt {l t : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) (h : 1 / 2 < pulledHeight l t) :
    t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  refine legHeight_ge_quarter (le_of_not_gt fun hlt => ?_)
  unfold pulledHeight at h
  nlinarith [hl.1, hl.2]

theorem pulledHeight_lt_one {l t : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    pulledHeight l t < 1 := by
  unfold pulledHeight
  nlinarith [legHeight_lt_one ht, hl.2]

theorem injective_legShift_pulledHeight {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) :
    Function.Injective fun t => (legShift t, pulledHeight l t) := fun t t' e => by
  obtain ⟨es, eh⟩ := Prod.ext_iff.1 e
  refine injOn_legProfile (Prod.ext es ?_)
  have hh : (1 - l) * (legHeight t - 1) = (1 - l) * (legHeight t' - 1) := by
    simpa [pulledHeight] using eh
  linarith [mul_left_cancel₀ (show (1 - l) ≠ 0 by linarith [hl.2]) hh]

variable {σ : ℝ} {up : Fin m → ℝ} {Q : Fin m × Bool → ℝ → ℝ × ℝ}

namespace IsDrawing

variable (h : IsDrawing σ up Q)

include h

theorem bandShift_of_le {a : Fin m} {t : ℝ} (hz : pulledHeight (up a) t ≤ 1 / 2) :
    bandShift up Q a t = 0 := by
  unfold bandShift
  split_ifs <;> rw [h.outside _ _ (Or.inl hz), sub_self]

/-- A point of an arc above one half is the point of a leg. -/
theorem drawnArc_of_half_lt {a : Fin m} {t : ℝ} (hz : 1 / 2 < pulledHeight (up a) t) :
    ∃ b : Bool, (b = true ↔ 1 / 2 < t) ∧ drawnArc σ up Q a t =
      ((Q (a, b) (pulledHeight (up a) t)).1, (Q (a, b) (pulledHeight (up a) t)).2,
        pulledHeight (up a) t + 1) := by
  rcases legs_of_half_lt (h.pull a) hz with ht | ht
  · refine ⟨false, by simp; linarith, ?_⟩
    rw [drawnArc, bandShift, if_pos (show t < 1 / 2 by linarith)]
    simp [footPlace, legShift_of_le ht, legDepth_left _ ht]
  · refine ⟨true, by simp; linarith, ?_⟩
    rw [drawnArc, bandShift, if_neg (show ¬ t < 1 / 2 by linarith)]
    simp [footPlace, legShift_of_ge (show 5 / 8 ≤ t by linarith),
      legDepth_right _ (show 5 / 8 ≤ t by linarith)]
    ring

theorem contDiff_drawnArc (a : Fin m) : ContDiff ℝ ∞ (drawnArc σ up Q a) := by
  have hp : ContDiff ℝ ∞ (pulledHeight (up a)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_legHeight.sub contDiff_const))
  have hQ : ∀ b, ContDiff ℝ ∞ fun t => Q (a, b) (pulledHeight (up a) t) - (footPlace (a, b), 0) :=
    fun b => ((h.contDiff _).comp hp).sub contDiff_const
  have hb : ContDiff ℝ ∞ (bandShift up Q a) := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · exact (hQ false).contDiffAt.congr_of_eventuallyEq
        ((eventually_lt_nhds ht).mono fun s hs => by simp only [bandShift, if_pos hs])
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hp.continuous.continuousAt.eventually_lt continuousAt_const
        (show pulledHeight (up a) (1 / 2) < 1 / 2 by
          unfold pulledHeight
          nlinarith [legHeight_half_le.1, (h.pull a).1, (h.pull a).2])] with s hs
      exact h.bandShift_of_le hs.le
    · exact (hQ true).contDiffAt.congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun s hs => by
          simp only [bandShift, if_neg (not_lt.2 hs.le)])
  unfold drawnArc legDepth
  fun_prop

/-- The projection of an arc to the plane of the feet is an immersion. -/
theorem deriv_drawnArc (a : Fin m) (t : ℝ) :
    (deriv (drawnArc σ up Q a) t).1 ≠ 0 ∨ (deriv (drawnArc σ up Q a) t).2.2 ≠ 0 := by
  have hd := ((h.contDiff_drawnArc a).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun t => (drawnArc σ up Q a t).2.2)
      (deriv (drawnArc σ up Q a) t).2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd)
  have h1 : HasDerivAt (fun t => (drawnArc σ up Q a t).1) (deriv (drawnArc σ up Q a) t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  have hz : HasDerivAt (fun t => (drawnArc σ up Q a t).2.2)
      ((1 - up a) * deriv legHeight t) t :=
    ((((contDiff_legHeight.differentiable (by simp) t).hasDerivAt.sub_const 1).const_mul _
      ).const_add 1).add_const 1
  by_cases ht : t = 1 / 2
  · subst ht
    refine Or.inl ?_
    have hx : HasDerivAt (fun t => (drawnArc σ up Q a t).1) 4 (1 / 2) := by
      refine (hasDerivAt_legShift_half.const_add ((a : ℝ) + 3 / 4)).congr_of_eventuallyEq ?_
      filter_upwards [(contDiff_legHeight.continuous.continuousAt.eventually_lt continuousAt_const
        (show legHeight (1 / 2) < 1 / 3 by linarith [legHeight_half_le.1]))] with s hs
      have := h.bandShift_of_le (a := a) (t := s) (by
        unfold pulledHeight
        nlinarith [(h.pull a).1, (h.pull a).2])
      simp [drawnArc, this]
    rw [h1.unique hx]
    norm_num
  · refine Or.inr ?_
    rw [h2.unique hz]
    exact mul_ne_zero (by linarith [(h.pull a).2]) fun e => ht (deriv_legHeight_eq_zero e)

theorem drawnArc_zero (a : Fin m) : drawnArc σ up Q a 0 = (footPlace (a, false), 0, 2) := by
  simp [drawnArc, bandShift, pulledHeight, legHeight_zero, footPlace, legShift_of_le,
    legDepth_left, h.outside _ 1 (Or.inr (by norm_num))]
  norm_num

theorem drawnArc_one (a : Fin m) : drawnArc σ up Q a 1 = (footPlace (a, true), 0, 2) := by
  simp [drawnArc, bandShift, pulledHeight, legHeight_one, footPlace,
    legShift_of_ge (show (5 : ℝ) / 8 ≤ 1 by norm_num),
    legDepth_right _ (show (5 : ℝ) / 8 ≤ 1 by norm_num),
    show ¬ (1 : ℝ) < 2⁻¹ by norm_num, h.outside _ 1 (Or.inr (by norm_num))]
  constructor
  · ring
  · norm_num

theorem drawnArc_mem (a : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    drawnArc σ up Q a t ∈ TangleB.openBox ((m : ℝ) + 1) 2 := by
  have hlo := le_pulledHeight (h.pull a) t
  have hhi := pulledHeight_lt_one (h.pull a) ht
  rcases lt_or_ge (1 / 2) (pulledHeight (up a) t) with hz | hz
  · obtain ⟨b, -, e⟩ := h.drawnArc_of_half_lt hz
    obtain ⟨⟨k0, k1⟩, k2⟩ := h.mem (a, b) (pulledHeight (up a) t)
    rw [e]
    refine ⟨k0, k1, (abs_lt.1 k2).1, (abs_lt.1 k2).2, ?_, ?_⟩ <;> dsimp only <;> linarith
  · have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
    have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd := abs_lt.1 (abs_legDepth_lt ((a : ℝ) + 3 / 4) (Ioo_subset_Icc_self ht))
    obtain ⟨s0, s1⟩ := legShift_mem t
    simp only [drawnArc, h.bandShift_of_le hz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      nlinarith [h.scale.1, h.scale.2]

theorem drawnArc_injective (a a' : Fin m) (t t' : ℝ)
    (e : drawnArc σ up Q a t = drawnArc σ up Q a' t') : a = a' ∧ t = t' := by
  have ez : pulledHeight (up a) t = pulledHeight (up a') t' := by
    simpa [drawnArc] using congrArg (fun q => q.2.2) e
  rcases lt_or_ge (1 / 2) (pulledHeight (up a) t) with hz | hz
  · obtain ⟨b, hb, e1⟩ := h.drawnArc_of_half_lt hz
    obtain ⟨b', hb', e2⟩ := h.drawnArc_of_half_lt (a := a') (ez ▸ hz)
    rw [e1, e2, ← ez] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.inj _ _ _ (Prod.ext e.1 e.2.1))
    refine ⟨rfl, ?_⟩
    have hh : legHeight t = legHeight t' := by
      have hh : (1 - up a) * (legHeight t - 1) = (1 - up a) * (legHeight t' - 1) := by
        simpa [pulledHeight] using ez
      linarith [mul_left_cancel₀ (show (1 - up a) ≠ 0 by linarith [(h.pull a).2]) hh]
    cases b
    · simp only [Bool.false_eq_true, false_iff, not_lt] at hb hb'
      exact strictAntiOn_legHeight.injOn hb hb' hh
    · simp only [true_iff] at hb hb'
      exact strictMonoOn_legHeight.injOn hb.le hb'.le hh
  · have e' : (a : ℝ) + 3 / 4 + legShift t = (a' : ℝ) + 3 / 4 + legShift t' := by
      simpa [drawnArc, h.bandShift_of_le hz, h.bandShift_of_le (a := a') (ez ▸ hz)]
        using congrArg Prod.fst e
    obtain ⟨s0, s1⟩ := legShift_mem t
    obtain ⟨s0', s1'⟩ := legShift_mem t'
    obtain rfl : a = a' := Fin.ext (by
      have k1 : ((a : ℕ) : ℝ) < (a' : ℕ) + 1 := by linarith
      have k2 : ((a' : ℕ) : ℝ) < (a : ℕ) + 1 := by linarith
      norm_cast at k1 k2
      omega)
    exact ⟨rfl, injective_legShift_pulledHeight (h.pull a) (Prod.ext (by linarith) ez)⟩

omit h

/-- The drawing as a tangle with the blackboard framing. -/
def tangle (h : IsDrawing σ up Q) : FramedTangleB (m + 0) 0 where
  width := (m : ℝ) + 1
  height := 2
  width_pos := by positivity
  height_pos := two_pos
  arc := drawnArc σ up Q
  circle := fun j => j.elim0
  arc_contDiff := h.contDiff_drawnArc
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero a t _ e := by
    rcases h.deriv_drawnArc a t with h' | h' <;> exact h' (by rw [e]; rfl)
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective a a' t _ t' _ e := h.drawnArc_injective a a' t t' e
  circle_injective := fun j => j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox a _ ht := h.drawnArc_mem a ht
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem a := by
    rw [h.drawnArc_zero]
    obtain ⟨⟨k0, k1⟩, -⟩ := h.mem (a, false) 1
    rw [h.outside _ 1 (Or.inr (by norm_num))] at k0 k1
    exact ⟨k0, k1, rfl, Or.inr rfl⟩
  arc_one_mem a := by
    rw [h.drawnArc_one]
    obtain ⟨⟨k0, k1⟩, -⟩ := h.mem (a, true) 1
    rw [h.outside _ 1 (Or.inr (by norm_num))] at k0 k1
    exact ⟨k0, k1, rfl, Or.inr rfl⟩
  arcFrame _ _ := (0, -1, 0)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent a t _ c e := by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun q => q.2.1) e
    have e3 := congrArg (fun q => q.2.2) e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
    have hc : c ≠ 0 := fun hc => by rw [hc, zero_mul] at e2; norm_num at e2
    rcases h.deriv_drawnArc a t with h' | h'
    · exact h' ((mul_eq_zero.1 e1.symm).resolve_left hc)
    · exact h' ((mul_eq_zero.1 e3.symm).resolve_left hc)
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

theorem isBlackboard_tangle (h : IsDrawing σ up Q) : h.tangle.IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

theorem hasStandardEnds_tangle (h : IsDrawing σ up Q) :
    HasStandardEnds (g := m) (f := 0) h.tangle := by
  rintro (a | a) b
  · have hend : endPoint (g := m) (f := 0) (.inl a) b 0 =
        facePoint true (pairPoint m a b) 0 := by simp [endPoint, ArcIndex.endX, ArcIndex.rightEnd,
          ArcIndex.isTop]
    have hp : pairPoint m a b ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_pairPoint_le a b)
    have he : h.tangle.endPoint (finSumFinEquiv (Sum.inl a : Fin m ⊕ Fin 0), b) =
        (footPlace (a, b), 0, 2) := by
      cases b
      · exact h.drawnArc_zero a
      · exact h.drawnArc_one a
    rw [hend, coe_facePoint true hp ⟨by norm_num, by norm_num⟩, he]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    ext j
    fin_cases j <;> simp [boxToCube, tangle, footPlace, pairPoint, faceHeight]
    · cases b <;> simp <;> field_simp <;> ring
    · norm_num
  · exact a.elim0

end IsDrawing

/-- **Paths of drawings are isotopies with free ends.** -/
theorem freeEndIsotopic_drawing (σ : ℝ → ℝ) (up : ℝ → Fin m → ℝ)
    (Q : ℝ → Fin m × Bool → ℝ → ℝ × ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hup : ∀ a, ContDiff ℝ ∞ fun s => up s a)
    (hQ : ∀ e, ContDiff ℝ ∞ fun q : ℝ × ℝ => Q q.1 e q.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsDrawing (σ s) (up s) (Q s))
    (h0 : IsDrawing (σ 0) (up 0) (Q 0)) (h1 : IsDrawing (σ 1) (up 1) (Q 1)) :
    h0.tangle.FreeEndIsotopic h1.tangle := by
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨h0.tangle, FramedTangleB.IsRescaling.refl _, fun s => (h _ (hρ s)).tangle,
    ⟨⟨fun _ => rfl, fun _ => rfl, fun a => ?_, fun j => j.elim0⟩, fun _ => contDiff_const,
      fun j => j.elim0⟩, ?_, ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      drawnArc (σ (Real.smoothTransition p.1)) (up (Real.smoothTransition p.1))
        (Q (Real.smoothTransition p.1)) a p.2
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        pulledHeight (up (Real.smoothTransition p.1) a) p.2 :=
      contDiff_const.add ((contDiff_const.sub ((hup a).comp hr)).mul
        ((contDiff_legHeight.comp contDiff_snd).sub contDiff_const))
    have hside : ∀ b, ContDiff ℝ ∞ fun p : ℝ × ℝ => Q (Real.smoothTransition p.1) (a, b)
        (pulledHeight (up (Real.smoothTransition p.1) a) p.2) - (footPlace (a, b), 0) := fun b =>
      ((hQ (a, b)).comp (hr.prodMk hz)).sub contDiff_const
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandShift (up (Real.smoothTransition p.1))
        (Q (Real.smoothTransition p.1)) a p.2 := contDiff_iff_contDiffAt.2 fun p => by
      rcases lt_trichotomy p.2 (1 / 2) with ht | ht | ht
      · exact (hside false).contDiffAt.congr_of_eventuallyEq
          ((continuous_snd.continuousAt.eventually_lt continuousAt_const ht).mono fun q hq => by
            simp only [bandShift, if_pos hq])
      · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
        have hlt : pulledHeight (up (Real.smoothTransition p.1) a) p.2 < 1 / 2 := by
          rw [ht]
          unfold pulledHeight
          nlinarith [legHeight_half_le.1, ((h _ (hρ p.1)).pull a).1, ((h _ (hρ p.1)).pull a).2]
        filter_upwards [hz.continuous.continuousAt.eventually_lt continuousAt_const hlt]
          with q hq
        exact (h _ (hρ q.1)).bandShift_of_le hq.le
      · exact (hside true).contDiffAt.congr_of_eventuallyEq
          ((continuousAt_const.eventually_lt continuous_snd.continuousAt ht).mono fun q hq => by
            simp only [bandShift, if_neg (not_lt.2 (le_of_lt hq))])
    unfold drawnArc legDepth
    fun_prop
  · refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun a t _ => ?_) (fun j => j.elim0)
      (fun _ _ _ => rfl) (fun j => j.elim0)
    simp [IsDrawing.tangle, Real.smoothTransition.zero]
  · refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun a t _ => ?_) (fun j => j.elim0)
      (fun _ _ _ => rfl) (fun j => j.elim0)
    simp [IsDrawing.tangle, Real.smoothTransition.one]

end FiniteTypeFoundations.LineCap

end
