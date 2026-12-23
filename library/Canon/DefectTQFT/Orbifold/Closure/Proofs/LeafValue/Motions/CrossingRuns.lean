/-
The four legs of a crossing on their run.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingShape

/-!
# The legs of a crossing on a run

The legs of a triangle are given by the place across from the strand and a height on the level of
their run.  About the strand the height increases with the level of the crossing and is that level
where this is small; beyond the tips the strands have left the levels, and a side keeps one sense
in height up to the end of its window.  Then the sides are apart from the turns, and at each
height the corners keep their order.

## Main definitions

* `FurtherProofs.Orbifold.IsCrossingRun`: what is asked of places and heights.

## Main results

* `FurtherProofs.Orbifold.IsCrossingRun.side`: a side is beyond the turns off the room.
* `FurtherProofs.Orbifold.IsCrossingRun.left`: left corners are left of right ones.
* `FurtherProofs.Orbifold.IsCrossingRun.bent`: a bent leg is the farther one after its turn.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (abs_outward)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- **The places `U` and heights `Z` of the legs of a crossing on its run**, `win out` being the
times of a side at which they are compared. -/
structure IsCrossingRun (x : RegionIndex g) (K w tip : ℝ) (G R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (win : Bool → Set ℝ) (U Z : Fin 4 → ℝ → ℝ) : Prop where
  tip_le : tip ≤ 1
  slope : |staggerSlope x K| * (2 * w) ≤ 1 / 50
  /-- Up to the tip the place is that of the moved screen. -/
  across : ∀ j, ∀ t ∈ Icc 0 tip, U j t = crossingAcross x G R j t
  /-- About the strand the height increases with the level and is the level where this is small. -/
  height : ∃ ψ : ℝ → ℝ, ∃ D : Set ℝ, Icc (-(1 / 24)) (1 / 24) ⊆ D ∧ StrictMonoOn ψ D ∧
    (∀ s ∈ Icc (-(1 / 24) : ℝ) (1 / 24), ψ s = s) ∧
    ∀ j, ∀ t ∈ Icc 0 tip, |U j t| ≤ 2 * w → crossingLevel x G R K j t ∈ D ∧
      (|U j t| ≤ 3 / 2 * w → Z j t = ψ (crossingLevel x G R K j t))
  strand : ∀ j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (0 : ℝ) 1, |U j t| < w ∧
    (tip < t → (j = oldLeg x → 1 / 24 < Z j t) ∧ (j = freshLeg x → Z j t < -(1 / 24)))
  side_far : ∀ out, ∀ t ∈ Icc (0 : ℝ) 1, tip < t → 2 * w < |U (outLeg x out) t|
  side_window : ∀ out, ∀ t ∈ win out, t ∈ Icc (0 : ℝ) 1 ∧
    ContinuousOn (U (outLeg x out)) (Icc 0 t) ∧
    StrictMonoOn (fun s => -(outward out * Z (outLeg x out) s)) (Icc 0 t)
  side_start : ∀ out, |U (outLeg x out) 0| < w
  side_out : ∀ out, ∀ t ∈ Icc (0 : ℝ) 1,
    |U (outLeg x out) t| < w ∨ w ≤ outward out * U (outLeg x out) t

variable {x : RegionIndex g} {K w m lam tip : ℝ} {G R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {win : Bool → Set ℝ} {U Z : Fin 4 → ℝ → ℝ}

/-- The upper corners of the legs in the screen of the pole. -/
theorem outward_twistCorner (x : RegionIndex g) :
    (∀ out, outward (twistCorner x.isLeft (outLeg x out)).1 = -outward out) ∧
    (outward (twistCorner x.isLeft (oldLeg x)).1 =
      if regionAbove x = x.isLeft then 1 else -1) ∧
    outward (twistCorner x.isLeft (freshLeg x)).1 =
      if regionAbove x = x.isLeft then -1 else 1 := by
  refine ⟨fun out => ?_, ?_, ?_⟩
  · rw [(crossingLeg_eq x out).2.2]
    cases regionAbove x <;> cases x.isLeft <;> cases out <;>
      simp [twistCorner, DualModel.isUpper, outward]
  · rw [(crossingLeg_eq x false).1]
    cases regionAbove x <;> cases x.isLeft <;> simp [twistCorner, DualModel.isUpper, outward]
  · rw [(crossingLeg_eq x false).2.1]
    cases regionAbove x <;> cases x.isLeft <;> simp [twistCorner, DualModel.isUpper, outward]

/-- The level about the strand is small with the time of the screen. -/
theorem IsCrossingRun.abs_level_le (hR : IsCrossingRun x K w tip G R win U Z) {j : Fin 4} {t : ℝ}
    (ht : t ∈ Icc 0 tip) (hU : |U j t| ≤ 2 * w) (hV : |(crossingPath x G R j t).2.2| ≤ 1 / 48) :
    |crossingLevel x G R K j t| ≤ 1 / 24 := by
  rw [crossingLevel, ← hR.across j t ht]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left hU (abs_nonneg (staggerSlope x K))
  linarith [hR.slope]

/-- **A side off the room is beyond the turns**, and in its window always on its side. -/
theorem IsCrossingRun.side (hR : IsCrossingRun x K w tip G R win U Z)
    (h : IsCrossingShape x K w m lam G R) (hw : 0 < w) {out : Bool} {t : ℝ}
    (ht : t ∈ win out) :
    0 < -(outward out * Z (outLeg x out) t) ∧
      (w ≤ |U (outLeg x out) t| → m < -(outward out * Z (outLeg x out) t)) := by
  obtain ⟨ψ, D, hD, hψ, hψid, hZ⟩ := hR.height
  obtain ⟨ht01, hcont, hmono⟩ := hR.side_window out t ht
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, |U (outLeg x out) s| ≤ w → s ∈ Icc 0 tip ∧
      Z (outLeg x out) s = crossingLevel x G R K (outLeg x out) s ∧
      |crossingAcross x G R (outLeg x out) s| ≤ 2 * w := fun s hs hU => by
    have hst : s ∈ Icc 0 tip := ⟨hs.1, not_lt.1 fun hlt => by
      linarith [hR.side_far out s hs hlt]⟩
    have hU2 : |crossingAcross x G R (outLeg x out) s| ≤ 2 * w := by
      rw [← hR.across _ s hst]; linarith
    have hle := hR.abs_level_le hst (hU.trans (by linarith)) (h.side_level out s hs hU2).1.le
    refine ⟨hst, ?_, hU2⟩
    rw [(hZ _ s hst (hU.trans (by linarith))).2 (hU.trans (by linarith)),
      hψid _ (abs_le.1 hle)]
  have h0 : 0 < -(outward out * Z (outLeg x out) 0) := by
    obtain ⟨-, e, hU2⟩ := hnear 0 (left_mem_Icc.2 zero_le_one) (hR.side_start out).le
    have := (h.straight _ (isBent_out x out) 0 (left_mem_Icc.2 zero_le_one) hU2).1
    rw [(outward_twistCorner x).1 out] at this
    rw [e]
    linarith
  refine ⟨h0.trans_le (hmono.monotoneOn (left_mem_Icc.2 ht01.1) (right_mem_Icc.2 ht01.1) ht01.1),
    fun hwU => ?_⟩
  have hout : w ≤ outward out * U (outLeg x out) t :=
    (hR.side_out out t ht01).resolve_left hwU.not_gt
  have h00 : outward out * U (outLeg x out) 0 ≤ w := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_outward, one_mul]
    exact (hR.side_start out).le
  obtain ⟨t₁, ht₁, e₁⟩ := intermediate_value_Icc ht01.1
    (continuousOn_const (c := outward out) |>.mul hcont)
    (show w ∈ Icc _ _ from ⟨h00, hout⟩)
  have hU1 : |U (outLeg x out) t₁| = w := by
    have := congrArg abs e₁
    rwa [Pi.mul_apply, abs_mul, abs_outward, one_mul, abs_of_pos hw] at this
  obtain ⟨hst, e, hU2⟩ := hnear t₁ ⟨ht₁.1, ht₁.2.trans ht01.2⟩ hU1.le
  have hlev := (h.side_level out t₁ ⟨ht₁.1, ht₁.2.trans ht01.2⟩ hU2).2
    (by rw [← hR.across _ t₁ hst, hU1])
  calc m < -(outward out * Z (outLeg x out) t₁) := by rw [e]; exact hlev
    _ ≤ _ := hmono.monotoneOn ht₁ (right_mem_Icc.2 ht01.1) ht₁.2

/-- **The strands do not come back past the turns.** -/
theorem IsCrossingRun.strand_height (hR : IsCrossingRun x K w tip G R win U Z)
    (h : IsCrossingShape x K w m lam G R) (hw : 0 < w) (hm : 0 ≤ m) (hm' : m ≤ 1 / 24) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    -m < Z (oldLeg x) t ∧ Z (freshLeg x) t < m := by
  obtain ⟨ψ, D, hD, hψ, hψid, hZ⟩ := hR.height
  have key : ∀ j, j = oldLeg x ∨ j = freshLeg x → t ≤ tip → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (isBent (regionAbove x) x.isLeft j = false → outward (twistCorner x.isLeft j).1 = σ) →
      (isBent (regionAbove x) x.isLeft j = true → outward (twistCorner x.isLeft j).1 = -σ) →
      -m < σ * Z j t := fun j hj htt σ hσ hst hbt => by
    have hU2 : ∀ s ∈ Icc 0 tip, |crossingAcross x G R j s| ≤ 2 * w := fun s hs => by
      rw [← hR.across j s hs]
      linarith [(hR.strand j hj s ⟨hs.1, hs.2.trans hR.tip_le⟩).1]
    have hUw : |U j t| ≤ 3 / 2 * w := by linarith [(hR.strand j hj t ht).1]
    obtain ⟨hmem, e⟩ := hZ j t ⟨ht.1, htt⟩ (by linarith [(hR.strand j hj t ht).1])
    have hS : -m < σ * crossingLevel x G R K j t := by
      cases hb : isBent (regionAbove x) x.isLeft j
      · have := (h.straight j hb t ht (hU2 t ⟨ht.1, htt⟩)).1
        rw [hst hb] at this
        linarith
      · obtain ⟨t₀, ht₀, -, hdown, -, hsm, -⟩ := h.bent j hb
        rcases le_or_gt t t₀ with hle | hgt
        · rcases hσ with rfl | rfl <;> linarith [abs_lt.1 (hsm t ⟨ht.1, hle⟩)]
        · have hd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (crossingLevel x G R K j) s :=
            fun s hs => (hasDerivAt_crossingLevel
              ((h.contDiffAt j s hs).differentiableAt (by simp)).hasDerivAt).2.differentiableAt
          have hmono : StrictMonoOn (fun s => σ * crossingLevel x G R K j s) (Icc t₀ t) :=
            strictMonoOn_of_deriv_pos (convex_Icc _ _)
              (fun s hs => ((hd s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht.2⟩).continuousAt.const_mul
                σ).continuousWithinAt) fun s hs => by
                rw [interior_Icc] at hs
                rw [deriv_const_mul _ (hd s ⟨ht₀.1.le.trans hs.1.le, hs.2.le.trans ht.2⟩)]
                have := hdown s ⟨hs.1, hs.2.le.trans ht.2⟩
                rw [hbt hb] at this
                linarith
          have h₁ := hmono (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt
          simp only at h₁
          rcases hσ with rfl | rfl <;> linarith [abs_lt.1 (hsm t₀ ⟨ht₀.1.le, le_rfl⟩)]
    rw [e hUw]
    have hmI : m ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := ⟨by linarith, hm'⟩
    have hmI' : -m ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := ⟨by linarith, by linarith⟩
    rcases hσ with rfl | rfl
    · have := hψ (hD hmI') hmem (by linarith)
      rw [hψid _ hmI'] at this
      linarith
    · have := hψ hmem (hD hmI) (by linarith)
      rw [hψid _ hmI] at this
      linarith
  constructor
  · rcases le_or_gt t tip with htt | htt
    · have := key _ (.inl rfl) htt 1 (.inl rfl) (fun hb => ?_) fun hb => ?_
      · linarith
      all_goals
        rw [isBent_old] at hb
        rw [(outward_twistCorner x).2.1]
        first
          | rw [bne_eq_false_iff_eq] at hb; rw [if_pos hb]
          | rw [bne_iff_ne] at hb; rw [if_neg hb]
    · linarith [((hR.strand _ (.inl rfl) t ht).2 htt).1 rfl]
  · rcases le_or_gt t tip with htt | htt
    · have := key _ (.inr rfl) htt (-1) (.inr rfl) (fun hb => ?_) fun hb => ?_
      · linarith
      all_goals
        rw [isBent_fresh] at hb
        rw [(outward_twistCorner x).2.2]
        first
          | rw [bne_eq_false_iff_eq] at hb; rw [if_pos hb]
          | rw [bne_iff_ne] at hb; rw [if_neg hb]; norm_num
    · linarith [((hR.strand _ (.inr rfl) t ht).2 htt).2 rfl]

/-- A point of a leg of the crossing that is compared: a side in its window or any strand point. -/
def IsCompared (x : RegionIndex g) (win : Bool → Set ℝ) (j : Fin 4) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ ∀ out, j = outLeg x out → t ∈ win out

/-- Two compared points of different legs at one height are near the strand with one level, or
they are the inner leg with the left side or the outer with the right one. -/
theorem IsCrossingRun.pair (hR : IsCrossingRun x K w tip G R win U Z)
    (h : IsCrossingShape x K w m lam G R) (hw : 0 < w) (hm : 0 ≤ m) (hm' : m ≤ 1 / 24)
    {j j' : Fin 4}
    {t t' : ℝ} (ht : IsCompared x win j t) (ht' : IsCompared x win j' t') (hne : j ≠ j')
    (e : Z j t = Z j' t') :
    (t ≤ tip ∧ t' ≤ tip ∧ |crossingAcross x G R j t| ≤ 2 * w ∧
        |crossingAcross x G R j' t'| ≤ 2 * w ∧
        crossingLevel x G R K j t = crossingLevel x G R K j' t') ∨
      (j = oldLeg x ∧ j' = outLeg x false ∧ U j' t' < U j t) ∨
      (j = freshLeg x ∧ j' = outLeg x true ∧ U j t < U j' t') ∨
      (j' = oldLeg x ∧ j = outLeg x false ∧ U j t < U j' t') ∨
      (j' = freshLeg x ∧ j = outLeg x true ∧ U j' t' < U j t) := by
  obtain ⟨ψ, D, hD, hψ, hψid, hZ⟩ := hR.height
  -- a side off the room against any other leg
  have far : ∀ {j j' : Fin 4} {t t' : ℝ}, IsCompared x win j t → IsCompared x win j' t' →
      j ≠ j' → Z j t = Z j' t' → ∀ out, j = outLeg x out → w ≤ |U j t| →
      (out = false ∧ j' = oldLeg x ∧ U j t < U j' t') ∨
        (out = true ∧ j' = freshLeg x ∧ U j' t' < U j t) := by
    intro j j' t t' ht ht' hne e out hj hwU
    subst hj
    have hfar := (hR.side h hw (ht.2 out rfl)).2 hwU
    have houtU := (hR.side_out out t ht.1).resolve_left hwU.not_gt
    rcases crossingLeg_cases x j' with rfl | rfl | rfl | rfl
    · have h₁ := (hR.strand_height h hw hm hm' ht'.1).1
      have h₂ := (abs_lt.1 (hR.strand _ (.inl rfl) t' ht'.1).1).1
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hfar houtU
      · exact .inl ⟨rfl, rfl, by linarith⟩
      · linarith
    · have h₁ := (hR.strand_height h hw hm hm' ht'.1).2
      have h₂ := (abs_lt.1 (hR.strand _ (.inr rfl) t' ht'.1).1).2
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hfar houtU
      · linarith
      · exact .inr ⟨rfl, rfl, by linarith⟩
    all_goals
      have h₁ := (hR.side h hw (ht'.2 _ rfl)).1
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hfar houtU h₁ <;>
        first | exact absurd rfl hne | linarith
  -- a point at most the room away up to the tip, or a strand beyond it
  have near : ∀ {j : Fin 4} {t : ℝ}, IsCompared x win j t →
      (∀ out, j = outLeg x out → |U j t| < w) →
      (t ≤ tip ∧ |crossingAcross x G R j t| ≤ 2 * w ∧ crossingLevel x G R K j t ∈ D ∧
        Z j t = ψ (crossingLevel x G R K j t) ∧ (∀ out, j = outLeg x out → |Z j t| ≤ 1 / 24)) ∨
      (tip < t ∧ (j = oldLeg x ∧ 1 / 24 < Z j t ∨ j = freshLeg x ∧ Z j t < -(1 / 24))) := by
    intro j t ht hside
    rcases le_or_gt t tip with htt | htt
    · have hUw : |U j t| < w := by
        rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
        exacts [(hR.strand _ (.inl rfl) t ht.1).1, (hR.strand _ (.inr rfl) t ht.1).1,
          hside _ rfl, hside _ rfl]
      obtain ⟨hmem, eZ⟩ := hZ j t ⟨ht.1.1, htt⟩ (by linarith)
      have hU2 : |crossingAcross x G R j t| ≤ 2 * w := by
        rw [← hR.across j t ⟨ht.1.1, htt⟩]; linarith
      refine .inl ⟨htt, hU2, hmem, eZ (by linarith), fun out hj => ?_⟩
      subst hj
      have hle := hR.abs_level_le ⟨ht.1.1, htt⟩ (show |U (outLeg x out) t| ≤ 2 * w by linarith)
        (h.side_level out t ht.1 hU2).1.le
      rwa [eZ (by linarith), hψid _ (abs_le.1 hle)]
    · refine .inr ⟨htt, ?_⟩
      rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
      · exact .inl ⟨rfl, ((hR.strand _ (.inl rfl) t ht.1).2 htt).1 rfl⟩
      · exact .inr ⟨rfl, ((hR.strand _ (.inr rfl) t ht.1).2 htt).2 rfl⟩
      · linarith [hR.side_far false t ht.1 htt, hside false rfl]
      · linarith [hR.side_far true t ht.1 htt, hside true rfl]
  by_cases h₁ : ∃ out, j = outLeg x out ∧ w ≤ |U j t|
  · obtain ⟨out, hj, hwU⟩ := h₁
    rcases far ht ht' hne e out hj hwU with ⟨rfl, h₂, h₃⟩ | ⟨rfl, h₂, h₃⟩
    · exact .inr (.inr (.inr (.inl ⟨h₂, hj, h₃⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h₂, hj, h₃⟩)))
  by_cases h₂ : ∃ out, j' = outLeg x out ∧ w ≤ |U j' t'|
  · obtain ⟨out, hj, hwU⟩ := h₂
    rcases far ht' ht hne.symm e.symm out hj hwU with ⟨rfl, h₃, h₄⟩ | ⟨rfl, h₃, h₄⟩
    · exact .inr (.inl ⟨h₃, hj, h₄⟩)
    · exact .inr (.inr (.inl ⟨h₃, hj, h₄⟩))
  push Not at h₁ h₂
  have bad : ∀ {j j' : Fin 4} {t t' : ℝ}, t' ∈ Icc (0 : ℝ) 1 → j ≠ j' →
      (∀ out, j' = outLeg x out → |Z j' t'| ≤ 1 / 24) →
      (j = oldLeg x ∧ 1 / 24 < Z j t ∨ j = freshLeg x ∧ Z j t < -(1 / 24)) →
      Z j t ≠ Z j' t' := by
    intro j j' t t' ht' hne hs hj e
    rcases crossingLeg_cases x j' with rfl | rfl | hj' | hj'
    · have := hR.strand_height h hw hm hm' ht'
      rcases hj with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> first | exact absurd rfl hne | linarith
    · have := hR.strand_height h hw hm hm' ht'
      rcases hj with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> first | exact absurd rfl hne | linarith
    · have := abs_le.1 (hs _ hj')
      rcases hj with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
    · have := abs_le.1 (hs _ hj')
      rcases hj with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
  rcases near ht h₁ with ⟨a₁, a₂, a₃, a₄, a₅⟩ | ⟨a₁, a₂⟩ <;>
    rcases near ht' h₂ with ⟨b₁, b₂, b₃, b₄, b₅⟩ | ⟨b₁, b₂⟩
  · exact .inl ⟨a₁, b₁, a₂, b₂, hψ.injOn a₃ b₃ (by rw [← a₄, e, b₄])⟩
  · exact absurd e.symm (bad ht.1 hne.symm a₅ b₂)
  · exact absurd e (bad ht'.1 hne b₅ a₂)
  · exfalso
    rcases a₂ with ⟨hj, ha⟩ | ⟨hj, ha⟩ <;> rcases b₂ with ⟨hj', hb⟩ | ⟨hj', hb⟩ <;>
      first | exact hne (hj.trans hj'.symm) | linarith

/-- **Left corners are left of right ones** at one height. -/
theorem IsCrossingRun.left (hR : IsCrossingRun x K w tip G R win U Z)
    (h : IsCrossingShape x K w m lam G R) (hw : 0 < w) (hm : 0 ≤ m) (hm' : m ≤ 1 / 24)
    {j j' : Fin 4}
    {t t' : ℝ} (hj : FieldTheoryResults.Orbifold.isRight j = false)
    (hj' : FieldTheoryResults.Orbifold.isRight j' = true) (ht : IsCompared x win j t)
    (ht' : IsCompared x win j' t') (e : Z j t = Z j' t') : U j t < U j' t' := by
  rcases hR.pair h hw hm hm' ht ht' (fun hjj => by rw [hjj, hj'] at hj; exact Bool.noConfusion hj) e
    with ⟨a, b, hU, hU', eS⟩ | ⟨rfl, -⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨rfl, -⟩
  · rw [hR.across j t ⟨ht.1.1, a⟩, hR.across j' t' ⟨ht'.1.1, b⟩]
    exact h.left j j' hj hj' t ht.1 t' ht'.1 hU hU' eS
  · rw [isRight_old] at hj; exact Bool.noConfusion hj
  · exact h'
  · exact h'
  · rw [isRight_fresh] at hj'; exact Bool.noConfusion hj'

/-- **A bent leg turns under the bound of the turns, keeps clear of the coupon and is the farther
one after its turn.** -/
theorem IsCrossingRun.bent (hR : IsCrossingRun x K w tip G R win U Z)
    (h : IsCrossingShape x K w m lam G R) (hw : 0 < w) (hm : 0 ≤ m) (hm' : m ≤ 1 / 24)
    (hlam : lam / 20 ≤ 1 / 24) {j : Fin 4}
    (hj : isBent (regionAbove x) x.isLeft j = true) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 tip)
    (hsmall : ∀ t ∈ Icc 0 t₀, |crossingLevel x G R K j t| < m)
    (hclear : ∀ t ∈ Ioc (0 : ℝ) 1, |crossingLevel x G R K j t| ≤ lam / 20 →
      9 / 20 * lam * |raySlope x| <
        outward (FieldTheoryResults.Orbifold.isRight j) * crossingAcross x G R j t)
    (hfar : ∀ j', FieldTheoryResults.Orbifold.isRight j' = FieldTheoryResults.Orbifold.isRight j → ∀ t ∈ Ioc t₀ 1,
      ∀ t' ∈ Icc 0 (if j' = j then t₀ else 1), |crossingAcross x G R j' t'| ≤ 2 * w →
        crossingLevel x G R K j' t' = crossingLevel x G R K j t →
          outward (FieldTheoryResults.Orbifold.isRight j) * crossingAcross x G R j' t' <
            outward (FieldTheoryResults.Orbifold.isRight j) * crossingAcross x G R j t) :
    (∀ t ∈ Icc 0 t₀, Z j t = crossingLevel x G R K j t ∧ |Z j t| < m) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, |Z j t| ≤ lam / 20 →
      9 / 20 * lam * |raySlope x| < outward (FieldTheoryResults.Orbifold.isRight j) * U j t) ∧
    ∀ j', FieldTheoryResults.Orbifold.isRight j' = FieldTheoryResults.Orbifold.isRight j → ∀ t ∈ Ioc t₀ 1,
      ∀ t' ∈ Icc 0 (if j' = j then t₀ else 1), IsCompared x win j' t' → Z j' t' = Z j t →
        outward (FieldTheoryResults.Orbifold.isRight j) * U j' t' <
          outward (FieldTheoryResults.Orbifold.isRight j) * U j t := by
  obtain ⟨ψ, D, hD, hψ, hψid, hZ⟩ := hR.height
  have hj0 : j = oldLeg x ∨ j = freshLeg x := by
    rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, absurd (isBent_out x false ▸ hj) Bool.noConfusion,
      absurd (isBent_out x true ▸ hj) Bool.noConfusion]
  have hin : ∀ t ∈ Icc 0 tip, |crossingAcross x G R j t| ≤ 2 * w ∧
      crossingLevel x G R K j t ∈ D ∧ Z j t = ψ (crossingLevel x G R K j t) := fun t ht => by
    have hUw := (hR.strand j hj0 t ⟨ht.1, ht.2.trans hR.tip_le⟩).1
    obtain ⟨a, b⟩ := hZ j t ht (by linarith)
    exact ⟨by rw [← hR.across j t ht]; linarith, a, b (by linarith)⟩
  have hbef : ∀ t ∈ Icc 0 t₀, Z j t = crossingLevel x G R K j t ∧ |Z j t| < m := fun t ht => by
    obtain ⟨-, -, b⟩ := hin t ⟨ht.1, ht.2.trans ht₀.2⟩
    have hs := hsmall t ht
    rw [hψid _ (abs_le.1 (hs.le.trans hm'))] at b
    exact ⟨b, by rwa [b]⟩
  have hjC : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → IsCompared x win j t := fun {t} ht => ⟨ht, fun out ho => by
    rcases hj0 with rfl | rfl
    · exact absurd (congrArg (isBent (regionAbove x) x.isLeft) ho ▸ hj)
        (by rw [isBent_out]; exact Bool.noConfusion)
    · exact absurd (congrArg (isBent (regionAbove x) x.isLeft) ho ▸ hj)
        (by rw [isBent_out]; exact Bool.noConfusion)⟩
  refine ⟨hbef, fun t ht hle => ?_, fun j' hj' t ht t' ht' hC e => ?_⟩
  · have htt : t ≤ tip := not_lt.1 fun hlt => by
      obtain ⟨-, h'⟩ := hR.strand j hj0 t (Ioc_subset_Icc_self ht)
      rcases hj0 with rfl | rfl
      · linarith [(h' hlt).1 rfl, (abs_le.1 hle).2]
      · linarith [(h' hlt).2 rfl, (abs_le.1 hle).1]
    obtain ⟨-, a, b⟩ := hin t ⟨ht.1.le, htt⟩
    have hz : Z j t ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := abs_le.1 (hle.trans hlam)
    have hs : Z j t = crossingLevel x G R K j t :=
      hψ.injOn (hD hz) a (by rw [hψid _ hz, b])
    rw [hR.across j t ⟨ht.1.le, htt⟩]
    exact hclear t ht (by rwa [← hs])
  · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans ht.1.le, ht.2⟩
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at ht'
      have htt : t ≤ tip := not_lt.1 fun hlt => by
        obtain ⟨-, h'⟩ := hR.strand j' hj0 t htI
        have hb := abs_lt.1 (hbef t' ht').2
        rcases hj0 with rfl | rfl
        · linarith [(h' hlt).1 rfl]
        · linarith [(h' hlt).2 rfl]
      have ht'tip : t' ∈ Icc 0 tip := ⟨ht'.1, ht'.2.trans ht₀.2⟩
      obtain ⟨-, a, b⟩ := hin t ⟨htI.1, htt⟩
      obtain ⟨aU, a', b'⟩ := hin t' ht'tip
      rw [hR.across _ t' ht'tip, hR.across _ t ⟨htI.1, htt⟩]
      exact hfar j' rfl t ht t' (by rwa [if_pos rfl]) aU (hψ.injOn a' a (by rw [← b', e, b]))
    rcases hR.pair h hw hm hm' hC (hjC htI) hjj e
      with ⟨a, b, hU, hU', eS⟩ | ⟨-, hb, -⟩ | ⟨-, hb, -⟩ | ⟨rfl, -, h'⟩ | ⟨rfl, -, h'⟩
    · rw [hR.across j' t' ⟨hC.1.1, a⟩, hR.across j t ⟨htI.1, b⟩]
      exact hfar j' hj' t ht t' ht' hU eS
    · exact absurd (hb ▸ hj) (by rw [isBent_out]; exact Bool.noConfusion)
    · exact absurd (hb ▸ hj) (by rw [isBent_out]; exact Bool.noConfusion)
    · rw [isRight_old]
      simpa [outward] using h'
    · rw [isRight_fresh]
      simpa [outward] using h'

end FurtherProofs.Orbifold

end
