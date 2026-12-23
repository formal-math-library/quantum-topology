import Canon.CobordismProgram.Wall.Proofs.Planar.Generic
import Canon.CobordismProgram.Wall.Proofs.Planar.TimeShear
import Mathlib.Topology.PartitionOfUnity

/-!
# Planar walls cost nothing

A good surface with a wall whose members all have flattening functions deforms by one shear of
the first time, a combination of these functions by a partition of unity in the parameters, to
one with a planar wall: the condition is convex in the function.  With good frames and generic
position, the framed surfaces with a planar wall include locally in all framed surfaces with a
wall.

## Main results

* `CobordismProgram.Walls.Planar.exists_flatteningWindow`: the shear near one parameter.
* `CobordismProgram.Walls.Planar.exists_planarDeformation`: the deformation.
* `CobordismProgram.Walls.Planar.isLocal_planarSide`: planar walls cost nothing.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.value Opens.fieldBord)
open CobordismProgram.Excision (IsAdmissible sideSub IsTrimAdmissible)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow
open CobordismLow.DimensionTwo.Framed (Coords)
open CobordismLow.DimensionTwo.Shear (Slot slot slotDeriv timeShift move change IsWindow)
open CobordismLow.Generic (IsChartBound Move atParam)
open CobordismLow.Tower (Deformation Scale trimGrid halfScale)
open CobordismLow.DimensionOne (pullField)

variable {N m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k b}

/-- Tangent vectors of a family keep to its coordinates. -/
theorem levelVector_eq_zero_of_le (hN : IsChartBound σ.family N) (p : σ.family.total) {j : ℕ}
    (hj : N ≤ j) : (levelVector (frame σ p)).1 j = 0 := by
  have hmem : ∀ i, (frame σ p i).1 j = 0 := fun i ↦ by
    have h : frame σ p i ∈ verticalTangent σ.family.total p.1 :=
      ((σ.str : TangentField _ σ.family.total).isAdmissible p).2 i
    obtain ⟨q, hq⟩ := exists_inclPoint (hN.zero p.1 p.2)
    rw [← hq, verticalTangent_inclPoint hN.zero] at h
    obtain ⟨y, -, he⟩ := h
    rw [show frame σ p i = inclLinear 2 N y from he.symm]
    simp [inclLinear, hj.not_gt]
  simp [levelVector, hmem]

/-- The change of the determinant by a function of the slot. -/
def slotShift (H : Slot N → ℝ) (p : σ.family.total) : ℝ :=
  fderiv ℝ H (slot 1 (projLinear 2 (N + 1) p.1.1))
    (slotDeriv 1 (projLinear 2 (N + 1) p.1.1) (projLinear 2 (N + 1) (levelVector (frame σ p))))

/-- **The shear near one parameter.** -/
theorem exists_flatteningWindow (hN : IsChartBound σ.family N) (s₀ : TopologicalSimplex b.len)
    (hflat : IsFlattenable (atParam σ s₀)) :
    ∃ (H : Slot N → ℝ) (K : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len))
      (O : Set (TopologicalSimplex b.len)), (ContDiff ℝ ∞ H ∧ HasCompactSupport H) ∧
      (IsCompact K ∧ K ⊆ timeGap σ.family.intervals) ∧ IsOpen O ∧ s₀ ∈ O ∧
      IsWindow σ.family K O H ∧
      ∀ p ∈ wallWindow σ, p.1.2 ∈ O → 0 < timesDet (frame σ p) + slotShift H p := by
  obtain ⟨M, g, hg, hgp⟩ := hflat
  replace hgp := (forall_isFlatteningAt_atParam σ g s₀).1 hgp
  let T : (Slot N × TopologicalSimplex b.len) × ℝ → (Fin 2 → ℝ) × TopologicalSimplex b.len :=
    fun z ↦ ((slotBack N M z.1.1).2 + Pi.single 0 (z.2 * g (slotBack N M z.1.1)), z.1.2)
  have hT : ∀ z : (Slot N × TopologicalSimplex b.len) × ℝ,
      0 < Real.cos (z.1.1.1 (Fin.last N)) → ContinuousAt T z := fun z hz ↦ by
    have h : ContinuousAt (fun z : (Slot N × TopologicalSimplex b.len) × ℝ ↦
        slotBack N M z.1.1) z :=
      ContinuousAt.comp' (contDiffAt_slotBack hz.ne').continuousAt
        (continuous_fst.comp continuous_fst).continuousAt
    exact (h.snd.add ((continuous_single 0).continuousAt.comp' (continuousAt_snd.mul
      (hg.continuous.continuousAt.comp' h)))).prodMk
        (continuous_snd.comp continuous_fst).continuousAt
  let V : Set (Slot N × TopologicalSimplex b.len) := {z | 0 < Real.cos (z.1.1 (Fin.last N)) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, T (z, θ) ∈ timeGap σ.family.intervals}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun z hz ↦ Filter.inter_mem
    ((isOpen_lt continuous_const (Real.continuous_cos.comp
      ((continuous_apply _).comp (continuous_fst.comp continuous_fst)))).mem_nhds hz.1)
    (isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦
      (hT (z, θ) hz.1).preimage_mem_nhds ((isOpen_timeGap _).mem_nhds (hz.2 θ hθ)))
  have hslotc : Continuous fun p : σ.family.total ↦
      (slot 1 (projLinear 2 (N + 1) p.1.1) : Slot N) :=
    (DimensionTwo.Shear.contDiff_slot.continuous.comp
      (continuous_const.prodMk continuous_id)).comp
        ((projLinear 2 (N + 1)).continuous.comp continuous_subtype_val.fst)
  -- the slot gives back the coordinates
  have hlast : ∀ p : σ.family.total, (projLinear 2 (N + 1) p.1.1).1 (Fin.last N) = 0 := fun p ↦ by
    simpa [projLinear] using hN.zero p.1 p.2 N le_rfl
  have hincl : ∀ p : σ.family.total,
      inclLinear 2 (N + 1) (projLinear 2 (N + 1) p.1.1) = p.1.1 := fun p ↦
    by
      have h := inclPoint_projLinear (p := p.1) (N := N + 1)
        fun j hj ↦ hN.zero p.1 p.2 j (N.le_succ.trans hj)
      rw [inclPoint_eq] at h
      exact congrArg Prod.fst h
  have hback : ∀ p : σ.family.total,
      slotBack N M (slot 1 (projLinear 2 (N + 1) p.1.1)) = projLinear 2 M p.1.1 := fun p ↦ by
    rw [slotBack_slot (hlast p), hincl]
  have hcos : ∀ p : σ.family.total,
      0 < Real.cos ((slot 1 (projLinear 2 (N + 1) p.1.1) : Slot N).1 (Fin.last N)) := fun p ↦ by
    simp [slot, projLinear, hN.zero p.1 p.2 N le_rfl, Real.cos_arctan_pos]
  -- nested neighbourhoods of the slots of the wall at the parameter
  let C : Set (Slot N) := (fun p : σ.family.total ↦ slot 1 (projLinear 2 (N + 1) p.1.1)) ''
    (wallWindow σ ∩ {p | p.1.2 = s₀})
  have hC : IsCompact C := ((isCompact_wallWindow σ).inter_right
    (isClosed_eq continuous_subtype_val.snd continuous_const)).image hslotc
  obtain ⟨U₀, W₀, hU₀, hW₀, hCU, hsW, hUV⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := s₀)) hV (by
      rintro ⟨_, s⟩ ⟨⟨p, ⟨hp, hps⟩, rfl⟩, rfl : s = s₀⟩
      refine ⟨hcos p, fun θ hθ ↦ ?_⟩
      have h := (hgp p hp hps).2 θ hθ
      subst hps
      change ((slotBack N M (slot 1 (projLinear 2 (N + 1) p.1.1))).2 + Pi.single 0
        (θ * g (slotBack N M (slot 1 (projLinear 2 (N + 1) p.1.1)))), p.1.2) ∈ _
      rw [hback]
      exact h)
  have hs₀ : s₀ ∈ W₀ := hsW rfl
  obtain ⟨U₁, hU₁, hCU₁, hU₁U, hU₁c⟩ := exists_open_between_and_isCompact_closure hC hU₀ hCU
  obtain ⟨U, hU, hCU', hUU, -⟩ := exists_open_between_and_isCompact_closure hC hU₁ hCU₁
  obtain ⟨χ, hχ, hχ0, hχ1, hχI⟩ := CobordismLow.exists_smooth_separating hU₁.isClosed_compl
    (isClosed_closure (s := U))
    (disjoint_right.2 fun y hy hy' ↦ hy' (hUU hy))
  have hsupp : tsupport χ ⊆ U₀ := by
    refine subset_trans (closure_minimal (fun y hy ↦ subset_closure ?_) isClosed_closure) hU₁U
    by_contra h
    exact hy (hχ0 h)
  have hcompact : IsCompact (tsupport χ) := by
    refine hU₁c.of_isClosed_subset (isClosed_tsupport χ) (closure_minimal (fun y hy ↦ ?_)
      isClosed_closure)
    by_contra h
    exact hy (hχ0 fun h' ↦ h (subset_closure h'))
  obtain ⟨r, hr, hrW⟩ := (Metric.nhds_basis_closedBall.mem_iff).1 (hW₀.mem_nhds hs₀)
  have : CompactSpace (TopologicalSimplex b.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (b.len + 1)))
  let D : Set ((Slot N × TopologicalSimplex b.len) × ℝ) :=
    (tsupport χ ×ˢ Metric.closedBall s₀ r) ×ˢ Icc (0 : ℝ) 1
  have hDV : ∀ z ∈ D, z.1 ∈ V := fun z hz ↦ hUV ⟨hsupp hz.1.1, hrW hz.1.2⟩
  let H : Slot N → ℝ := fun y ↦ χ y * g (slotBack N M y)
  have hH : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport χ
    · have hyV := hUV (show (y, s₀) ∈ U₀ ×ˢ W₀ from ⟨hsupp hy, hs₀⟩)
      exact hχ.contDiffAt.mul (hg.contDiffAt.comp y (contDiffAt_slotBack hyV.1.ne'))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [H, hz]
  -- over nearby parameters the slots of the wall lie where the function is the given one
  let O₂ : Set (TopologicalSimplex b.len) := {s | ∀ p ∈ wallWindow σ, p.1.2 = s →
    slot 1 (projLinear 2 (N + 1) p.1.1) ∈ U ∧ IsFlatteningAt g p}
  have hO₂ : IsOpen O₂ := by
    convert (((isCompact_wallWindow σ).inter_right ((hU.preimage hslotc).inter
      (isOpen_setOf_isFlatteningAt hg)).isClosed_compl).image
        continuous_subtype_val.snd).isClosed.isOpen_compl using 1
    refine Set.ext fun t ↦ ⟨fun h ⟨p, hp, hpt⟩ ↦ hp.2 (h p hp.1 hpt), fun h p hp hpt ↦ ?_⟩
    exact by_contra fun hn ↦ h ⟨p, ⟨hp, hn⟩, hpt⟩
  refine ⟨H, T '' D, Metric.ball s₀ r ∩ O₂, ⟨hH, hcompact.of_isClosed_subset
    (isClosed_tsupport H) (closure_mono (Function.support_mul_subset_left _ _))⟩,
    ⟨((hcompact.prod Metric.isClosed_closedBall.isCompact).prod
      isCompact_Icc).image_of_continuousOn
      fun z hz ↦ (hT z (hDV z hz).1).continuousWithinAt,
      image_subset_iff.2 fun z hz ↦ (hDV z hz).2 z.2 hz.2⟩,
    Metric.isOpen_ball.inter hO₂,
    ⟨Metric.mem_ball_self hr, fun p hp hps ↦
      ⟨hCU' ⟨p, ⟨hp, hps⟩, rfl⟩, hgp p hp hps⟩⟩, fun q hq hqO hmem θ hθ ↦ ?_,
    fun p hp hpO ↦ ?_⟩
  · let y : Slot N := slot 1 (projLinear 2 (N + 1) q.1)
    refine ⟨((y, q.2), θ * χ y), ⟨⟨closure_mono (Function.support_mul_subset_left _ _) hmem,
      Metric.ball_subset_closedBall hqO.1⟩, mul_nonneg hθ.1 (hχI y).1,
        mul_le_one₀ hθ.2 (hχI y).1 (hχI y).2⟩, ?_⟩
    have h2 : (slotBack N M y).2 = q.1.2 := by
      rw [show y = slot 1 (projLinear 2 (N + 1) (⟨q, hq⟩ : σ.family.total).1.1) from rfl, hback]
      rfl
    refine Prod.ext ?_ rfl
    change (slotBack N M y).2 + Pi.single 0 (θ * χ y * g (slotBack N M y)) =
      q.1.2 + (θ * (χ y * g (slotBack N M y))) • Pi.single 0 1
    rw [h2, mul_assoc]
    congr 1
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  · obtain ⟨hpU, hflat'⟩ := hpO.2 p hp rfl
    have heq : H =ᶠ[𝓝 (slot 1 (projLinear 2 (N + 1) p.1.1))] g ∘ slotBack N M := by
      filter_upwards [hU.mem_nhds hpU] with z hz
      simp [H, show χ z = 1 from hχ1 (subset_closure hz)]
    have hvlast : (projLinear 2 (N + 1) (levelVector (frame σ p))).1 (Fin.last N) = 0 := by
      simpa [projLinear] using levelVector_eq_zero_of_le hN p le_rfl
    have hvincl : inclLinear 2 (N + 1) (projLinear 2 (N + 1) (levelVector (frame σ p))) =
        levelVector (frame σ p) := by
      have h := inclPoint_projLinear (p := (levelVector (frame σ p), p.1.2)) (N := N + 1)
        fun j hj ↦ levelVector_eq_zero_of_le hN p (N.le_succ.trans hj)
      rw [inclPoint_eq] at h
      exact congrArg Prod.fst h
    rw [slotShift, fderiv_slotShift hH hg (hlast p) hvlast heq, hincl, hvincl]
    exact hflat'.1

section Moved

variable {ι : Type} [Fintype ι] {H : ι → Slot N → ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i))
  (hHs : ∀ i, HasCompactSupport (H i))
  (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (α : C(TopologicalSimplex a.len, ℝ))
  (hα : ∀ p, |α p| ≤ 1) (w : C(TopologicalSimplex a.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
  (hfit : (move hH hHs α hα w hw).Fits (DimensionOne.pullFamily u σ.family))
  (hfix : ∀ q ∈ (DimensionOne.pullFamily u σ.family).total, ∀ j,
    (((move hH hHs α hα w hw).apply q).1.2 0 ∈
        Icc ((σ.family.intervals 0).lo j (u q.2)) ((σ.family.intervals 0).hi j (u q.2))) →
      ((move hH hHs α hα w hw).apply q).1.2 = q.1.2)

include hfix in
/-- A point of a sheared family comes from a point with the same last time and, along the wall,
the same wall data; the determinant of the times changes by the shift. -/
theorem exists_oldPoint (hN : N ≠ 0) (p : (Move.moveField (pullField u σ) hfit).family.total) :
    ∃ q : σ.family.total, q.1.2 = u p.1.2 ∧ q.1.1.1 0 = p.1.1.1 0 ∧ q.1.1.2 1 = p.1.1.2 1 ∧
      (∀ j, p.1.1.2 0 ∈ Icc ((σ.family.intervals 0).lo j q.1.2)
        ((σ.family.intervals 0).hi j q.1.2) → q.1.1.2 = p.1.1.2) ∧
      (∀ i, (frame (Move.moveField (pullField u σ) hfit) p i).1 0 = (frame σ q i).1 0 ∧
        (frame (Move.moveField (pullField u σ) hfit) p i).2 1 = (frame σ q i).2 1) ∧
      timesDet (frame (Move.moveField (pullField u σ) hfit) p) = timesDet (frame σ q) +
        timeShift H (α p.1.2) (w p.1.2) (projLinear 2 (N + 1) q.1.1)
          (projLinear 2 (N + 1) (levelVector (frame σ q))) := by
  let q₀ := hfit.oldPoint p
  have hold : (move hH hHs α hα w hw).apply q₀.1 = p.1 :=
    (move hH hHs α hα w hw).homeo.apply_symm_apply p.1
  let q : σ.family.total := DimensionOne.pullPoint u σ.family q₀
  obtain ⟨hfst, hsnd⟩ := apply_timeShear_of_ne hH hHs α hα w hw q₀.1
  have hpar : q₀.1.2 = p.1.2 :=
    show ((move hH hHs α hα w hw).apply q₀.1).2 = p.1.2 from congrArg Prod.snd hold
  let T := timeShift H (α p.1.2) (w p.1.2) (projLinear 2 (N + 1) q.1.1)
  have hf : ∀ i, frame (Move.moveField (pullField u σ) hfit) p i =
      (move hH hHs α hα w hw).tangentMap q₀.1 (frame σ q i) := fun i ↦ rfl
  have htan := fun i ↦ tangentMap_timeShear hH hHs α hα w hw q₀.1 (frame σ q i)
  refine ⟨q, congrArg u hpar, ?_, ?_, fun j hj ↦ ?_,
    fun i ↦ ⟨(hf i).symm ▸ (htan i).1 0 hN.symm, (hf i).symm ▸ (htan i).2.1⟩, ?_⟩
  · rw [← hold]
    exact (hfst 0 hN.symm).symm
  · rw [← hold]
    exact hsnd.symm
  · have h := hfix q₀.1 q₀.2 j (by rw [hold]; exact hj)
    rw [hold] at h
    exact h.symm
  · have h0 : ∀ i, (frame (Move.moveField (pullField u σ) hfit) p i).2 0 = (frame σ q i).2 0 +
        T (projLinear 2 (N + 1) (frame σ q i)) := fun i ↦ by
      rw [hf]
      simp only [T, ← hpar]
      exact (htan i).2.2
    have h1 : ∀ i, (frame (Move.moveField (pullField u σ) hfit) p i).2 1 = (frame σ q i).2 1 :=
      fun i ↦ (hf i).symm ▸ (htan i).2.1
    change _ = _ + T (projLinear 2 (N + 1) (levelVector (frame σ q)))
    simp only [levelVector, map_sub, map_smul, smul_eq_mul]
    unfold timesDet
    rw [h0, h0, h1, h1]
    ring

include hfix in
/-- A sheared good surface is good. -/
theorem isAdmissible_timeShear (hN : N ≠ 0) (hσ : IsAdmissible goodSide σ) :
    IsAdmissible goodSide (Move.moveField (pullField u σ) hfit) := by
  refine ⟨fun p ↦ ?_, fun i j p hp h0 ↦ ?_⟩
  · obtain ⟨q, -, hq0, -, -, hf, -⟩ := exists_oldPoint hH hHs u α hα w hw hfit hfix hN p
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h := (hσ.1 q).1 (hq0.trans h0)
      simp only [wallDiff, wallCoord] at h ⊢
      exact (hf 1).1 ▸ h
    · have h := (hσ.1 q).2 (hq0.trans h0)
      simpa only [IsGoodFrame, wallSlope, wallDiff, wallCoord,
        CobordismGeneral.Slices.lastTimes, show Fin.last 1 = 1 from rfl, (hf _).1, (hf _).2] using h
  · obtain ⟨q, hq2, hq0, hq1, hstill, hf, -⟩ :=
      exists_oldPoint hH hHs u α hα w hw hfit hfix hN p
    have hI : p.1.1.2 i ∈ Icc ((σ.family.intervals i).lo j q.1.2)
        ((σ.family.intervals i).hi j q.1.2) := by rw [hq2]; exact hp
    revert hI
    fin_cases i
    · intro hI
      exact absurd (hσ.2 0 j q (by rw [hstill j hI]; exact hI) (hq0.trans h0))
        (not_surjectsOntoWallTimesFrom_zero q)
    · intro hI
      refine (surjectsOntoWallTimesFrom_one_iff p).2 ?_
      have h := (surjectsOntoWallTimesFrom_one_iff q).1
        (hσ.2 1 j q (by rw [hq1]; exact hI) (hq0.trans h0))
      simpa only [wallSlope, wallDiff, wallCoord, CobordismGeneral.Slices.lastTimes,
        show Fin.last 1 = 1 from rfl, (hf _).1, (hf _).2] using h

/-- In a good surface a point of the wall with last time in the trimmed box lies over it. -/
theorem mem_wallWindow (hσ : IsAdmissible goodSide σ) {q : σ.family.total} (h0 : q.1.1.1 0 = 0)
    (h1 : q.1.1.2 1 ∈ Icc ((trimGrid (halfScale b.len) σ.family.intervals 1).lo 0 q.1.2)
      ((trimGrid (halfScale b.len) σ.family.intervals 1).hi (Fin.last _) q.1.2)) :
    q ∈ wallWindow σ := by
  refine ⟨h0, Fin.forall_fin_two.2 ⟨?_, h1⟩⟩
  obtain ⟨hbox, hgap⟩ := timeParam_mem_timeGap (hσ.2 0) h0
  have h₁ := mem_iInter.1 hgap 0
  have h₂ := mem_iInter.1 hgap (Fin.last _)
  obtain ⟨hl, hh⟩ := hbox 0
  have e₁ := (σ.family.intervals 0).lo_lt_hi 0 q.1.2
  have e₂ := (σ.family.intervals 0).lo_lt_hi (Fin.last _) q.1.2
  simp only [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at h₁ h₂
  simp only [timeParam] at hl hh h₁ h₂ ⊢
  simp only [trimGrid, Tower.trimIntervals, halfScale, Scale.const, ContinuousMap.const_apply]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> constructor <;> linarith

include hfix in
/-- A sheared good surface has a planar wall over the trimmed box where the shifted determinants
are positive. -/
theorem isAdmissible_trim_timeShear (hN : N ≠ 0) (hσ : IsAdmissible goodSide σ)
    (hpos : ∀ t, ∀ q ∈ wallWindow σ, q.1.2 = u t → 0 < timesDet (frame σ q) +
      timeShift H (α t) (w t) (projLinear 2 (N + 1) q.1.1)
        (projLinear 2 (N + 1) (levelVector (frame σ q)))) :
    IsAdmissible planarSide
      (Tower.trim (halfScale a.len) (Move.moveField (pullField u σ) hfit)) := by
  set τ := Move.moveField (pullField u σ) hfit with hτ
  have hg : IsAdmissible goodSide τ := isAdmissible_timeShear hH hHs u α hα w hw hfit hfix hN hσ
  have hp := Tower.isPiece_trim (halfScale a.len) τ
  have htrim := hg.piece hp (Tower.trimGrid_refines (halfScale a.len) τ.family.intervals)
  refine ⟨fun p ↦ ⟨(htrim.1 p).1, fun h0 ↦ ⟨?_, (htrim.1 p).2 h0⟩⟩, htrim.2⟩
  let p' : τ.family.total := ⟨p.1, hp.mem_total p.1 p.2⟩
  change 0 < timesDet (frame (Tower.trim (halfScale a.len) τ) p)
  rw [show frame (Tower.trim (halfScale a.len) τ) p = frame τ p' from hp.value_eq p.1 p.2]
  obtain ⟨q, hq2, hq0, hq1, -, -, hdet⟩ := exists_oldPoint hH hHs u α hα w hw hfit hfix hN p'
  rw [hdet]
  refine hpos _ q (mem_wallWindow hσ (hq0.trans h0) ?_) hq2
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨h₁, h₂⟩ := (Tower.mem_trim_part_iff.1 hβ).1 1
  simp only [timeParam] at h₁ h₂
  rw [hq1, hq2]
  exact ⟨h₁.le, h₂.le⟩

end Moved

/-- **Planar walls by one shear.** A good surface with a wall whose members have flattening
functions deforms up to trimming to one with a planar wall, keeping good frames and, over the
boundary, planarity. -/
theorem exists_planarDeformation (hσ : IsAdmissible goodSide σ)
    (hflat : ∀ s, IsFlattenable (atParam σ s)) {S : Set (TopologicalSimplex b.len)}
    (hS : ∀ s ∈ S, IsAdmissible planarSide (atParam σ s)) :
    ∃ (y : StructuredFamily (fieldStructure (frameType 2 2)) m k b) (G : Deformation σ y),
      G.KeepsOver (IsTrimAdmissible goodSide) univ ∧
      G.KeepsOver (IsTrimAdmissible planarSide) S ∧
      ∀ s, IsTrimAdmissible planarSide (atParam y s) := by
  classical
  obtain ⟨N₀, hN₀⟩ := Generic.exists_isChartBound σ.family
  let N := N₀ + 1
  have hN : IsChartBound σ.family N := hN₀.mono N₀.le_succ
  choose h K O hh hK hO hsO hwin hgood using fun s ↦ exists_flatteningWindow hN s (hflat s)
  have : CompactSpace (TopologicalSimplex b.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (b.len + 1)))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun s _ ↦ mem_iUnion.2 ⟨s, hsO s⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) isClosed_univ
    (fun i ↦ O i) (fun i ↦ hO i) fun s hs ↦ by
      obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (ht hs)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hsi⟩
  have hρ₁ : ∀ s, ∑ i, ρ i s = 1 := fun s ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ s)
  let lam : unitInterval × TopologicalSimplex b.len → ℝ := fun p ↦ max 0 (2 * p.1 - 1)
  have hlam : ∀ p, lam p ∈ Icc (0 : ℝ) 1 := fun p ↦
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [p.1.2.2])⟩
  let a₀ : C(unitInterval × TopologicalSimplex b.len, ℝ) := ⟨fun p ↦ min 1 (2 * p.1), by fun_prop⟩
  let w₀ : C(unitInterval × TopologicalSimplex b.len, t → ℝ) :=
    ⟨fun p i ↦ lam p * ρ i p.2, continuous_pi fun i ↦
      (by fun_prop : Continuous lam).mul ((ρ i).continuous.comp continuous_snd)⟩
  have ha : ∀ p, |a₀ p| ≤ 1 := fun p ↦ abs_le.2
    ⟨le_min (by norm_num) (by linarith [p.1.2.1]), min_le_left _ _⟩
  have hw₀ : ∀ p i, 0 ≤ w₀ p i := fun p i ↦ mul_nonneg (hlam p).1 (ρ.nonneg i p.2)
  have hw : ∀ p i, |w₀ p i| ≤ 1 := fun p i ↦ by
    rw [abs_of_nonneg (hw₀ p i)]
    exact mul_le_one₀ (hlam p).2 (ρ.nonneg i p.2) (ρ.le_one i p.2)
  have hsupp : ∀ p i, w₀ p i ≠ 0 → a₀ p = 1 ∧ p.2 ∈ O i := fun p i hi ↦ by
    refine ⟨min_eq_left ?_, hρ i (subset_tsupport _ (right_ne_zero_of_mul hi))⟩
    by_contra h'
    exact left_ne_zero_of_mul hi (max_eq_left (by linarith))
  let F : Move 2 (N + 1) (unitInterval × TopologicalSimplex b.len) :=
    move (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) a₀ ha w₀ hw
  have hfit : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len)),
      (F.pull w).Fits (DimensionOne.pullFamily (ContinuousMap.snd.comp w) σ.family) ∧
        ∀ q ∈ (DimensionOne.pullFamily (ContinuousMap.snd.comp w) σ.family).total, ∀ j,
          ((F.pull w).apply q).1.2 0 ∈ Icc ((σ.family.intervals 0).lo j (w q.2).2)
            ((σ.family.intervals 0).hi j (w q.2).2) → ((F.pull w).apply q).1.2 = q.1.2 :=
    fun a w ↦ fits_timeShear (K := ⋃ i : t, K i) (O := fun i : t ↦ O i) (hN.mono N.le_succ)
      (isCompact_iUnion fun i ↦ (hK i).1) (iUnion_subset fun i ↦ (hK i).2.trans inter_subset_left)
      (fun z hz j ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact mem_iInter.1 ((hK i).2 hi).2 j)
      (fun i ↦ (hh i).1) (fun i ↦ (hh i).2)
      (fun i q hq hqO hqh θ hθ ↦ mem_iUnion.2 ⟨i, hwin i q hq hqO hqh θ hθ⟩)
      (ContinuousMap.snd.comp w) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _)
      (fun s ↦ hw₀ _) (fun s ↦ by
        show ∑ i, lam (w s) * ρ i (w s).2 ≤ 1
        rw [← Finset.mul_sum, hρ₁, mul_one]
        exact (hlam _).2) fun s i hi ↦ hsupp _ i hi
  let fam : ∀ a : SimplexCategory, C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len) →
      StructuredFamily (fieldStructure (frameType 2 2)) m k a := fun a w ↦
    Move.moveField (pullField (ContinuousMap.snd.comp w) σ) (hfit a w).1
  have hnat : ∀ {a e : SimplexCategory} (w : C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len))
      (v : C(TopologicalSimplex e.len, TopologicalSimplex a.len)),
      pullField v (fam a w) = fam e (w.comp v) := fun w v ↦
    Generic.pullField_moveField _ (hfit _ w).1 v
  have hgoodfam : ∀ {a : SimplexCategory} (w : C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len)), IsAdmissible goodSide (fam a w) := fun {a} w ↦
    isAdmissible_timeShear (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) (ContinuousMap.snd.comp w)
      (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _) (hfit a w).1 (hfit a w).2
      N₀.succ_ne_zero hσ
  -- a convex combination of the shifts
  have hpos : ∀ z : unitInterval × TopologicalSimplex b.len, z.1 = 1 ∨ z.2 ∈ S →
      ∀ q ∈ wallWindow σ, q.1.2 = z.2 → 0 < timesDet (frame σ q) +
        timeShift (fun i : t ↦ h i) (a₀ z) (w₀ z) (projLinear 2 (N + 1) q.1.1)
          (projLinear 2 (N + 1) (levelVector (frame σ q))) := by
    intro z hz q hq hqz
    have hsum : timeShift (fun i : t ↦ h i) (a₀ z) (w₀ z) (projLinear 2 (N + 1) q.1.1)
        (projLinear 2 (N + 1) (levelVector (frame σ q))) =
        lam z * ∑ i : t, ρ i z.2 * slotShift (h i) q := by
      rw [Finset.mul_sum, timeShift, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul, ← mul_assoc]
      change w₀ z i * _ = w₀ z i * _
      rcases eq_or_ne (w₀ z i) 0 with hi | hi
      · rw [hi, zero_mul, zero_mul]
      · rw [(hsupp _ i hi).1]
        rfl
    have hterm : ∀ i : t, ρ i z.2 ≠ 0 →
        0 < ρ i z.2 * (timesDet (frame σ q) + slotShift (h i) q) := fun i hi ↦
      mul_pos ((ρ.nonneg i _).lt_of_ne' hi)
        (hgood i q hq (by rw [hqz]; exact hρ i (subset_tsupport _ hi)))
    have hall : 0 < ∑ i : t, ρ i z.2 * (timesDet (frame σ q) + slotShift (h i) q) := by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [hρ₁]; exact one_ne_zero : ∑ i, ρ i z.2 ≠ 0)
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i, Finset.mem_univ _, hterm i hi⟩
      rcases eq_or_ne (ρ i z.2) 0 with hi | hi
      · rw [hi, zero_mul]
      · exact (hterm i hi).le
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hρ₁, one_mul] at hall
    rw [hsum]
    rcases hz with h1 | hzS
    · have : lam z = 1 := by norm_num [lam, h1]
      rw [this, one_mul]
      exact hall
    · have hq' : 0 < timesDet (frame σ q) := by
        have hmem : ((q.1.1, stdSimplex.vertex 0) : Point 2 0) ∈
            (atParam σ q.1.2).family.total := by
          obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
          exact mem_iUnion.2 ⟨β, hβ⟩
        exact (((hS _ (hqz ▸ hzS)).1 ⟨_, hmem⟩).2 hq.1).1
      obtain ⟨hl0, hl1⟩ := hlam z
      rcases hl0.lt_or_eq with hl | hl
      · nlinarith [mul_pos hl hall, mul_nonneg (sub_nonneg.2 hl1) hq'.le]
      · rw [← hl]
        simpa using hq'
  have hplanar : ∀ {a : SimplexCategory} (w : C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len)), (∀ t, (w t).1 = 1 ∨ (w t).2 ∈ S) →
      IsAdmissible planarSide (Tower.trim (halfScale a.len) (fam a w)) := fun {a} w hw' ↦
    isAdmissible_trim_timeShear (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2)
      (ContinuousMap.snd.comp w) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _)
      (hfit a w).1 (hfit a w).2 N₀.succ_ne_zero hσ
      fun x ↦ hpos (w x) (hw' x)
  let G : Deformation σ (fam b ((ContinuousMap.const _ (1 : unitInterval)).prodMk
      (ContinuousMap.id _))) :=
    ⟨fun a u r ↦ fam a (r.prodMk u), fun u r v ↦ hnat _ v, fun {a} u r hr ↦ by
      refine Generic.moveField_eq_self _ _ fun q ↦ ?_
      simp [F, Move.pull, move, change, a₀, w₀, lam, hr],
    fun {a} u r hr ↦ by
      rw [hnat]
      exact congrArg (fam a) (ContinuousMap.ext fun x ↦ Prod.ext (hr x) rfl)⟩
  refine ⟨_, G, fun s _ r ↦ ?_, fun s hs r ↦ ?_, fun s ↦ ?_⟩
  · refine ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
    exact (congrArg (IsAdmissible goodSide) (Tower.trim_one _)).mpr
      (hgoodfam (a := ⦋0⦌) ((ContinuousMap.const _ r).prodMk (ContinuousMap.const _ s)))
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hplanar (a := ⦋0⦌)
      ((ContinuousMap.const _ r).prodMk (ContinuousMap.const _ s)) fun _ ↦ Or.inr hs⟩
  · rw [← G.member_one]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hplanar (a := ⦋0⦌)
      ((ContinuousMap.const _ 1).prodMk (ContinuousMap.const _ s)) fun _ ↦ Or.inl rfl⟩

/-- **Planar walls cost nothing.** The framed surfaces with a planar wall include locally in all
framed surfaces with a wall. -/
theorem isLocal_planarSide : Local.IsLocal (Local.Sub.homOfLE sideSub_planarSide_le) := by
  have h := (Excision.isLocal_sideSub_of_trimmedDeformation planarSide goodSide
    sideSub_planarSide_le_goodSide fun {d l} x hx hbd ↦ by
      obtain ⟨y, G, hG, hGb, hy, hyb, hflat⟩ := exists_flattenableDeformation x hx hbd
      obtain ⟨z, H, hH, hHb, hz⟩ := exists_planarDeformation (S := {s | ∃ i, s i = 0}) hy hflat hyb
      obtain ⟨K, hK⟩ := Tower.exists_concatenation G H
      exact ⟨z, K, hK _ _ hG hH, hK _ _ hGb hHb, hz⟩).comp isLocal_goodSide
  rwa [Local.Sub.homOfLE_comp] at h

end CobordismProgram.Walls.Planar
