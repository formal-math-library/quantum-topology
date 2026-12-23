import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Isolated
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Lifting
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepConditions
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Widen
import Canon.CobordismLow.DimensionTwo.Proofs.Moves.Shear
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.Lemmas.CobordismLow.Generic.PrescribedDifferential
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.PartitionOfUnity

/-!
# Making the slope meet a convex condition

At the finitely many critical points of a member the differential of the first time may be
prescribed by shearing with one function of small values.  A partition of unity in the parameters
combines such shears, and the slope at each critical point of a member moved so is a convex
combination of the prescribed ones.  Hence a convex, open, non-empty condition on the slope costs
nothing: the class of critical data with it includes by a weak equivalence in the class without.

## Main definitions

* `CobordismLow.DimensionTwo.Shear.slotSlope`: the slope of a function of the slot along a member.
* `CobordismLow.DimensionTwo.Framed.shiftSlope`: a condition read after a shift of the slope.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_slopeWindow`: the shear near one parameter.
* `CobordismLow.DimensionTwo.Framed.isWeakEquivalence_criticalSub_slope`,
  `isLocal_criticalSub_slope`: a condition on the slope costs nothing.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionOne (pullField pullField_map)
open CobordismLow.Generic (IsChartBound Move)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (isAlikeAt_of_isPiece)
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismLow.DimensionTwo.Shear

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The differential of the slot, with the first time fully spread, along a frame. -/
def slotFrame (N : ℕ) (e : Ambient 2) (v : Fin 2 → Ambient 2) : ℝ × ℝ →L[ℝ] Slot N :=
  (slotDeriv 1 (projLinear 2 (N + 1) e)).comp ((projLinear 2 (N + 1)).comp
    (Framed.frameMap v))

/-- Where each function with nonzero weight sees the first time fully spread, the change of the
slope is the combination of the differentials along the frame. -/
theorem slopeShift_eq (H : ι → Slot N → ℝ) {a : ℝ} {w : ι → ℝ} (h : ∀ i, w i ≠ 0 → a = 1)
    (e : Ambient 2) (v : Fin 2 → Ambient 2) :
    slopeShift H a w e v =
      ∑ i, w i • (fderiv ℝ (H i) (slot 1 (projLinear 2 (N + 1) e))).comp (slotFrame N e v) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [slopeShift, timeShift, slotFrame, ContinuousLinearMap.comp_apply,
    sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne (w i) 0 with hi | hi
  · simp [hi]
  · rw [h i hi]

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k b}

/-- The differential along the member of a function of the slot, read in the frame. -/
def slotSlope (h : Slot N → ℝ) (σ : StructuredFamily (fieldStructure labelType) m k b)
    (p : σ.family.total) : ℝ × ℝ →L[ℝ] ℝ :=
  (fderiv ℝ h (slot 1 (projLinear 2 (N + 1) p.1.1))).comp (slotFrame N p.1.1 (value σ p).1)

/-- The differential along the members is continuous. -/
theorem continuous_slotSlope {h : Slot N → ℝ} (hh : ContDiff ℝ ∞ h) :
    Continuous (slotSlope h σ) := by
  have hslot : ContDiff ℝ ∞ (slot (N := N) 1) :=
    contDiff_slot.comp (contDiff_const.prodMk contDiff_id)
  have hd : slotDeriv (N := N) 1 = fderiv ℝ (slot 1) :=
    funext fun e ↦ (hasFDerivAt_slot 1 e).fderiv.symm
  have he : Continuous fun p : σ.family.total ↦ projLinear 2 (N + 1) p.1.1 :=
    (projLinear 2 (N + 1)).continuous.comp continuous_subtype_val.fst
  have hv : ∀ i, Continuous fun p : σ.family.total ↦ projLinear 2 (N + 1) ((value σ p).1 i) :=
    fun i ↦ (projLinear 2 (N + 1)).continuous.comp ((continuous_apply i).comp
      (σ.str : TangentField labelType σ.family.total).continuous_value.fst)
  refine ((hh.continuous_fderiv (by simp)).comp (hslot.continuous.comp he)).clm_comp
    ((hd ▸ (hslot.continuous_fderiv (by simp)).comp he).clm_comp
      (continuous_clm_apply.2 fun ξ ↦ ?_))
  simp only [ContinuousLinearMap.comp_apply, frameMap_apply, map_add, map_smul]
  exact ((hv 0).const_smul ξ.1).add ((hv 1).const_smul ξ.2)

variable (hN : IsChartBound σ.family N)
include hN

/-- The spare coordinate of the slot of a point is the spread first time. -/
theorem slot_apply_last (p : σ.family.total) :
    (slot 1 (projLinear 2 (N + 1) p.1.1)).1 (Fin.last N) = Real.arctan (p.1.1.2 0) := by
  simp [slot, projLinear, hN.zero p.1 p.2 N le_rfl]

/-- The slot separates the points of a member. -/
theorem eq_of_slot_eq {p p' : σ.family.total} (hs : p.1.2 = p'.1.2)
    (h : slot 1 (projLinear 2 (N + 1) p.1.1) = slot 1 (projLinear 2 (N + 1) p'.1.1)) : p = p' := by
  have h₀ : p.1.1.2 0 = p'.1.1.2 0 := Real.arctan_injective
    (by rw [← slot_apply_last hN p, ← slot_apply_last hN p', h])
  refine Subtype.ext (Prod.ext (Prod.ext (funext fun j ↦ ?_)
    (funext (Fin.forall_fin_two.2 ⟨h₀, congrArg Prod.snd h⟩))) hs)
  rcases lt_or_ge j N with hj | hj
  · have e := congrFun (congrArg Prod.fst h) (⟨j, hj.trans N.lt_succ_self⟩ : Fin (N + 1))
    simpa [slot, projLinear, h₀] using e
  · rw [hN.zero p.1 p.2 j hj, hN.zero p'.1 p'.2 j hj]

/-- The slot is an immersion of the members. -/
theorem injective_slotFrame (p : σ.family.total) :
    Function.Injective (slotFrame N p.1.1 (value σ p).1) := by
  have hadm := (σ.str : TangentField labelType σ.family.total).isAdmissible p
  have hfar : ∀ i j, N ≤ j → ((value σ p).1 i).1 j = 0 := fun i j hj ↦ by
    have h := hadm.2 i
    obtain ⟨q, hq⟩ := exists_inclPoint (hN.zero p.1 p.2)
    rw [← hq, verticalTangent_inclPoint hN.zero] at h
    obtain ⟨y, -, he⟩ := h
    rw [show (value σ p).1 i = inclLinear 2 N y from he.symm]
    simp [inclLinear, hj.not_gt]
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  set e : Ambient 2 := ξ.1 • (value σ p).1 0 + ξ.2 • (value σ p).1 1 with he
  have hz : slotDeriv 1 (projLinear 2 (N + 1) p.1.1) (projLinear 2 (N + 1) e) = 0 := by
    rw [← hξ]
    simp [slotFrame, he, frameMap_apply]
  have hN' : e.1 N = 0 := by simp [he, hfar _ N le_rfl]
  have h₁ : e.2 1 = 0 := congrArg Prod.snd hz
  have h₀ : e.2 0 = 0 := by
    have h := congrFun (congrArg Prod.fst hz) (Fin.last N)
    simp [slotDeriv, projLinear, hN'] at h
    exact h.resolve_left (by positivity)
  have hzero : e = 0 := by
    refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))
    rcases lt_or_ge j N with hj | hj
    · have h := congrFun (congrArg Prod.fst hz) (⟨j, hj.trans N.lt_succ_self⟩ : Fin (N + 1))
      simpa [slotDeriv, projLinear, h₀] using h
    · simp [he, hfar _ j hj]
  have hi := Fintype.linearIndependent_iff.1 hadm.1 ![ξ.1, ξ.2]
    (by simpa [Fin.sum_univ_two] using hzero)
  exact Prod.ext (hi 0) (hi 1)

end CobordismLow.DimensionTwo.Shear

namespace CobordismLow.DimensionTwo.Framed

open Shear

variable {Q R P : CriticalData → Prop} {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k b}

/-- A condition read after a shift of the slope. -/
def shiftSlope (Q : CriticalData → Prop) (δ : ℝ × ℝ →L[ℝ] ℝ) : CriticalData → Prop :=
  fun J ↦ Q { J with slope := fun v ↦ J.slope v + δ v }

/-- Shifting by zero changes nothing. -/
theorem shiftSlope_zero (Q : CriticalData → Prop) : shiftSlope Q 0 = Q := by
  funext J
  simp [shiftSlope]

/-- A shift on jets. -/
theorem shiftSlope_ofJet (z : CriticalJet) (δ : ℝ × ℝ →L[ℝ] ℝ) :
    shiftSlope Q δ (ofJet z) = Q (ofJet (withSlope z (z.2.2.1 + δ))) :=
  rfl

/-- A shifted condition still reads the cubic term only on the kernel. -/
theorem IsKernelDetermined.shiftSlope (hQ : IsKernelDetermined Q) (δ : ℝ × ℝ →L[ℝ] ℝ) :
    IsKernelDetermined (shiftSlope Q δ) := fun z z' hs h₁ h₂ hk h ↦
  hQ (withSlope z (z.2.2.1 + δ)) (withSlope z' (z'.2.2.1 + δ)) hs h₁
    (by simp [withSlope, h₂]) hk h

/-- A convex condition holds after a convex combination of shifts after which it holds, and
after a part of the combination when it also holds before. -/
theorem shiftSlope_smul_sum {ι : Type} [Fintype ι] {z : CriticalJet}
    (hconv : Convex ℝ {s | P (ofJet (withSlope z s))}) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hsum : ∑ i, r i = 1) {δ : ι → ℝ × ℝ →L[ℝ] ℝ}
    (hδ : ∀ i, r i ≠ 0 → shiftSlope P (δ i) (ofJet z)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h₀ : θ = 1 ∨ P (ofJet z)) : shiftSlope P (θ • ∑ i, r i • δ i) (ofJet z) := by
  have hS : Convex ℝ {δ | shiftSlope P δ (ofJet z)} := hconv.translate_preimage_right z.2.2.1
  have hD : ∑ i, r i • δ i ∈ {δ | shiftSlope P δ (ofJet z)} := by
    rw [← finsum_eq_sum_of_fintype]
    exact hS.finsum_mem hr (by rwa [finsum_eq_sum_of_fintype]) hδ
  rcases h₀ with rfl | h₀
  · rwa [one_smul]
  · refine hS.smul_mem_of_zero_mem ?_ hD hθ
    show shiftSlope P 0 (ofJet z)
    rwa [shiftSlope_zero]

/-- A critical chart is centred at a critical point. -/
theorem mem_criticalPoints_of_isFrameChart {p : σ.family.total} {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) : p.1 ∈ criticalPoints σ.family 1 :=
  (mem_criticalPoints_iff p).2 ((Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit)

/-- The parameters over which an open condition holds at all critical points form an open set. -/
theorem isOpen_setOf_forall_isCriticalIn {P : σ.family.total → CriticalData → Prop}
    (hP : IsOpen ({z | P z.1 (ofJet z.2)} : Set (σ.family.total × CriticalJet)))
    (hker : ∀ p, IsKernelDetermined (P p)) :
    IsOpen {s | ∀ p : σ.family.total, p.1.2 = s → IsCriticalIn (P p) σ p} := by
  have hK : IsCompact ((Subtype.val ⁻¹' criticalPoints σ.family 1) ∩
      {p | IsCriticalIn (P p) σ p}ᶜ) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_criticalPoints σ.family fun i ↦ Fin.le_last i)
      fun p hp ↦ ⟨⟨p, hp.1⟩, rfl⟩).inter_right (isOpen_setOf_isCriticalIn hP hker).isClosed_compl
  convert (hK.image continuous_subtype_val.snd).isClosed.isOpen_compl using 1
  refine Set.ext fun s ↦ ⟨fun h ⟨p, hp, hps⟩ ↦ hp.2 (h p hps), fun h p hps c hc hcrit ↦ ?_⟩
  by_contra hn
  exact h ⟨p, ⟨mem_criticalPoints_of_isFrameChart hc hcrit, fun h' ↦ hn (h' c hc hcrit)⟩, hps⟩

/-- At each point some shift of the slope meets the condition at all critical charts. -/
theorem exists_isCriticalIn_shiftSlope (hR : IsKernelDetermined R)
    (hne : ∀ z, Q (ofJet z) → ∃ s, R (ofJet (withSlope z s))) (hσ : HasCriticalPointsIn Q σ)
    (p : σ.family.total) : ∃ δ, IsCriticalIn (shiftSlope R δ) σ p := by
  obtain ⟨X, c, -, hpX, hchart, -, -, hind⟩ := exists_frameCharts σ p
  by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨p, hpX⟩ ξ).2 1) 0 = 0
  · have h := hσ p _ (hchart ⟨p, hpX⟩) h₀
    rw [criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd] at h
    obtain ⟨s, hs⟩ := hne _ h
    refine ⟨s - (chartJet (c ⟨p, hpX⟩) (value σ p).2).2.2.1, fun c' hc' hcrit ↦
      (hind ⟨p, hpX⟩ c' hc' hcrit (hR.shiftSlope _)).2 ?_⟩
    rwa [criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd, shiftSlope_ofJet, add_sub_cancel]
  · exact ⟨0, fun c' hc' hcrit ↦ absurd (hind ⟨p, hpX⟩ c' hc' hcrit hR).1 h₀⟩

/-- **The shear near one parameter.** A function of small values moves only points whose times
stay between the intervals, and shifts the slopes near the parameter into the condition. -/
theorem exists_slopeWindow (hQ : ∀ J, Q J → J.IsFramed) (hR : IsOpenCondition R)
    (hne : ∀ z, Q (ofJet z) → ∃ s, R (ofJet (withSlope z s))) (hσ : HasCriticalPointsIn Q σ)
    (hN : IsChartBound σ.family N) (s₀ : TopologicalSimplex b.len) :
    ∃ (h : Slot N → ℝ) (K : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len))
      (O : Set (TopologicalSimplex b.len)), (ContDiff ℝ ∞ h ∧ HasCompactSupport h) ∧
      (IsCompact K ∧ K ⊆ σ.family.intervals.box ∧ ∀ z ∈ K, ∀ i j,
        z.1 i ∉ Icc ((σ.family.intervals i).lo j z.2) ((σ.family.intervals i).hi j z.2)) ∧
      IsOpen O ∧ s₀ ∈ O ∧ IsWindow σ.family K O h ∧
      ∀ p : σ.family.total, p.1.2 ∈ O → IsCriticalIn (shiftSlope R (slotSlope h σ p)) σ p := by
  classical
  let F : Set σ.family.total :=
    Subtype.val ⁻¹' (criticalPoints σ.family 1 ∩ Prod.snd ⁻¹' {s₀})
  have hF : F.Finite :=
    (finite_criticalPoints (fun p c hc h ↦ hQ _ (hσ p c hc h)) s₀).preimage
      Subtype.val_injective.injOn
  have := hF.fintype
  -- the times of these points lie in the open set between the intervals
  let G : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len) := σ.family.intervals.box ∩
    ⋂ i : Fin 2, ⋂ j, {z | z.1 i ∈ Icc ((σ.family.intervals i).lo j z.2)
      ((σ.family.intervals i).hi j z.2)}ᶜ
  have hG : IsOpen G := σ.family.intervals.isOpen_box.inter (isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ ((isClosed_le (((σ.family.intervals i).continuous_lo j).comp
      continuous_snd) ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply i).comp continuous_fst)
          (((σ.family.intervals i).continuous_hi j).comp continuous_snd))).isOpen_compl)
  let T : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len) := range fun q : F ↦ (q.1.1.1.2, s₀)
  have hT : IsCompact T := (finite_range _).isCompact
  have hTG : T ⊆ G := by
    rintro _ ⟨⟨q, hq, hqs⟩, rfl⟩
    obtain rfl : q.1.2 = s₀ := hqs
    refine ⟨σ.family.isBordismFamily_total.mem_box q.1 q.2, mem_iInter₂.2 fun i j ↦ ?_⟩
    exact Sites.isBetween_of_not_surjects hq.1 (Fin.le_last i) hq.2 j
  obtain ⟨η, hη, hηG⟩ := hT.exists_cthickening_subset_open hG hTG
  -- the slots, the wanted differentials and small balls
  let z : F → Slot N := fun q ↦ slot 1 (projLinear 2 (N + 1) q.1.1.1)
  have hz : Function.Injective z := fun q q' h ↦
    Subtype.ext (eq_of_slot_eq hN (q.2.2.trans (Eq.symm q'.2.2)) h)
  choose δ hδ using fun q : F ↦ exists_isCriticalIn_shiftSlope hR.isKernelDetermined hne hσ q.1
  have hΛ : ∀ q : F, ∃ Λ : Slot N →L[ℝ] ℝ,
      Λ.comp (slotFrame N q.1.1.1 (value σ q.1).1) = δ q := fun q ↦ by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (slotFrame N q.1.1.1 (value σ q.1).1 : ℝ × ℝ →ₗ[ℝ] Slot N)
      (LinearMap.ker_eq_bot.2 (injective_slotFrame hN q.1))
    exact ⟨((δ q : ℝ × ℝ →ₗ[ℝ] ℝ).comp g).toContinuousLinearMap,
      ContinuousLinearMap.ext fun ξ ↦ congrArg (δ q) (DFunLike.congr_fun hg ξ)⟩
  choose Λ hΛ using hΛ
  -- a small function with these differentials, supported near the slots
  let U : F → Set (Slot N) := fun q ↦ {y |
    |Real.tan (y.1 (Fin.last N)) - q.1.1.1.2 0| < η / 2 ∧ |y.2 - q.1.1.1.2 1| < η / 2}
  have hU : ∀ q, U q ∈ 𝓝 (z q) := fun q ↦ by
    have htan : ContinuousAt (fun y : Slot N ↦ Real.tan (y.1 (Fin.last N))) (z q) :=
      ContinuousAt.comp (g := Real.tan)
        (Real.continuousAt_tan.2 (by rw [slot_apply_last hN]; exact (Real.cos_arctan_pos _).ne'))
        (by fun_prop)
    have h₀ : Real.tan ((z q).1 (Fin.last N)) = q.1.1.1.2 0 := by
      rw [slot_apply_last hN, Real.tan_arctan]
    exact (((htan.sub continuousAt_const).abs).eventually_lt continuousAt_const
      (by simp [h₀, hη])).and ((continuousAt_snd.sub continuousAt_const).abs.eventually_lt
        continuousAt_const (by simp [z, slot, projLinear, hη]))
  obtain ⟨h, hh, hhs, hsupp, hsmall, hfderiv⟩ :=
    Generic.exists_fderiv_eq_of_injective hz Λ hU (half_pos hη)
  let O₁ : Set (TopologicalSimplex b.len) := {s | ∀ p : σ.family.total, p.1.2 = s →
    IsCriticalIn (shiftSlope R (slotSlope h σ p)) σ p}
  have hO₁ : IsOpen O₁ := by
    refine isOpen_setOf_forall_isCriticalIn (P := fun p ↦ shiftSlope R (slotSlope h σ p)) ?_
      fun p ↦ hR.isKernelDetermined.shiftSlope _
    have := continuous_slotSlope (σ := σ) hh
    exact hR.isOpen.preimage (f := fun w : σ.family.total × CriticalJet ↦
      withSlope w.2 (w.2.2.2.1 + slotSlope h σ w.1)) (by unfold withSlope; fun_prop)
  have hs₀ : s₀ ∈ O₁ := fun p hp c hc hcrit ↦ by
    let q : F := ⟨p, mem_criticalPoints_of_isFrameChart hc hcrit, hp⟩
    have e : slotSlope h σ p = δ q := by
      rw [← hΛ q, ← hfderiv q]
      rfl
    rw [e]
    exact hδ q c hc hcrit
  refine ⟨h, Metric.cthickening η T, O₁ ∩ Metric.ball s₀ (η / 2), ⟨hh, hhs⟩,
    ⟨hT.cthickening, hηG.trans inter_subset_left, fun w hw i j ↦
      mem_iInter₂.1 (hηG hw).2 i j⟩,
    hO₁.inter Metric.isOpen_ball, ⟨hs₀, Metric.mem_ball_self (half_pos hη)⟩, ?_,
    fun p hp ↦ hp.1 p rfl⟩
  intro p hp hpO hmem θ hθ
  obtain ⟨q, h₀, h₁⟩ := mem_iUnion.1 (hsupp hmem)
  rw [slot_apply_last hN ⟨p, hp⟩, Real.tan_arctan] at h₀
  refine Metric.mem_cthickening_of_dist_le _ (q.1.1.1.2, s₀) _ _ ⟨q, rfl⟩ ?_
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff hη.le, Fin.forall_fin_two, Real.dist_eq,
    Real.dist_eq]
  refine ⟨⟨?_, ?_⟩, (Metric.mem_ball.1 hpO.2).le.trans (half_le_self hη.le)⟩
  · have hθh : |θ * h (slot 1 (projLinear 2 (N + 1) p.1))| ≤ η / 2 := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (hsmall _)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · simpa [slot, projLinear] using h₁.le.trans (half_le_self hη.le)

/-- **Shears into a convex condition.** A family deforms by shears so that at every parameter and
time a convex condition implied by the condition on the slope holds at all critical points where
it holds in the family or the time is one. -/
theorem exists_slopeMove (hQ : ∀ J, Q J → J.IsFramed) (hR : IsOpenCondition R)
    (hne : ∀ z, Q (ofJet z) → ∃ s, R (ofJet (withSlope z s))) (hσ : HasCriticalPointsIn Q σ) :
    ∃ fam : ∀ a : SimplexCategory,
        C(TopologicalSimplex a.len, unitInterval × TopologicalSimplex b.len) →
        StructuredFamily (fieldStructure labelType) m k a,
      (∀ {a e : SimplexCategory}
        (w : C(TopologicalSimplex a.len, unitInterval × TopologicalSimplex b.len))
        (v : C(TopologicalSimplex e.len, TopologicalSimplex a.len)),
          pullField v (fam a w) = fam e (w.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)),
        fam a ((ContinuousMap.const _ (0 : unitInterval)).prodMk u) = pullField u σ) ∧
      ∀ {P : CriticalData → Prop}, (∀ J, R J → P J) →
        (∀ z, Convex ℝ {s | P (ofJet (withSlope z s))}) →
        ∀ {a : SimplexCategory}
          (w : C(TopologicalSimplex a.len, unitInterval × TopologicalSimplex b.len)),
          (∀ t, (w t).1 = 1 ∨
            ∀ p : σ.family.total, p.1.2 = (w t).2 → IsCriticalIn P σ p) →
          HasCriticalPointsIn P (fam a w) := by
  classical
  obtain ⟨N, hN⟩ := Generic.exists_isChartBound σ.family
  choose h K O hh hK hO hsO hwin hgood using exists_slopeWindow hQ hR hne hσ hN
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
    Shear.move (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) a₀ ha w₀ hw
  have hfit : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len)),
      (F.pull w).Fits (DimensionOne.pullFamily (ContinuousMap.snd.comp w) σ.family) := fun a w ↦
    Shear.fits (K := ⋃ i : t, K i) (O := fun i : t ↦ O i) (hN.mono N.le_succ)
      (isCompact_iUnion fun i ↦ (hK i).1) (iUnion_subset fun i ↦ (hK i).2.1)
      (fun z hz ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact (hK i).2.2 z hi)
      (fun i ↦ (hh i).1) (fun i ↦ (hh i).2)
      (fun i q hq hqO hqh θ hθ ↦ mem_iUnion.2 ⟨i, hwin i q hq hqO hqh θ hθ⟩)
      (ContinuousMap.snd.comp w) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _)
      (fun s ↦ hw₀ _) (fun s ↦ by
        show ∑ i, lam (w s) * ρ i (w s).2 ≤ 1
        rw [← Finset.mul_sum, hρ₁, mul_one]
        exact (hlam _).2) fun s i hi ↦ hsupp _ i hi
  refine ⟨fun a w ↦ Move.moveField (pullField (ContinuousMap.snd.comp w) σ) (hfit a w),
    fun w v ↦ Generic.pullField_moveField _ (hfit _ w) v, fun {a} u ↦ ?_, ?_⟩
  · refine Generic.moveField_eq_self _ _ fun q ↦ ?_
    simp [F, Move.pull, Shear.move, Shear.change, a₀, w₀, lam]
  · intro P hRP hconv a w hw' p c hc hcrit
    obtain ⟨q, d, -, hd, hdc, he⟩ := Shear.exists_isFrameChart_of_moveField (fun i : t ↦ (hh i).1)
      (fun i ↦ (hh i).2) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _)
      (pullField (ContinuousMap.snd.comp w) σ) (hfit a w) p hc hcrit
    refine (congrArg P he).mpr ?_
    have hτ := Stage.isPiece_pullField 0 σ (ContinuousMap.snd.comp w)
    let q' : σ.family.total := ⟨(q.1.1, (w q.1.2).2), hτ.mem_total q.1 q.2⟩
    rw [show value (pullField (ContinuousMap.snd.comp w) σ) q = value σ q' from
      hτ.value_eq q.1 q.2] at hd ⊢
    have hd' : IsFrameChart (fibre σ.family.total q'.1.2) q'.1.1 (value σ q').1 d :=
      { hd with eventually_mem := hd.eventually_mem.mono fun _ hξ ↦ hτ.mem_total _ hξ }
    show shiftSlope P _ (criticalData d (value σ q').2)
    erw [Shear.slopeShift_eq _ (fun i hi ↦ (hsupp (w q.1.2) i hi).1)]
    rw [criticalData_eq_ofJet hd'.contDiffAt_snd]
    have hsum : ∑ i : t, w₀ (w q.1.2) i •
        (fderiv ℝ (h i) (slot 1 (projLinear 2 (N + 1) q.1.1))).comp
          (slotFrame N q.1.1 (value σ q').1) =
        lam (w q.1.2) • ∑ i : t, ρ i q'.1.2 • slotSlope (h i) σ q' := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    show shiftSlope P (∑ i : t, _) (ofJet _)
    erw [hsum]
    refine shiftSlope_smul_sum (hconv _) (fun i ↦ ρ.nonneg i _) (hρ₁ _) (fun i hi ↦ ?_) (hlam _) ?_
    · have := hgood i q' (hρ i (subset_tsupport _ hi)) d hd' hdc
      rw [criticalData_eq_ofJet hd'.contDiffAt_snd] at this
      exact hRP _ this
    · refine (hw' q.1.2).imp (fun h₁ ↦ by norm_num [lam, h₁]) fun h₀ ↦ ?_
      rw [← criticalData_eq_ofJet hd'.contDiffAt_snd]
      exact h₀ q' rfl d hd' hdc

/-- **A condition on the slope costs nothing.** For an open condition inside one on framed data,
both convex in the slope, whose slopes can be met wherever the larger one holds, the classes of
critical data include by weak equivalences at all levels. -/
theorem isWeakEquivalence_criticalSub_slope (hRQ : ∀ J, R J → Q J) (hQ : ∀ J, Q J → J.IsFramed)
    (hR : IsOpenCondition R) (hconvQ : ∀ z, Convex ℝ {s | Q (ofJet (withSlope z s))})
    (hconvR : ∀ z, Convex ℝ {s | R (ofJet (withSlope z s))})
    (hne : ∀ z, Q (ofJet z) → ∃ s, R (ofJet (withSlope z s))) (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (criticalSub_mono hRQ)).app d) := by
  have := kanComplex_criticalSub R d
  have := kanComplex_criticalSub Q d
  refine (Stage.fieldPullbacks labelType).isWeakEquivalence_homOfLE_of_deformations
    (criticalSub_mono hRQ)
    (fun {_ _ _} u {_} h ↦ HasCriticalPointsIn.piece h (Stage.isPiece_pullField 0 _ u))
    fun {l} x hx hbd ↦ ?_
  let σ : StructuredFamily (fieldStructure labelType) _ _ ⦋l⦌ := x
  obtain ⟨fam, hnat, hzero, hmem⟩ := exists_slopeMove hQ hR hne (σ := σ) hx
  have hbdry : ∀ s : TopologicalSimplex l, (∃ j, s j = 0) →
      ∀ p : σ.family.total, p.1.2 = s → IsCriticalIn R σ p := by
    rintro s ⟨i, hi⟩ p rfl
    cases l with
    | zero =>
      have h₁ := p.1.2.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
      exact absurd (hi.symm.trans h₁) zero_ne_one
    | succ l =>
      obtain ⟨s', hs'⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i p.1.2 hi
      have h₂ := hbd (SimplexCategory.δ i) fun hs ↦ by
        obtain ⟨j, hj⟩ := hs i
        exact Fin.succAbove_ne i j hj
      rw [← (Stage.fieldPullbacks labelType).pull_map (a := l) (b := l + 1)
        (SimplexCategory.δ i) x] at h₂
      let u : C(TopologicalSimplex l, TopologicalSimplex (l + 1)) :=
        TopologicalSimplex.map (SimplexCategory.δ i)
      have hp : ((p.1.1, s') : Point 2 l) ∈ (pullField (a := ⦋l⦌) u σ).family.total := by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        exact mem_iUnion.2 ⟨β, show (p.1.1, u s') ∈ _ by rwa [show u s' = p.1.2 from hs']⟩
      have h₃ := ((isPointProperty_isCriticalIn hR).congr
        (isAlikeAt_of_isPiece (Stage.isPiece_pullField 0 σ u) ⟨_, hp⟩)).1 (h₂ ⟨_, hp⟩)
      rwa [show (⟨(p.1.1, u s'), _⟩ : σ.family.total) = p from
        Subtype.ext (Prod.ext rfl hs')] at h₃
  refine ⟨fun {a} w ↦ fam ⦋a⦌ w, fun {a a'} α w ↦
    (pullField_map α _).symm.trans (hnat (a := ⦋a'⦌) (e := ⦋a⦌) w (TopologicalSimplex.map α)),
    fun u ↦ hzero u, fun w ↦ hmem hRQ hconvQ w fun t ↦ Or.inr fun p _ ↦ hx p, fun w hw ↦ ?_⟩
  exact hmem (fun _ h ↦ h) hconvR w fun t ↦ (hw t).imp id (hbdry _)

/-- A condition on the slope costs nothing: the inclusion is local. -/
theorem isLocal_criticalSub_slope (hRQ : ∀ J, R J → Q J) (hQ : ∀ J, Q J → J.IsFramed)
    (hR : IsOpenCondition R) (hconvQ : ∀ z, Convex ℝ {s | Q (ofJet (withSlope z s))})
    (hconvR : ∀ z, Convex ℝ {s | R (ofJet (withSlope z s))})
    (hne : ∀ z, Q (ofJet z) → ∃ s, R (ofJet (withSlope z s))) :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono hRQ)) :=
  Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_criticalSub_slope hRQ hQ hR hconvQ hconvR hne d

end CobordismLow.DimensionTwo.Framed
