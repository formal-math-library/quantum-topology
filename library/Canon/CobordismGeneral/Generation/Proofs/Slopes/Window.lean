import Canon.CobordismGeneral.Generation.Proofs.Classes.Isolated
import Canon.CobordismGeneral.Sites.Proofs.Shear.Data
import Canon.Lemmas.CobordismLow.Generic.PrescribedDifferential

/-!
# The shear of the lower times near one parameter

The slot separates the points of a member and is an immersion of it.  At the finitely many
critical points of a member the differential of the lower times may therefore be shifted at will by
shearing with one function of small values, supported near the slots of the points.  Where a
condition on data is open, the same shear meets it at all nearby parameters.

## Main definitions

* `CobordismGeneral.Shear.slotSlope`: the differential along a member of a function of the slot.
* `CobordismGeneral.Generation.shiftSlope`: a condition read after a shift of the lower slopes.

## Main results

* `CobordismGeneral.Generation.exists_slopeWindow`: the shear near one parameter.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Generic (IsChartBound)
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Shear

variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- The differential of the slot, with the lower times fully spread, along a frame. -/
def slotFrame (N : ℕ) (e : Ambient (n + 1)) (v : Fin (n + 1) → Ambient (n + 1)) :
    Coord (n + 1) →L[ℝ] Slot n N :=
  (slotDeriv 1 (projLinear (n + 1) (N + n) e)).comp
    ((projLinear (n + 1) (N + n)).comp (frameMap v))

/-- Where each function with nonzero weight sees the lower times fully spread, the change of the
slope is the combination of the differentials along the frame. -/
theorem slopeShift_eq (H : ι → Slot n N → Fin n → ℝ) {a : ℝ} {w : ι → ℝ}
    (h : ∀ i, w i ≠ 0 → a = 1) (e : Ambient (n + 1)) (v : Fin (n + 1) → Ambient (n + 1)) :
    slopeShift H a w e v = lowerTimes.comp (∑ i, w i •
      (fderiv ℝ (H i) (slot 1 (projLinear (n + 1) (N + n) e))).comp (slotFrame N e v)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [slopeShift, timeShift, slotFrame, ContinuousLinearMap.comp_apply, sum_apply,
    smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne (w i) 0 with hi | hi
  · simp [hi]
  · rw [h i hi]

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- The differential along the member of a function of the slot, read in the frame. -/
def slotSlope (h : Slot n N → Fin n → ℝ)
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b) (p : σ.family.total) :
    Coord (n + 1) →L[ℝ] Fin n → ℝ :=
  (fderiv ℝ h (slot 1 (projLinear (n + 1) (N + n) p.1.1))).comp
    (slotFrame N p.1.1 (value σ p).1)

/-- The differential along the members is continuous. -/
theorem continuous_slotSlope {h : Slot n N → Fin n → ℝ} (hh : ContDiff ℝ ∞ h) :
    Continuous (slotSlope h σ) := by
  have hslot : ContDiff ℝ ∞ (slot (n := n) (N := N) 1) :=
    contDiff_slot.comp (contDiff_const.prodMk contDiff_id)
  have hd : slotDeriv (n := n) (N := N) 1 = fderiv ℝ (slot 1) :=
    funext fun e ↦ (hasFDerivAt_slot 1 e).fderiv.symm
  have he : Continuous fun p : σ.family.total ↦ projLinear (n + 1) (N + n) p.1.1 :=
    (projLinear (n + 1) (N + n)).continuous.comp continuous_subtype_val.fst
  refine ((hh.continuous_fderiv (by simp)).comp (hslot.continuous.comp he)).clm_comp
    ((hd ▸ (hslot.continuous_fderiv (by simp)).comp he).clm_comp
      (continuous_clm_apply.2 fun ξ ↦ ?_))
  simp only [ContinuousLinearMap.comp_apply, frameMap_apply, map_sum, map_smul]
  exact continuous_finsetSum _ fun i _ ↦ (((projLinear (n + 1) (N + n)).continuous.comp
    ((continuous_apply i).comp
      (σ.str : TangentField (labelType (n + 1)) σ.family.total).continuous_value.fst)).const_smul
        (ξ i))

variable (hN : IsChartBound σ.family N)
include hN

/-- The spare coordinates of the slot of a point are the spread lower times. -/
theorem slot_apply_natAdd (p : σ.family.total) (j : Fin n) :
    (slot 1 (projLinear (n + 1) (N + n) p.1.1)).1 (Fin.natAdd N j) =
      Real.arctan (p.1.1.2 j.castSucc) := by
  simp [slot, projLinear, spread, hN.zero p.1 p.2 (N + j) le_self_add]

/-- The slot separates the points of a member. -/
theorem eq_of_slot_eq {p p' : σ.family.total} (hs : p.1.2 = p'.1.2)
    (h : slot 1 (projLinear (n + 1) (N + n) p.1.1) =
      slot 1 (projLinear (n + 1) (N + n) p'.1.1)) : p = p' := by
  refine Subtype.ext (Prod.ext (Prod.ext (funext fun j ↦ ?_) (eq_of_lower (fun j ↦ ?_)
    (congrArg Prod.snd h))) hs)
  · rcases lt_or_ge j N with hj | hj
    · have e := congrFun (congrArg Prod.fst h) (Fin.castAdd n ⟨j, hj⟩)
      simp only [slot, Pi.add_apply, Pi.smul_apply, spare_castAdd, smul_zero, add_zero] at e
      exact e
    · rw [hN.zero p.1 p.2 j hj, hN.zero p'.1 p'.2 j hj]
  · exact Real.arctan_injective
      (by rw [← slot_apply_natAdd hN p j, ← slot_apply_natAdd hN p' j, h])

/-- The slot is an immersion of the members. -/
theorem injective_slotFrame (p : σ.family.total) :
    Function.Injective (slotFrame N p.1.1 (value σ p).1) := by
  have hadm := (σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible p
  have hfar : ∀ i j, N ≤ j → ((value σ p).1 i).1 j = 0 := fun i j hj ↦ by
    have h := hadm.2 i
    obtain ⟨q, hq⟩ := exists_inclPoint (hN.zero p.1 p.2)
    rw [← hq, verticalTangent_inclPoint hN.zero] at h
    obtain ⟨y, -, he⟩ := h
    rw [show (value σ p).1 i = inclLinear (n + 1) N y from he.symm]
    simp [inclLinear, hj.not_gt]
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  set e : Ambient (n + 1) := frameMap (value σ p).1 ξ with he
  have hz : slotDeriv 1 (projLinear (n + 1) (N + n) p.1.1) (projLinear (n + 1) (N + n) e) = 0 := hξ
  have hN' : ∀ j, N ≤ j → e.1 j = 0 := fun j hj ↦ by
    simp [he, frameMap_apply, Prod.fst_sum, Finset.sum_apply, hfar _ j hj]
  have hlow : ∀ j : Fin n, e.2 j.castSucc = 0 := fun j ↦ by
    have h := congrFun (congrArg Prod.fst hz) (Fin.natAdd N j)
    simp [slotDeriv, spreadForm, projLinear, hN' (N + j) le_self_add] at h
    exact h.resolve_left (by positivity)
  have htime : e.2 = 0 := eq_of_lower hlow (congrArg Prod.snd hz :)
  have hzero : e = 0 := by
    refine Prod.ext (funext fun j ↦ ?_) htime
    rcases lt_or_ge j N with hj | hj
    · have h := congrFun (congrArg Prod.fst hz) (Fin.castAdd n ⟨j, hj⟩)
      simp only [slotDeriv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Pi.add_apply, Pi.smul_apply,
        spare_castAdd, smul_zero, add_zero] at h
      exact h
    · exact hN' j hj
  exact funext (Fintype.linearIndependent_iff.1 hadm.1 ξ
    (by rwa [he, frameMap_apply] at hzero))

end CobordismGeneral.Shear

namespace CobordismGeneral.Generation

open CobordismGeneral.Shear (Slot lowerTimes slot slotSlope slotFrame IsWindow slot_apply_natAdd
  eq_of_slot_eq injective_slotFrame continuous_slotSlope)

variable {n : ℕ} {Q R P : CriticalData (n + 1) → Prop}

/-- The jet with the differential of the lower times shifted. -/
def shiftJet (z : CriticalJet (n + 1)) (δ : Coord (n + 1) →L[ℝ] Fin n → ℝ) : CriticalJet (n + 1) :=
  (z.1, z.2.1, z.2.2.1 + lowerTimes.comp δ, z.2.2.2)

/-- A condition read after a shift of the differential of the lower times. -/
def shiftSlope (Q : CriticalData (n + 1) → Prop) (δ : Coord (n + 1) →L[ℝ] Fin n → ℝ) :
    CriticalData (n + 1) → Prop :=
  fun J ↦ Q { J with slope := fun v ↦ J.slope v + lowerTimes (δ v) }

/-- Shifting by zero changes nothing. -/
theorem shiftSlope_zero (Q : CriticalData (n + 1) → Prop) : shiftSlope Q 0 = Q := by
  funext J
  simp [shiftSlope]

/-- A shifted condition still reads the cubic term only on the kernel. -/
theorem _root_.CobordismGeneral.IsKernelDetermined.shiftSlope (hQ : IsKernelDetermined Q)
    (δ : Coord (n + 1) →L[ℝ] Fin n → ℝ) : IsKernelDetermined (shiftSlope Q δ) :=
  fun z z' hs h₁ h₂ hk h ↦
    hQ (shiftJet z δ) (shiftJet z' δ) hs h₁ (by simp [shiftJet, h₂]) hk h

variable {N m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- The parameters over which an open condition holds at all critical points form an open set. -/
theorem isOpen_setOf_forall_isCriticalIn {P : σ.family.total → CriticalData (n + 1) → Prop}
    (hP : IsOpen ({z | P z.1 (ofJet z.2.1)} : Set (σ.family.total × SymmetricJet (n + 1))))
    (hker : ∀ p, IsKernelDetermined (P p)) :
    IsOpen {s | ∀ p : σ.family.total, p.1.2 = s → IsCriticalIn (P p) σ p} := by
  have hK : IsCompact ((Subtype.val ⁻¹' criticalPoints σ.family (Fin.last n)) ∩
      {p | IsCriticalIn (P p) σ p}ᶜ) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_criticalPoints σ.family fun i ↦ Fin.le_last i)
      fun p hp ↦ ⟨⟨p, hp.1⟩, rfl⟩).inter_right (isOpen_setOf_isCriticalIn hP hker).isClosed_compl
  convert (hK.image continuous_subtype_val.snd).isClosed.isOpen_compl using 1
  refine Set.ext fun s ↦ ⟨fun h ⟨p, hp, hps⟩ ↦ hp.2 (h p hps), fun h p hps c hc hcrit ↦ ?_⟩
  by_contra hn
  exact h ⟨p, ⟨mem_criticalPoints_of_isFrameChart hc hcrit, fun h' ↦ hn (h' c hc hcrit)⟩, hps⟩

/-- At each point some shift of the lower slopes meets the condition at all critical charts. -/
theorem exists_isCriticalIn_shiftSlope (hR : IsKernelDetermined R)
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → ∃ δ, shiftSlope R δ (ofJet z.1))
    (hσ : HasCriticalPointsIn Q σ) (p : σ.family.total) :
    ∃ δ, IsCriticalIn (shiftSlope R δ) σ p := by
  obtain ⟨X, c, -, hpX, hchart, -, -, hind⟩ := exists_frameCharts σ p
  by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨p, hpX⟩ ξ).2 (Fin.last n)) 0 = 0
  · have h := hσ p _ (hchart ⟨p, hpX⟩) h₀
    rw [criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd] at h
    obtain ⟨δ, hδ⟩ :=
      hne ⟨_, chartJet_symm (hchart ⟨p, hpX⟩).contDiffAt_snd _⟩ h
    refine ⟨δ, fun c' hc' hcrit ↦ (hind ⟨p, hpX⟩ c' hc' hcrit (hR.shiftSlope _)).2 ?_⟩
    rw [criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd]
    exact hδ
  · exact ⟨0, fun c' hc' hcrit ↦ absurd (hind ⟨p, hpX⟩ c' hc' hcrit hR).1 h₀⟩

/-- Small functions into several coordinates with prescribed differentials at given points. -/
theorem exists_fderiv_eq_pi {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {z : ι → E} (hz : Function.Injective z)
    (Λ : ι → E →L[ℝ] Fin n → ℝ) {U : ι → Set E} (hU : ∀ i, U i ∈ 𝓝 (z i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → Fin n → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ ⋃ i, U i ∧
      (∀ y j, |h y j| ≤ ε) ∧ ∀ i, fderiv ℝ h (z i) = Λ i := by
  choose f hf hfs hsupp hsmall hfderiv using fun j : Fin n ↦
    Generic.exists_fderiv_eq_of_injective hz (fun i ↦ (ContinuousLinearMap.proj j).comp (Λ i))
      hU hε
  have hzero : ∀ y ∉ ⋃ j, tsupport (f j), (fun j ↦ f j y) = 0 := fun y hy ↦ funext fun j ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_iUnion.2 ⟨j, h⟩)
  refine ⟨fun y j ↦ f j y, contDiff_pi.2 hf,
    HasCompactSupport.intro (isCompact_iUnion fun j ↦ hfs j) hzero,
    (closure_minimal (fun y (hy : (fun j ↦ f j y) ≠ 0) ↦ by_contra fun h ↦ hy (hzero y h))
      (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport (f j))).trans
        (iUnion_subset hsupp),
    fun y j ↦ hsmall j y, fun i ↦ ?_⟩
  refine HasFDerivAt.fderiv (hasFDerivAt_pi'.2 fun j ↦ ?_)
  rw [← hfderiv j i]
  exact ((hf j).differentiable (by simp) (z i)).hasFDerivAt

/-- The times inside the outer intervals and in none of them form an open set. -/
theorem isOpen_gaps {l : ℕ} (I : IntervalGrid k l) (i : Fin (n + 1)) :
    IsOpen (({z | (I i).lo 0 z.2 < z.1} : Set (ℝ × TopologicalSimplex l)) ∩
      {z | z.1 < (I i).hi (Fin.last (k i)) z.2} ∩
      ⋂ j, {z | z.1 ∈ Icc ((I i).lo j z.2) ((I i).hi j z.2)}ᶜ) :=
  ((isOpen_lt (((I i).continuous_lo 0).comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst (((I i).continuous_hi _).comp continuous_snd))).inter
      (isOpen_iInter_of_finite fun j ↦
        ((isClosed_le (((I i).continuous_lo j).comp continuous_snd) continuous_fst).inter
          (isClosed_le continuous_fst
            (((I i).continuous_hi j).comp continuous_snd))).isOpen_compl)

/-- The slots near that of a point, within a bound in each time, form a neighbourhood. -/
theorem slotBox_mem_nhds (hN : IsChartBound σ.family N) (q : σ.family.total) {r : ℝ} (hr : 0 < r) :
    ({y | (∀ j, |Real.tan (y.1 (Fin.natAdd N j)) - q.1.1.2 (Fin.castSucc j)| < r) ∧
      |y.2 - q.1.1.2 (Fin.last n)| < r} : Set (Slot n N)) ∈
        𝓝 (slot 1 (projLinear (n + 1) (N + n) q.1.1)) := by
  refine (eventually_all.2 fun j ↦ ?_).and ((continuousAt_snd.sub
    continuousAt_const).abs.eventually_lt continuousAt_const
      (by simp [slot, projLinear, hr]))
  have htan : ContinuousAt (fun y : Slot n N ↦ Real.tan (y.1 (Fin.natAdd N j)))
      (slot 1 (projLinear (n + 1) (N + n) q.1.1)) :=
    ContinuousAt.comp (g := Real.tan)
      (Real.continuousAt_tan.2 (by rw [slot_apply_natAdd hN]; exact (Real.cos_arctan_pos _).ne'))
      (by fun_prop)
  refine ((htan.sub continuousAt_const).abs).eventually_lt continuousAt_const ?_
  simp [slot_apply_natAdd hN, Real.tan_arctan, hr]

/-- Every differential at a point is one on the slots read through the slot frame. -/
theorem exists_comp_slotFrame_eq (hN : IsChartBound σ.family N) (q : σ.family.total)
    (δ : Coord (n + 1) →L[ℝ] Fin n → ℝ) :
    ∃ Λ : Slot n N →L[ℝ] Fin n → ℝ, Λ.comp (slotFrame N q.1.1 (value σ q).1) = δ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (slotFrame N q.1.1 (value σ q).1 : Coord (n + 1) →ₗ[ℝ] Slot n N)
    (LinearMap.ker_eq_bot.2 (injective_slotFrame hN q))
  exact ⟨((δ : Coord (n + 1) →ₗ[ℝ] Fin n → ℝ).comp g).toContinuousLinearMap,
    ContinuousLinearMap.ext fun ξ ↦ congrArg δ (DFunLike.congr_fun hg ξ)⟩

/-- **The shear near one parameter.** A function of small values moves only points whose times
stay between the intervals, and shifts the slopes near the parameter into the condition. -/
theorem exists_slopeWindow {l : ℕ} (hQ : ∀ J, Q J → J.IsAllowed l) (hR : IsOpenCondition R)
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → ∃ δ, shiftSlope R δ (ofJet z.1))
    (hσ : HasCriticalPointsIn Q σ) (hN : IsChartBound σ.family N)
    (s₀ : TopologicalSimplex b.len) :
    ∃ (h : Slot n N → Fin n → ℝ) (K : Fin (n + 1) → Set (ℝ × TopologicalSimplex b.len))
      (O : Set (TopologicalSimplex b.len)), (ContDiff ℝ ∞ h ∧ HasCompactSupport h) ∧
      (∀ i, IsCompact (K i) ∧ ∀ z ∈ K i,
        z.1 ∈ Ioo ((σ.family.intervals i).lo 0 z.2)
            ((σ.family.intervals i).hi (Fin.last (k i)) z.2) ∧
          ∀ j, z.1 ∉ Icc ((σ.family.intervals i).lo j z.2) ((σ.family.intervals i).hi j z.2)) ∧
      IsOpen O ∧ s₀ ∈ O ∧ IsWindow σ.family K O h ∧
      ∀ p : σ.family.total, p.1.2 ∈ O → IsCriticalIn (shiftSlope R (slotSlope h σ p)) σ p := by
  classical
  let F : Set σ.family.total :=
    Subtype.val ⁻¹' (criticalPoints σ.family (Fin.last n) ∩ Prod.snd ⁻¹' {s₀})
  have hF : F.Finite :=
    (finite_criticalPoints (fun p c hc h ↦ hQ _ (hσ p c hc h)) s₀).preimage
      Subtype.val_injective.injOn
  have := hF.fintype
  -- the times of these points lie in open sets between the intervals
  let G : Fin (n + 1) → Set (ℝ × TopologicalSimplex b.len) := fun i ↦
    {z | (σ.family.intervals i).lo 0 z.2 < z.1} ∩
      {z | z.1 < (σ.family.intervals i).hi (Fin.last (k i)) z.2} ∩
      ⋂ j, {z | z.1 ∈ Icc ((σ.family.intervals i).lo j z.2) ((σ.family.intervals i).hi j z.2)}ᶜ
  have hG : ∀ i, IsOpen (G i) := isOpen_gaps σ.family.intervals
  let T : Fin (n + 1) → Set (ℝ × TopologicalSimplex b.len) := fun i ↦
    range fun q : F ↦ (q.1.1.1.2 i, s₀)
  have hT : ∀ i, IsCompact (T i) := fun i ↦ (finite_range _).isCompact
  have hTG : ∀ i, T i ⊆ G i := fun i ↦ by
    rintro _ ⟨⟨q, hq, hqs⟩, rfl⟩
    obtain rfl : q.1.2 = s₀ := hqs
    exact ⟨σ.family.isBordismFamily_total.mem_box q.1 q.2 i, mem_iInter.2 fun j ↦
      CobordismLow.Sites.isBetween_of_not_surjects hq.1 (Fin.le_last i) hq.2 j⟩
  choose ε hε hεG using fun i ↦ (hT i).exists_cthickening_subset_open (hG i) (hTG i)
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun i _ ↦ hε i
  have hηG : ∀ i, Metric.cthickening η (T i) ⊆ G i := fun i ↦
    (Metric.cthickening_mono (Finset.inf'_le _ (Finset.mem_univ i)) _).trans (hεG i)
  -- the slots, the wanted differentials and small balls
  let z : F → Slot n N := fun q ↦ slot 1 (projLinear (n + 1) (N + n) q.1.1.1)
  have hz : Function.Injective z := fun q q' h ↦
    Subtype.ext (eq_of_slot_eq hN (q.2.2.trans (Eq.symm q'.2.2)) h)
  choose δ hδ using fun q : F ↦ exists_isCriticalIn_shiftSlope hR.isKernelDetermined hne hσ q.1
  have hΛ := fun q : F ↦ exists_comp_slotFrame_eq hN q.1 (δ q)
  choose Λ hΛ using hΛ
  -- a small function with these differentials, supported near the slots
  let U : F → Set (Slot n N) := fun q ↦ {y |
    (∀ j, |Real.tan (y.1 (Fin.natAdd N j)) - q.1.1.1.2 (Fin.castSucc j)| < η / 2) ∧
      |y.2 - q.1.1.1.2 (Fin.last n)| < η / 2}
  have hU : ∀ q, U q ∈ 𝓝 (z q) := fun q ↦ slotBox_mem_nhds hN q.1 (half_pos hη)
  obtain ⟨h, hh, hhs, hsupp, hsmall, hfderiv⟩ := exists_fderiv_eq_pi hz Λ hU (half_pos hη)
  let O₁ : Set (TopologicalSimplex b.len) := {s | ∀ p : σ.family.total, p.1.2 = s →
    IsCriticalIn (shiftSlope R (slotSlope h σ p)) σ p}
  have hO₁ : IsOpen O₁ := by
    refine isOpen_setOf_forall_isCriticalIn (P := fun p ↦ shiftSlope R (slotSlope h σ p)) ?_
      fun p ↦ hR.isKernelDetermined.shiftSlope _
    have := continuous_slotSlope (σ := σ) hh
    exact hR.isOpen.preimage (f := fun w : σ.family.total × SymmetricJet (n + 1) ↦
      (⟨shiftJet w.2.1 (slotSlope h σ w.1), w.2.2⟩ : SymmetricJet (n + 1)))
      (Continuous.subtype_mk (by unfold shiftJet; fun_prop) _)
  have hs₀ : s₀ ∈ O₁ := fun p hp c hc hcrit ↦ by
    let q : F := ⟨p, mem_criticalPoints_of_isFrameChart hc hcrit, hp⟩
    have e : slotSlope h σ p = δ q := by
      rw [← hΛ q, ← hfderiv q]
      rfl
    rw [e]
    exact hδ q c hc hcrit
  refine ⟨h, fun i ↦ Metric.cthickening η (T i), O₁ ∩ Metric.ball s₀ (η / 2), ⟨hh, hhs⟩,
    fun i ↦ ⟨(hT i).cthickening, fun w hw ↦
      ⟨(hηG i hw).1, fun j ↦ mem_iInter.1 (hηG i hw).2 j⟩⟩,
    hO₁.inter Metric.isOpen_ball, ⟨hs₀, Metric.mem_ball_self (half_pos hη)⟩, ?_,
    fun p hp ↦ hp.1 p rfl⟩
  intro p hp hpO hmem i θ hθ
  obtain ⟨q, h₀, h₁⟩ := mem_iUnion.1 (hsupp hmem)
  refine Metric.mem_cthickening_of_dist_le _ (q.1.1.1.2 i, s₀) _ _ ⟨q, rfl⟩ ?_
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, (Metric.mem_ball.1 hpO.2).le.trans (half_le_self hη.le)⟩
  rw [Real.dist_eq]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [slot, projLinear] using h₁.le.trans (half_le_self hη.le)
  · have h₀' := h₀ j
    rw [slot_apply_natAdd hN ⟨p, hp⟩, Real.tan_arctan] at h₀'
    have hθh : |θ * h (slot 1 (projLinear (n + 1) (N + n) p.1)) j| ≤ η / 2 := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (hsmall _ j)
    rw [Shear.lowerTimes_castSucc, add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)

end CobordismGeneral.Generation
