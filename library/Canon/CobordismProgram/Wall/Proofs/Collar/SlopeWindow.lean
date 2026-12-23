import Canon.CobordismGeneral.Generation.Proofs.Slopes.Window
import Canon.CobordismProgram.Wall.Proofs.Collar.SlotShear
import Canon.CobordismProgram.Wall.Proofs.Collar.WallCentres
import Canon.CobordismProgram.Wall.Proofs.Relative.Hyperplane

/-!
# The shear near one parameter, along a collar

At the finitely many centres on the wall of a collared member the differential of the lower times
may be shifted at will among the shifts which vanish along the collar, by one function of small
values which ignores the collar.  Where a condition on data is open the same shear meets it at the
centres on the wall over all nearby parameters.

## Main results

* `CobordismProgram.Collar.exists_wallSlopeWindow`: the shear near one parameter.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismGeneral (CriticalData SymmetricJet labelType IsOpenCondition IsCriticalIn ofJet
  frameMap_apply)
open CobordismGeneral.Generation (Coord shiftSlope shiftJet exists_fderiv_eq_pi
  exists_comp_slotFrame_eq slotBox_mem_nhds isOpen_gaps isOpen_setOf_forall_isCriticalIn)
open CobordismGeneral.Shear (Slot slot slotSlope slotFrame slotDeriv IsWindow slot_apply_natAdd
  eq_of_slot_eq continuous_slotSlope spreadForm)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

open CobordismLow

variable {n N m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- Over a collar the slot moves to first order along the coordinate of the first position. -/
theorem slotFrame_single_last (hcol : HasCollar σ) (q : σ.family.total) (h0 : q.1.1.1 0 = 0) :
    ∃ c > (0 : ℝ), slotFrame (N + 1) q.1.1 (Opens.value σ q).1 (Pi.single (Fin.last n) 1) =
      c • ((Pi.single (wallIdx n N) 1, 0) : Slot n (N + 1)) := by
  obtain ⟨c, hc, hframe⟩ := hcol.frame_normal q h0
  refine ⟨c, hc, ?_⟩
  have he : CobordismGeneral.frameMap (Opens.value σ q).1 (Pi.single (Fin.last n) 1) =
      ((Pi.single 0 c, 0) : Bordism.Ambient (n + 1)) := by
    rw [← hframe]
    simp [frameMap_apply, Pi.single_apply, ite_smul]
  set v := projLinear (n + 1) (N + 1 + n) ((Pi.single 0 c, 0) : Bordism.Ambient (n + 1))
  have hspread : spreadForm (projLinear (n + 1) (N + 1 + n) q.1.1) v = 0 :=
    funext fun j ↦ by simp [spreadForm, show v.2 = 0 from rfl]
  rw [slotFrame, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he]
  have e : slotDeriv 1 (projLinear (n + 1) (N + 1 + n) q.1.1) v = (v.1, v.2 (Fin.last n)) := by
    simp [slotDeriv, hspread]
  rw [e]
  refine Prod.ext (funext fun i ↦ ?_) (by simp [v, projLinear])
  rcases eq_or_ne i (wallIdx n N) with rfl | hi
  · simp [v, projLinear]
  · have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [v, projLinear, hi, hi0]

variable {l : ℕ} {Q R : CriticalData (n + 1) → Prop}

/-- **The shear near one parameter along a collar.** A function of small values which ignores the
collar moves only points whose times stay between the intervals, and shifts the slopes at the
centres on the wall near the parameter into the condition. -/
theorem exists_wallSlopeWindow (hQ : ∀ J, Q J → J.IsAllowed l) (hR : IsOpenCondition R)
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → Relative.IsWallSplit (ofJet z.1) →
      ∃ δ, δ (Pi.single (Fin.last n) 1) = 0 ∧ shiftSlope R δ (ofJet z.1))
    (hcol : HasCollar σ) (hσ : ∀ q, Relative.atWall (IsCriticalIn Q) σ q)
    (hsplit : ∀ q, Relative.atWall (IsCriticalIn Relative.IsWallSplit) σ q)
    (hN : IsChartBound σ.family (N + 1)) (s₀ : Canon.TopologicalSimplex b.len) :
    ∃ (h : Slot n (N + 1) → Fin n → ℝ)
      (K : Fin (n + 1) → Set (ℝ × Canon.TopologicalSimplex b.len))
      (O : Set (Canon.TopologicalSimplex b.len)), (ContDiff ℝ ∞ h ∧ HasCompactSupport h) ∧
      IsCollarInvariant h ∧
      (∀ i, IsCompact (K i) ∧ ∀ z ∈ K i,
        z.1 ∈ Ioo ((σ.family.intervals i).lo 0 z.2)
            ((σ.family.intervals i).hi (Fin.last (k i)) z.2) ∧
          ∀ j, z.1 ∉ Icc ((σ.family.intervals i).lo j z.2) ((σ.family.intervals i).hi j z.2)) ∧
      IsOpen O ∧ s₀ ∈ O ∧ IsWindow σ.family K O h ∧
      ∀ p : σ.family.total, p.1.2 ∈ O →
        Relative.atWall (IsCriticalIn (shiftSlope R (slotSlope h σ p))) σ p := by
  classical
  let F : Set σ.family.total := Subtype.val ⁻¹'
    (({z | z ∈ criticalPoints σ.family (Fin.last n) ∧ z.1.1 0 = 0} :
        Set (Point (n + 1) b.len)) ∩ Prod.snd ⁻¹' {s₀})
  have hF : F.Finite :=
    (finite_wallCentres (fun q h0 c hc h ↦ hQ _ (hσ q h0 c hc h)) s₀).preimage
      Subtype.val_injective.injOn
  have := hF.fintype
  -- the times of these points lie in open sets between the intervals
  let G : Fin (n + 1) → Set (ℝ × Canon.TopologicalSimplex b.len) := fun i ↦
    {z | (σ.family.intervals i).lo 0 z.2 < z.1} ∩
      {z | z.1 < (σ.family.intervals i).hi (Fin.last (k i)) z.2} ∩
      ⋂ j, {z | z.1 ∈ Icc ((σ.family.intervals i).lo j z.2) ((σ.family.intervals i).hi j z.2)}ᶜ
  have hG : ∀ i, IsOpen (G i) := isOpen_gaps σ.family.intervals
  let T : Fin (n + 1) → Set (ℝ × Canon.TopologicalSimplex b.len) := fun i ↦
    range fun q : F ↦ (q.1.1.1.2 i, s₀)
  have hT : ∀ i, IsCompact (T i) := fun i ↦ (finite_range _).isCompact
  have hTG : ∀ i, T i ⊆ G i := fun i ↦ by
    rintro _ ⟨⟨q, hq, hqs⟩, rfl⟩
    obtain rfl : q.1.2 = s₀ := hqs
    exact ⟨σ.family.isBordismFamily_total.mem_box q.1 q.2 i, mem_iInter.2 fun j ↦
      CobordismLow.Sites.isBetween_of_not_surjects hq.1.1 (Fin.le_last i) hq.1.2 j⟩
  choose ε hε hεG using fun i ↦ (hT i).exists_cthickening_subset_open (hG i) (hTG i)
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun i _ ↦ hε i
  have hηG : ∀ i, Metric.cthickening η (T i) ⊆ G i := fun i ↦
    (Metric.cthickening_mono (Finset.inf'_le _ (Finset.mem_univ i)) _).trans (hεG i)
  -- the slots and the wanted differentials, none along the collar
  let z : F → Slot n (N + 1) := fun q ↦ slot 1 (projLinear (n + 1) (N + 1 + n) q.1.1.1)
  have hz : Function.Injective z := fun q q' h ↦
    Subtype.ext (eq_of_slot_eq hN (q.2.2.trans (Eq.symm q'.2.2)) h)
  have hz0 : ∀ q : F, (z q).1 (wallIdx n N) = 0 := fun q ↦ by
    have : q.1.1.1.1 0 = 0 := q.2.1.2
    simpa [z, slot, projLinear, CobordismGeneral.Shear.spare_castAdd] using this
  have hδ : ∀ q : F, ∃ δ, δ (Pi.single (Fin.last n) 1) = 0 ∧
      IsCriticalIn (shiftSlope R δ) σ q.1 := fun q ↦ by
    obtain ⟨X, c, -, hpX, hchart, -, -, hind⟩ := CobordismGeneral.exists_frameCharts σ q.1
    by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨q.1, hpX⟩ ξ).2 (Fin.last n)) 0 = 0
    · have h₁ := hσ q.1 q.2.1.2 _ (hchart ⟨q.1, hpX⟩) h₀
      have h₂ := hsplit q.1 q.2.1.2 _ (hchart ⟨q.1, hpX⟩) h₀
      rw [CobordismGeneral.criticalData_eq_ofJet (hchart ⟨q.1, hpX⟩).contDiffAt_snd] at h₁ h₂
      obtain ⟨δ, hδ₀, hδ⟩ :=
        hne ⟨_, CobordismGeneral.chartJet_symm (hchart ⟨q.1, hpX⟩).contDiffAt_snd _⟩ h₁ h₂
      refine ⟨δ, hδ₀, fun c' hc' hcrit ↦
        (hind ⟨q.1, hpX⟩ c' hc' hcrit (hR.isKernelDetermined.shiftSlope _)).2 ?_⟩
      rw [CobordismGeneral.criticalData_eq_ofJet (hchart ⟨q.1, hpX⟩).contDiffAt_snd]
      exact hδ
    · exact ⟨0, rfl, fun c' hc' hcrit ↦
        absurd (hind ⟨q.1, hpX⟩ c' hc' hcrit hR.isKernelDetermined).1 h₀⟩
  choose δ hδ₀ hδ using hδ
  choose Λ hΛ using fun q : F ↦ exists_comp_slotFrame_eq hN q.1 (δ q)
  have hΛ₀ : ∀ q : F, (Λ q).comp (wallSlotPart n N) = Λ q := fun q ↦ by
    obtain ⟨c, hc, he⟩ := slotFrame_single_last (N := N) hcol q.1 q.2.1.2
    have h := DFunLike.congr_fun (hΛ q) (Pi.single (Fin.last n) 1)
    rw [ContinuousLinearMap.comp_apply, he, map_smul, hδ₀, smul_eq_zero] at h
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, wallSlotPart, _root_.sub_apply, map_sub,
      ContinuousLinearMap.smulRight_apply, map_smul, h.resolve_left hc.ne', smul_zero, sub_zero]
    rfl
  -- a small function with these differentials, supported near the slots, read along the collar
  let U : F → Set (Slot n (N + 1)) := fun q ↦ {y |
    (∀ j, |Real.tan (y.1 (Fin.natAdd (N + 1) j)) - q.1.1.1.2 (Fin.castSucc j)| < η / 4) ∧
      |y.2 - q.1.1.1.2 (Fin.last n)| < η / 4}
  have hU : ∀ q, U q ∈ 𝓝 (z q) := fun q ↦ slotBox_mem_nhds hN q.1 (by positivity)
  obtain ⟨h₁, hh₁, hh₁s, hsupp₁, hsmall₁, hfderiv₁⟩ := exists_fderiv_eq_pi hz Λ hU (half_pos hη)
  obtain ⟨r, hr, hrη⟩ : ∃ r > 0, r ^ 2 ≤ η / 4 :=
    ⟨Real.sqrt (η / 4), Real.sqrt_pos.2 (by positivity), (Real.sq_sqrt (by positivity)).le⟩
  obtain ⟨h, hh, hinv, hsupp, hsmall, hfderiv⟩ := exists_isCollarInvariant hh₁ hh₁s hr
  let P : σ.family.total → CriticalData (n + 1) → Prop := fun p J ↦
    p.1.1.1 0 ≠ 0 ∨ shiftSlope R (slotSlope h σ p) J
  let O₁ : Set (Canon.TopologicalSimplex b.len) :=
    {s | ∀ p : σ.family.total, p.1.2 = s → IsCriticalIn (P p) σ p}
  have hO₁ : IsOpen O₁ := by
    refine isOpen_setOf_forall_isCriticalIn (P := P) ?_ fun p ↦ ?_
    · have := continuous_slotSlope (σ := σ) hh.1
      have hopen : IsOpen ({w | shiftSlope R (slotSlope h σ w.1) (ofJet w.2.1)} :
          Set (σ.family.total × SymmetricJet (n + 1))) :=
        hR.isOpen.preimage (f := fun w : σ.family.total × SymmetricJet (n + 1) ↦
          (⟨shiftJet w.2.1 (slotSlope h σ w.1), w.2.2⟩ : SymmetricJet (n + 1)))
          (Continuous.subtype_mk (by unfold shiftJet; fun_prop) _)
      exact (isOpen_ne_fun ((continuous_apply 0).comp
        continuous_fst.subtype_val.fst.fst) continuous_const).union hopen
    · exact fun z z' hs h₁ h₂ hc ↦
        Or.imp id ((hR.isKernelDetermined.shiftSlope _) z z' hs h₁ h₂ hc)
  have hs₀ : s₀ ∈ O₁ := fun p hp c hc hcrit ↦ by
    by_cases h0 : p.1.1.1 0 = 0
    · let q : F := ⟨p, ⟨CobordismGeneral.mem_criticalPoints_of_isFrameChart hc hcrit, h0⟩, hp⟩
      have e : slotSlope h σ p = δ q := by
        rw [← hΛ q]
        show (fderiv ℝ h (z q)).comp _ = _
        rw [hfderiv _ (hz0 q), hfderiv₁, hΛ₀]
      exact Or.inr (by rw [e]; exact hδ q c hc hcrit)
    · exact Or.inl h0
  refine ⟨h, fun i ↦ Metric.cthickening η (T i), O₁ ∩ Metric.ball s₀ (η / 2), hh, hinv,
    fun i ↦ ⟨(hT i).cthickening, fun w hw ↦
      ⟨(hηG i hw).1, fun j ↦ mem_iInter.1 (hηG i hw).2 j⟩⟩,
    hO₁.inter Metric.isOpen_ball, ⟨hs₀, Metric.mem_ball_self (half_pos hη)⟩, ?_,
    fun p hp h0 c hc hcrit ↦ (hp.1 p rfl c hc hcrit).resolve_left (not_not.2 h0)⟩
  intro p hp hpO hmem i θ hθ
  obtain ⟨hy0, hy⟩ := hsupp _ hmem
  obtain ⟨q, h₀', h₁'⟩ := mem_iUnion.1 (hsupp₁ hy)
  refine Metric.mem_cthickening_of_dist_le _ (q.1.1.1.2 i, s₀) _ _ ⟨q, rfl⟩ ?_
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, (Metric.mem_ball.1 hpO.2).le.trans (half_le_self hη.le)⟩
  set y := slot 1 (projLinear (n + 1) (N + 1 + n) p.1) with hydef
  rw [Real.dist_eq]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hsq : y.1 (wallIdx n N) ^ 2 ≤ η / 4 :=
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hy0 2)).trans hrη
    have hlast : y.2 = p.1.2 (Fin.last n) := rfl
    simp only [wallSlot, hlast] at h₁'
    simp only [CobordismGeneral.Shear.lowerTimes_last, mul_zero, add_zero]
    rw [abs_le]
    rw [abs_lt] at h₁'
    constructor <;> nlinarith [h₁'.1, h₁'.2, hsq, sq_nonneg (y.1 (wallIdx n N))]
  · have hj := h₀' j
    have hne : Fin.natAdd (N + 1) j ≠ wallIdx n N := fun e ↦ by
      have := congrArg Fin.val e
      simp at this
    rw [show (wallSlot y).1 (Fin.natAdd (N + 1) j) = y.1 (Fin.natAdd (N + 1) j) from
      Function.update_of_ne hne _ _, hydef, slot_apply_natAdd hN ⟨p, hp⟩, Real.tan_arctan] at hj
    have hθh : |θ * h y j| ≤ η / 2 := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans ((hsmall y j).trans (hsmall₁ _ j))
    rw [CobordismGeneral.Shear.lowerTimes_castSucc, add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)

end CobordismProgram.Collar
