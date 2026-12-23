import Canon.CobordismGeneral.FramedFunctions.Proofs.Lips.AxisBox
import Canon.CobordismGeneral.FramedFunctions.Proofs.Lips.AxisCoordinates

/-!
# The stage at the lips

Where the exclusion holds below an axis, a move on that axis makes it hold one axis further at
the critical points in a closed set.  The move is supported near those over a compact set of
parameters, outside which nothing was excluded, and is so small that position of the first level
and the exclusion below persist.  After all axes no excluded jet is left.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.treatedProj`: the projection on the treated vectors.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_lips_margin`: what persists.
* `CobordismGeneral.FramedFunctions.Euclidean.exists_lipsStep`: one axis.
* `CobordismGeneral.FramedFunctions.Euclidean.lipsStage`: the stage.
-/

open Set Filter Canon.Bordism
open CobordismLow.DimensionTwo (IsGoodJet isOpen_setOf_isGoodJet isGoodJet_zero_zero)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ} {f : Point (n + 1) l → ℝ} {ω : Label (n + 1) l} {U : Set (Point (n + 1) l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))}

set_option maxSynthPendingDepth 3 in
/-- **What persists.** Position of the first level and the exclusion below an axis at the
critical points in a compact set persist under changes small in first order, with small Hessian
on the treated vectors and small third derivative on the first. -/
theorem exists_lips_margin (hs : IsSetting f ω U O) {C : Set (Point (n + 1) l)}
    (hC : IsCompact C) (hCU : C ⊆ U) {j : ℕ} (hj : 1 ≤ j)
    (hgood : ∀ q ∈ C, fibreDeriv f q = 0 →
      IsPositionedAt f ω 1 q ∧ IsExcludedUpTo (fibreDeriv (fibreDeriv f) q) j)
    {π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} (hπ : ∀ v ∈ flag (n + 1) j, π v = v) :
    ∃ δ > 0, ∀ h : Point (n + 1) l → ℝ, IsSmoothAlongFibres h univ → ∀ q ∈ C,
      ‖fibreDeriv h q‖ ≤ δ → ‖(fibreDeriv (fibreDeriv h) q).comp π‖ ≤ δ →
      |fibreDeriv (fibreDeriv (fibreDeriv h)) q (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)|
        ≤ δ → fibreDeriv (f + h) q = 0 →
      IsPositionedAt (f + h) ω 1 q ∧
        IsExcludedUpTo (fibreDeriv (fibreDeriv (f + h)) q) j := by
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  let Ψ : Point (n + 1) l → ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) × ℝ × ℝ := fun q ↦
    (fibreDeriv f q, fibreDeriv (fibreDeriv f) q,
      fibreDeriv (fibreDeriv (fibreDeriv f)) q e e e, ω q e)
  have h₁ := hs.smooth.fibreDeriv hs.isOpen
  have h₂ := h₁.fibreDeriv hs.isOpen
  have hΨ : ContinuousOn Ψ C :=
    (h₁.continuousOn.prodMk (h₂.continuousOn.prodMk
      ((((h₂.fibreDeriv hs.isOpen).continuousOn.clm_apply continuousOn_const).clm_apply
        continuousOn_const).clm_apply continuousOn_const |>.prodMk
          (hs.continuous_label.clm_apply continuousOn_const)))).mono hCU
  have hopen : IsOpen {z : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) × ℝ × ℝ |
      z.1 ≠ 0 ∨ IsGoodJet 0 (z.2.1 e e) z.2.2.1 z.2.2.2 ∧ IsExcludedUpTo z.2.1 j} := by
    simp only [ofPred_or, ofPred_and]
    refine (isOpen_ne_fun continuous_fst continuous_const).union (.inter ?_ ?_)
    · exact isOpen_setOf_isGoodJet.preimage
        (f := fun z : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
          ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) × ℝ × ℝ ↦
            ((0 : ℝ), z.2.1 e e, z.2.2.1, z.2.2.2)) (by fun_prop)
    · exact (isOpen_setOf_isExcludedUpTo j).preimage (continuous_fst.comp continuous_snd)
  obtain ⟨δ, hδ, hsub⟩ := (hC.image_of_continuousOn hΨ).exists_thickening_subset_open hopen
    (image_subset_iff.2 fun q hq ↦ or_iff_not_imp_left.2 fun h0 ↦
      (hgood q hq (not_not.1 h0)).imp_left isPositionedAt_one_iff_isGoodJet.1)
  refine ⟨δ / 2, half_pos hδ, fun h hh q hq hD hH hT hcrit ↦ ?_⟩
  set P := fibreDeriv (fibreDeriv h) q
  have hqU := hCU hq
  have hh' := hh.mono (subset_univ U)
  have e₁ : fibreDeriv (f + h) q = fibreDeriv f q + fibreDeriv h q :=
    fibreDeriv_add_eqOn hs.smooth hh' hqU
  have e₂ : fibreDeriv (fibreDeriv (f + h)) q = fibreDeriv (fibreDeriv f) q + P :=
    fibreDeriv_two_add_eqOn hs.isOpen hs.smooth hh' hqU
  have e₃ : fibreDeriv (fibreDeriv (fibreDeriv (f + h))) q =
      fibreDeriv (fibreDeriv (fibreDeriv f)) q + fibreDeriv (fibreDeriv (fibreDeriv h)) q :=
    fibreDeriv_three_add_eqOn hs.isOpen hs.smooth hh' hqU
  have hz : (fibreDeriv f q + fibreDeriv h q, fibreDeriv (fibreDeriv f) q + P.comp π,
      fibreDeriv (fibreDeriv (fibreDeriv f)) q e e e +
        fibreDeriv (fibreDeriv (fibreDeriv h)) q e e e, ω q e) ∈
      Metric.thickening δ (Ψ '' C) := by
    refine Metric.mem_thickening_iff.2 ⟨Ψ q, mem_image_of_mem Ψ hq, ?_⟩
    simp only [Ψ, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, sub_self, Prod.norm_mk,
      norm_zero, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hD.trans_lt (half_lt_self hδ), hH.trans_lt (half_lt_self hδ),
      hT.trans_lt (half_lt_self hδ), hδ⟩
  obtain hne | ⟨hjet, hexc⟩ := hsub hz
  · exact absurd (e₁ ▸ hcrit) hne
  refine ⟨isPositionedAt_one_iff_isGoodJet.2 ?_, ?_⟩
  · simpa only [e₂, e₃, add_apply, ContinuousLinearMap.comp_apply, e,
      hπ _ (single_mem_flag hj)] using hjet
  · have : fibreDeriv (fibreDeriv (f + h)) q =
        fibreDeriv (fibreDeriv f) q + P.comp π + (P - P.comp π) := by rw [e₂]; abel
    rw [this]
    exact (isExcludedUpTo_add_iff fun v hv ↦ by simp [hπ v hv]).2 hexc

/-- The projection on the first coordinate and those below `i`. -/
def treatedProj (i : Fin (n + 1)) (hi : i ≠ 0) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  let Φ := axisCoords i hi
  (Φ.symm : (ℝ × (Below i → ℝ)) × (Above i → ℝ) →L[ℝ] Fin (n + 1) → ℝ).comp
    (((ContinuousLinearMap.inl ℝ (ℝ × (Below i → ℝ)) (Above i → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (Below i → ℝ)) (Above i → ℝ))).comp
        (Φ : (Fin (n + 1) → ℝ) →L[ℝ] (ℝ × (Below i → ℝ)) × (Above i → ℝ)))

variable {i : Fin (n + 1)} (hi : i ≠ 0)

/-- The value of the projection on the treated vectors. -/
theorem treatedProj_apply (v : Fin (n + 1) → ℝ) :
    treatedProj i hi v = (axisCoords i hi).symm (inner₁ (axisCoords i hi v).1) :=
  rfl

/-- The projection fixes the block below `i`. -/
theorem treatedProj_eq_self {v : Fin (n + 1) → ℝ} (hv : v ∈ flag (n + 1) i) :
    treatedProj i hi v = v := by
  rw [treatedProj_apply, ContinuousLinearEquiv.symm_apply_eq]
  exact Prod.ext rfl ((mem_flag_iff_axisCoords hi).1 hv).symm

include hi in
/-- At a point of the axis in position with the exclusion below, the cubic term along the first
vector is nonzero and the other treated vectors are positive. -/
theorem cubic_ne_zero_and_pos_of_isAxisPoint
    {p : ((ℝ × (Below i → ℝ)) × (Above i → ℝ)) × stdSimplex ℝ (Fin (l + 1))}
    (hp : IsPositionedAt f ω 1 (axisHomeo hi l p))
    (hexc : IsExcludedUpTo (fibreDeriv (fibreDeriv f) (axisHomeo hi l p)) i)
    (hpt : IsAxisPoint (fun p ↦ f (axisHomeo hi l p)) (axisVec i) p) :
    fibreDeriv (fibreDeriv (fibreDeriv fun p ↦ f (axisHomeo hi l p))) p first first first ≠ 0 ∧
      ∀ w : Below i → ℝ, w ≠ 0 →
        0 < fibreDeriv (fibreDeriv fun p ↦ f (axisHomeo hi l p)) p (inner₁ (0, w))
          (inner₁ (0, w)) := by
  obtain ⟨-, hker⟩ := (isAxisPoint_iff hi).1 hpt
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [isPositionedAt_one_iff_isGoodJet, hker _ (single_mem_flag (by omega)),
      isGoodJet_zero_zero] at hp
    have hc : fibreDeriv (fibreDeriv (fibreDeriv fun p ↦ f (axisHomeo hi l p))) p first first
        first = fibreDeriv (fibreDeriv (fibreDeriv f)) (axisHomeo hi l p)
          ((axisCoords i hi).symm first) ((axisCoords i hi).symm first)
          ((axisCoords i hi).symm first) :=
      cubic_comp_equiv_apply (axisCoords i hi).symm f p first first first
    rw [hc, ← axisCoords_single_zero hi, ContinuousLinearEquiv.symm_apply_apply]
    exact right_ne_zero_of_mul hp.ne'
  · rw [hessian_comp_axisHomeo]
    have h' := (axisCoords i hi).apply_symm_apply (inner₁ ((0 : ℝ), w))
    refine hexc i le_rfl (Nat.one_le_iff_ne_zero.2 fun h ↦ hi (Fin.ext h))
      (fun v hv ↦ hker v (flag_mono (Nat.le_succ _) hv)) _
      ((mem_flag_iff_axisCoords hi).2 (congrArg Prod.snd h')) (congrArg (fun a ↦ a.1.1) h')
      fun h0 ↦ hw ?_
    rw [ContinuousLinearEquiv.symm_apply_eq, map_zero] at h0
    exact congrArg (fun a ↦ a.1.2) h0

/-- A change small in the coordinates of the axis is small in first order, with small Hessian on
the treated vectors and small third derivative on the first. -/
theorem bounds_of_isAxisSmall {η d : ℝ} (hη : 0 ≤ η)
    {g : ((ℝ × (Below i → ℝ)) × (Above i → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hg : IsAxisSmall (axisVec i) η g)
    (hd : η * (1 + ‖(axisCoords i hi : (Fin (n + 1) → ℝ) →L[ℝ]
      (ℝ × (Below i → ℝ)) × (Above i → ℝ))‖) ^ 2 ≤ d) (q : Point (n + 1) l) :
    let h : Point (n + 1) l → ℝ := fun q ↦ g (axisCoords i hi q.1, q.2)
    |h q| ≤ d ∧ ‖fibreDeriv h q‖ ≤ d ∧
      ‖(fibreDeriv (fibreDeriv h) q).comp (treatedProj i hi)‖ ≤ d ∧
      |fibreDeriv (fibreDeriv (fibreDeriv h)) q (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)|
        ≤ d := by
  intro h
  set Φ := axisCoords i hi
  set L := (Φ : (Fin (n + 1) → ℝ) →L[ℝ] (ℝ × (Below i → ℝ)) × (Above i → ℝ))
  have hL : 0 ≤ ‖L‖ := norm_nonneg L
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hηd : η ≤ d := le_trans (le_mul_of_one_le_right hη (by nlinarith)) hd
  refine ⟨(hg.value_le _).trans hηd, ContinuousLinearMap.opNorm_le_bound _ hd0 fun a ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound₂ _ hd0 fun a b ↦ ?_, ?_⟩
  · rw [fibreDeriv_comp_equiv_apply Φ g q a]
    calc ‖fibreDeriv g (Φ q.1, q.2) (Φ a)‖ ≤ η * (‖L‖ * ‖a‖) :=
          ((fibreDeriv g _).le_of_opNorm_le (hg.norm_deriv_le _) _).trans
            (mul_le_mul_of_nonneg_left (L.le_opNorm a) hη)
      _ ≤ η * (1 + ‖L‖) ^ 2 * ‖a‖ := by
          rw [← mul_assoc]
          gcongr
          nlinarith
      _ ≤ d * ‖a‖ := by gcongr
  · rw [ContinuousLinearMap.comp_apply, treatedProj_apply, hessian_comp_equiv_apply Φ g q,
      Φ.apply_symm_apply, Real.norm_eq_abs]
    calc _ ≤ η * ‖(Φ a).1‖ * ‖Φ b‖ := hg.abs_hessian_le _ _ _
      _ ≤ η * (‖L‖ * ‖a‖) * (‖L‖ * ‖b‖) := by
          gcongr
          · exact (norm_fst_le _).trans (L.le_opNorm a)
          · exact L.le_opNorm b
      _ = η * ‖L‖ ^ 2 * ‖a‖ * ‖b‖ := by ring
      _ ≤ d * ‖a‖ * ‖b‖ := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hη) hd
  · rw [cubic_comp_equiv_apply Φ g q, axisCoords_single_zero hi]
    refine (hg.cubic_le (Φ q.1, q.2) (1, 0) (1, 0) (1, 0)).trans ?_
    simpa [Prod.norm_def] using hηd

omit hi

/-- **One axis.** A small change of the family alone keeps the first level in position and makes
the exclusion hold one axis further at the critical points of a closed set. -/
theorem exists_lipsStep (hs : IsSetting f ω U O) {T : Set (Point (n + 1) l)} (hT : IsClosed T)
    {K : Set (stdSimplex ℝ (Fin (l + 1)))} (hK : IsCompact K) (hKO : K ⊆ O) {i : Fin (n + 1)}
    (hi : i ≠ 0)
    (hpos : ∀ q ∈ criticalOn f U, q ∈ T →
      IsPositionedAt f ω 1 q ∧ IsExcludedUpTo (fibreDeriv (fibreDeriv f) q) i)
    (hex : ∀ q ∈ criticalOn f U, q ∈ T → q.2 ∉ K → IsExcludedAt f q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Point (n + 1) l → ℝ) (K' : Set (stdSimplex ℝ (Fin (l + 1)))),
      IsSmallChange U O h 0 ε ∧ IsCompact K' ∧ K' ⊆ O ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T →
        (IsPositionedAt (f + h) ω 1 q ∧
          IsExcludedUpTo (fibreDeriv (fibreDeriv (f + h)) q) (i + 1)) ∧
        (q.2 ∉ K' → IsExcludedAt (f + h) q) := by
  have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 fun h ↦ hi (Fin.ext h)
  let Φ := axisCoords i hi
  let χ := axisHomeo hi l
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between (hs.proper K hKO hK)
    (hs.isOpen.inter (hs.isOpen_params.preimage continuous_snd))
    fun q hq ↦ ⟨hq.1.1, hKO hq.2⟩
  have hC : IsCompact (L ∩ T) := hL.inter_right hT
  have hCU : L ∩ T ⊆ U := fun q hq ↦ (hLU hq.1).1
  obtain ⟨δ, hδ, hmargin⟩ := exists_lips_margin hs hC hCU hi1
    (fun q hq h0 ↦ hpos q ⟨hCU hq, h0⟩ hq.2) fun v hv ↦ treatedProj_eq_self hi hv
  set M := ‖(Φ : (Fin (n + 1) → ℝ) →L[ℝ] (ℝ × (Below i → ℝ)) × (Above i → ℝ))‖
  set η := min ε δ / (1 + M) ^ 2
  have hη : 0 < η := div_pos (lt_min hε hδ) (by positivity)
  have hηM : η * (1 + M) ^ 2 = min ε δ := div_mul_cancel₀ _ (by positivity)
  -- the move in the coordinates of the axis
  have hfχ : IsSmoothAlongFibres (fun p ↦ f (χ p)) (χ ⁻¹' U) :=
    IsSmoothAlongFibres.comp (f := fun p ↦ Φ.symm p.1) hs.smooth
      (IsSmoothAlongFibres.of_contDiff Φ.symm.contDiff) (hs.isOpen.preimage χ.continuous)
      hs.isOpen fun _ hp ↦ hp
  obtain ⟨g, S, hg, hS, hSW, hoff, hmove⟩ := exists_axisMove (hs.isOpen.preimage χ.continuous)
    hfχ (axisVec i) (φ := ContinuousLinearMap.proj (R := ℝ) (⟨i, le_rfl⟩ : Above i))
    (by simp [axisVec]) (isOpen_interior.preimage χ.continuous)
    (preimage_mono fun q hq ↦ (hLU (interior_subset hq)).1) (χ.isCompact_preimage.2 hC)
    (preimage_mono hCU) (ε := η) (fun p hp hpt hng ↦ by
      obtain ⟨hcrit, hker⟩ := (isAxisPoint_iff hi).1 hpt
      have hq : χ p ∈ criticalOn f U := ⟨hCU hp, hcrit⟩
      obtain ⟨hp₁, hp₂⟩ := hpos _ hq hp.2
      have hK' : (χ p).2 ∈ K := by
        by_contra hnK
        exact hng ((isAxisGood_iff hi).2
          (hex _ hq hp.2 hnK (i + 1) (by omega) (by omega) hker))
      exact ⟨hCL ⟨hq, hK'⟩, cubic_ne_zero_and_pos_of_isAxisPoint hi hp₁ hp₂ hpt⟩)
    hη
  let h : Point (n + 1) l → ℝ := fun q ↦ g (Φ q.1, q.2)
  have hh : IsSmoothAlongFibres h univ :=
    IsSmoothAlongFibres.comp (f := fun q : Point (n + 1) l ↦ Φ q.1) hg.smooth
      (IsSmoothAlongFibres.of_contDiff Φ.contDiff) isOpen_univ isOpen_univ fun _ _ ↦ trivial
  have hb := bounds_of_isAxisSmall hi hη.le hg hηM.le
  have hsupp : ∀ q, q ∉ χ '' S → h q = 0 :=
    fun q hq ↦ hoff _ fun hm ↦ hq ⟨_, hm, χ.apply_symm_apply q⟩
  have hSL : χ '' S ⊆ interior L := image_subset_iff.2 hSW
  have hcS : IsCompact (χ '' S) := hS.image χ.continuous
  have hcomp : (fun p ↦ f (χ p) + g p) = fun p ↦ (f + h) (χ p) := funext fun p ↦ by
    change _ = f (χ p) + g (Φ (Φ.symm p.1), p.2)
    rw [Φ.apply_symm_apply]
  have old : ∀ q ∈ criticalOn (f + h) U, q ∉ χ '' S → q ∈ criticalOn f U ∧
      jetAt (f + h) ω q = jetAt f ω q := fun q hq hqS ↦ by
    simpa using mem_criticalOn_and_jetAt_of_notMem (ω := ω) (dω := 0) hcS.isClosed hsupp rfl hq hqS
  refine ⟨h, K ∪ Prod.snd '' L,
    ⟨hh, continuous_const, ⟨χ '' S, hcS, fun q hq ↦ hLU (interior_subset (hSL hq)),
      fun q hq ↦ ⟨hsupp q hq, rfl⟩⟩,
      fun q ↦ ⟨(hb q).1.trans (min_le_left _ _), (hb q).2.1.trans (min_le_left _ _)⟩⟩,
    hK.union (hL.image continuous_snd),
    union_subset hKO (image_subset_iff.2 fun q hq ↦ (hLU hq).2),
    fun q hq hqT ↦ ⟨?_, fun hqK ↦ ?_⟩⟩
  · by_cases hqL : q ∈ L
    · obtain ⟨hp₁, hp₂⟩ := hmargin h hh q ⟨hqL, hqT⟩ ((hb q).2.1.trans (min_le_right _ _))
        ((hb q).2.2.1.trans (min_le_right _ _)) ((hb q).2.2.2.trans (min_le_right _ _)) hq.2
      refine ⟨hp₁, fun j hj hj1 hker u hu hu0 hne ↦ ?_⟩
      rcases hj.eq_or_lt with rfl | hlt
      swap
      · exact hp₂ j (by omega) hj1 hker u hu hu0 hne
      have hm := hmove (χ.symm q) (by simpa using ⟨hqL, hqT⟩)
      rw [hcomp, isAxisPoint_iff, isAxisGood_iff, χ.apply_symm_apply] at hm
      exact hm ⟨hq.2, hker⟩ u hu hu0 hne
    · obtain ⟨hq₀, hjet⟩ := old q hq fun hm ↦ hqL (interior_subset (hSL hm))
      have hnK : q.2 ∉ K := fun hqK ↦ hqL (interior_subset (hCL ⟨hq₀, hqK⟩))
      simp only [jetAt, Prod.mk.injEq] at hjet
      have hE := isExcludedAt_iff.1 (hex q hq₀ hqT hnK)
      unfold IsPositionedAt
      rw [hjet.1, hjet.2.1]
      exact ⟨(hpos q hq₀ hqT).1, hE.mono (by omega)⟩
  · rw [mem_union, not_or] at hqK
    obtain ⟨hq₀, hjet⟩ := old q hq fun hm ↦ hqK.2 ⟨q, interior_subset (hSL hm), rfl⟩
    simp only [jetAt, Prod.mk.injEq] at hjet
    rw [isExcludedAt_iff, hjet.1]
    exact isExcludedAt_iff.1 (hex q hq₀ hqT hqK.1)

/-- **The stage at the lips holds.** -/
theorem lipsStage (n : ℕ) : LipsStage n := by
  intro l f ω U O hs T hT K hK hKO hpos hex ε hε
  have main : ∀ m ≤ n, ∀ ε > 0, ∃ (h : Point (n + 1) l → ℝ)
      (K' : Set (stdSimplex ℝ (Fin (l + 1)))), IsSmallChange U O h 0 ε ∧ IsCompact K' ∧ K' ⊆ O ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T →
        (IsPositionedAt (f + h) ω 1 q ∧
          IsExcludedUpTo (fibreDeriv (fibreDeriv (f + h)) q) (m + 1)) ∧
        (q.2 ∉ K' → IsExcludedAt (f + h) q) := by
    intro m
    induction m with
    | zero => exact fun _ ε hε ↦ ⟨0, K, .zero hε.le, hK, hKO, fun q hq hqT ↦ by
        rw [add_zero] at hq ⊢
        exact ⟨⟨hpos q hq hqT, isExcludedUpTo_one⟩, hex q hq hqT⟩⟩
    | succ m ih =>
      intro hm ε hε
      obtain ⟨h, K', hc, hK', hK'O, hh⟩ := ih (by omega) _ (half_pos hε)
      have hs' : IsSetting (f + h) ω U O := by simpa using hs.change hc
      obtain ⟨h', K'', hc', hK'', hK''O, hh'⟩ := exists_lipsStep hs' hT hK' hK'O
        (i := ⟨m + 1, by omega⟩) (fun h0 ↦ by simpa using congrArg Fin.val h0)
        (fun q hq hqT ↦ (hh q hq hqT).1) (fun q hq hqT ↦ (hh q hq hqT).2) (half_pos hε)
      refine ⟨h + h', K'', ?_, hK'', hK''O, ?_⟩
      · simpa [add_halves] using hc.trans hc'
      · simpa only [add_assoc] using hh'
  obtain ⟨h, K₁, hc, -, -, hh⟩ := main n le_rfl ε hε
  exact ⟨h, 0, hc, fun q hq hqT ↦ by
    simpa using ⟨(hh q hq hqT).1.1, isExcludedAt_iff.2 (hh q hq hqT).1.2⟩⟩

end CobordismGeneral.FramedFunctions.Euclidean
