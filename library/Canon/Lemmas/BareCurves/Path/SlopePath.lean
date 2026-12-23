/-
A path of almost complex structures of the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.Path.CayleyField
import Canon.Lemmas.BareCurves.Path.Slope

/-!
# A path of structures with slopes

Near a knot in the zero section, an almost complex structure of the cotangent bundle of three-space
may be given.  A path of almost complex structures leads from one that is given by a slope to one
that is the given structure near the knot, after the fibres are scaled by a small number.

## Main results

* `BareCurves.exists_isSlopeFamily`: the path.
-/

open Bundle Filter KnotContact Manifold Set SkeinCount Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {W F : Set Phase} {P : Phase → Phase →L[ℝ] Phase} {f χ : ℝ → Phase → ℝ}

/-- Cayley's path from structures with slopes to a compatible structure. -/
private theorem cayley_spec (hW : IsOpen W) (hF : IsClosed F) (hFW : F ⊆ W)
    (hP : ContDiffOn ℝ ∞ P W) (hP' : ∀ q ∈ W, (∀ v, P q (P q v) = -v) ∧
      (∀ v w, phaseForm ![P q v, P q w] = phaseForm ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < phaseForm ![v, P q v])
    (hf : ContDiff ℝ ∞ fun q : ℝ × Phase => f q.1 q.2) (hf0 : ∀ t q, 0 < f t q)
    (hχ : ContDiff ℝ ∞ fun q : ℝ × Phase => χ q.1 q.2) (hχI : ∀ t q, χ t q ∈ Icc (0 : ℝ) 1)
    (hχF : ∀ t, ∀ q ∉ F, χ t q = 0) (t : ℝ) :
    IsSmoothFamily (E := Phase) (X := Phase)
      (fun t q => cayleyPath (E := Phase) (slopeStructure (f t q)) (P q) (χ t q)) t ∧
    phase.IsTamed fun q => cayleyPath (E := Phase) (slopeStructure (f t q)) (P q) (χ t q) := by
  have hs := isSmoothFamily_cayleyPath (E := Phase) (X := Phase)
    (A := fun t q => slopeStructure (f t q)) (B := fun _ q => P q) hW hF hFW
    (isSmoothFamily_of_contDiff (J := fun q => slopeStructure (f q.1 q.2))
      (contDiff_slopeStructure hf fun q => (hf0 q.1 q.2).ne')
      fun q => slopeStructure_slopeStructure (hf0 q.1 q.2).ne')
    (contMDiffOn_endoField (J := fun q => P q.2) (hP.comp contDiffOn_snd fun q hq => hq.2))
    (fun t q hq => ⟨(hP' q hq).1, phaseForm, phaseForm_slopeStructure (hf0 t q).ne',
      fun v => phaseForm_slopeStructure_pos (hf0 t q), (hP' q hq).2⟩)
    (hχ.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)) hχI hχF t
  obtain ⟨O, hO, hJ, -⟩ := id hs
  refine ⟨hs, hJ t (mem_of_mem_nhds hO), fun q v hv => ?_⟩
  by_cases hq : q ∈ W
  · exact (cayleyPath_spec (f := phaseForm) (slopeStructure_slopeStructure (hf0 t q).ne')
      (phaseForm_slopeStructure (hf0 t q).ne') (fun v => phaseForm_slopeStructure_pos (hf0 t q))
      (hP' q hq).1 (hP' q hq).2.1 (hP' q hq).2.2 (hχI t q)).2.2.2.2.1 v hv
  · have h := cayleyPath_zero (slopeStructure (f t q)) (P q)
    rw [← hχF t q fun h => hq (hFW h)] at h
    exact (phaseForm_slopeStructure_pos (hf0 t q) hv).trans_eq
      (congrArg (fun A : Phase →L[ℝ] Phase => phaseForm ![v, A v]) h.symm)

/-- **A path of structures with slopes.**  It begins at one that is given by a slope; its end is,
after a scaling of the fibres, a structure `J'` that is the given one near the knot. -/
theorem exists_isSlopeFamily {K : SpaceKnot} {r κ h : ℝ} (hK : ∀ t, ‖K 0 t‖ < r) (hκ : 0 < κ)
    (hh : 0 < h) {P : Phase → Phase →L[ℝ] Phase} {U : Set Phase} (hU : IsOpen U)
    (hKU : ∀ t, (K 0 t, 0) ∈ U) (hP : ContDiffOn ℝ ∞ P U)
    (hP' : ∀ q ∈ U, (∀ v, P q (P q v) = -v) ∧
      (∀ v w, phaseForm ![P q v, P q w] = phaseForm ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < phaseForm ![v, P q v]) :
    ∃ (J' : EndoField Phase Phase) (f' : Phase → ℝ) (V : Set Phase), IsOpen V ∧
      (∀ t, (K 0 t, 0) ∈ V) ∧ V ⊆ U ∧ (∀ q ∈ V, J' q = P q) ∧
      IsSlopeFamily (fun _ => J') (fun _ => f') r h 1 κ ∧
      ∃ s₀ > (0 : ℝ), ∀ s ∈ Ioc 0 s₀, ∃ (J : ℝ → EndoField Phase Phase) (f : ℝ → Phase → ℝ) (R : ℝ),
        IsSlopeFamily J f r R (κ * h / 4) κ ∧ ContDiff ℝ ∞ (f 0) ∧
        (∀ q, J 0 q = slopeStructure (f 0 q)) ∧
        (∀ q, h ≤ ‖q.2‖ → J 0 q = slopeStructure (κ * ‖q.2‖)) ∧
        ∀ (q v : Phase), (J' (q.1, s • q.2) (show Phase from (v.1, s • v.2)) : Phase) =
          ((J 1 q v : Phase).1, s • (J 1 q v : Phase).2) := by
  obtain ⟨G, hG, hGh, hG0, hGn, hGl⟩ := exists_smoothNorm Space hh
  -- the part where the structure is changed
  let W : Set Phase := U ∩ {q | ‖q.1‖ < r ∧ ‖q.2‖ < h}
  have hW : IsOpen W := hU.inter ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const))
  have hC : IsCompact (range fun t => ((K 0 t, 0) : Phase)) :=
    Function.Periodic.compact_of_continuous (fun t => by rw [K.periodic]) (by positivity)
      ((K.contDiff 0).continuous.prodMk continuous_const)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    𝓘(ℝ, Phase) hW.isClosed_compl hC.isClosed (disjoint_left.2 fun q hq hq' => hq (by
      obtain ⟨t, rfl⟩ := hq'
      exact ⟨hKU t, hK t, by simpa using hh⟩))
  have hχW : tsupport χ ⊆ W := fun q hq => by
    by_contra hqW
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hq
    exact (eventually_nhdsSet_iff_forall.1 hχ0) q hqW
  have hχF : ∀ q ∉ tsupport χ, χ q = 0 := fun q => image_eq_zero_of_notMem_tsupport
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  -- the structure near the knot
  let f' (q : Phase) : ℝ := κ * G q.2 + 1
  have hG' : ∀ y, 0 < G y := fun y => (half_pos hh).trans_le (hG0 y)
  have hf' : ∀ q, 0 < f' q := fun q => add_pos (mul_pos hκ (hG' _)) one_pos
  have hPW := hP.mono (inter_subset_left : W ⊆ U)
  have h1 := cayley_spec hW (isClosed_tsupport χ) hχW hPW (fun q hq => hP' q hq.1)
    (f := fun _ => f') (χ := fun _ => χ)
    (((contDiff_const.mul (hG.comp (contDiff_snd.comp contDiff_snd))).add contDiff_const))
    (fun _ => hf') (hχ.comp contDiff_snd) (fun _ => hχI) (fun _ => hχF)
  obtain ⟨V, hV1, hV, hV2⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hVW : V ⊆ W := fun q hq => hχW (subset_tsupport _ (by
    rw [Function.mem_support, hV2 q hq]
    exact one_ne_zero))
  refine ⟨fun q => cayleyPath (E := Phase) (slopeStructure (f' q)) (P q) (χ q), f', V, hV1,
    fun t => hV ⟨t, rfl⟩, fun q hq => (hVW hq).1, fun q hq => ?_,
    ⟨fun t => (h1 t).1, fun t => (h1 t).2, fun t q hq => ?_, fun t q => ?_, fun t q q' => ?_,
      fun t q hq => ?_⟩, 1, one_pos, fun s hs => ?_⟩
  · obtain ⟨hq1, hq2, hq3⟩ := hP' q (hVW hq).1
    exact (congrArg (cayleyPath (slopeStructure (f' q)) (P q)) (hV2 q hq)).trans
      (cayleyPath_one (f := phaseForm) (slopeStructure_slopeStructure (hf' q).ne')
        (phaseForm_slopeStructure (hf' q).ne') (fun v => phaseForm_slopeStructure_pos (hf' q))
        hq1 hq2 hq3)
  · exact (congrArg (cayleyPath (slopeStructure (f' q)) (P q)) (hχF q fun h =>
      hq.elim (hχW h).2.1.not_ge (hχW h).2.2.not_ge)).trans (cayleyPath_zero _ _)
  · exact le_add_of_nonneg_left (mul_pos hκ (hG' _)).le
  · rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left (hGl _ _) hκ.le
  · have := mul_le_mul_of_nonneg_left (hGn q.2) hκ.le
    have := mul_nonneg hκ.le (norm_nonneg q.2)
    change _ ≤ κ * G q.2 + 1
    linarith
  -- the path
  let S : Phase ≃L[ℝ] Phase := (ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.1.ne'))
  have hS : ∀ q, S q = (q.1, s • q.2) := fun q => rfl
  let θ := Real.smoothTransition
  let f (t : ℝ) (q : Phase) : ℝ := (1 - θ t) * (κ * G q.2) + θ t * (s⁻¹ * f' (S q))
  let B (q : Phase) : Phase →L[ℝ] Phase := S.symm.conjContinuousAlgEquiv (P (S q))
  have hθ : ∀ t, θ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hθ' : ContDiff ℝ ∞ fun q : ℝ × Phase => θ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hB : ∀ q v, S (B q v) = P (S q) (S v) := fun q v => S.apply_symm_apply _
  have hSf : ∀ v w, phaseForm ![S v, S w] = s * phaseForm ![v, w] := fun v w => by
    simp only [phaseForm_apply, liouvillePairing, hS, real_inner_smul_left, mul_sub]
  have hfn : ∀ t q, κ * ‖q.2‖ ≤ f t q := fun t q => by
    have h1 := mul_le_mul_of_nonneg_left (hGn q.2) hκ.le
    have h2 := mul_le_mul_of_nonneg_left (hGn (s • q.2)) hκ.le
    have h3 : κ * ‖q.2‖ ≤ s⁻¹ * f' (S q) := by
      rw [le_inv_mul_iff₀ hs.1]
      rw [norm_smul, Real.norm_of_nonneg hs.1.le] at h2
      change _ ≤ κ * G (s • q.2) + 1
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hθ t).2)
    have h5 := mul_le_mul_of_nonneg_left h3 (hθ t).1
    calc κ * ‖q.2‖ = (1 - θ t) * (κ * ‖q.2‖) + θ t * (κ * ‖q.2‖) := by ring
      _ ≤ _ := add_le_add h4 h5
  have hfm : ∀ t q, κ * h / 4 ≤ f t q := fun t q => by
    have h1 := mul_le_mul_of_nonneg_left (hG0 q.2) hκ.le
    have h2 := mul_le_mul_of_nonneg_left (hG0 (s • q.2)) hκ.le
    have h3 : κ * (h / 2) ≤ s⁻¹ * f' (S q) :=
      (h2.trans (le_add_of_nonneg_right zero_le_one)).trans
        (le_mul_of_one_le_left (hf' (S q)).le ((one_le_inv₀ hs.1).2 hs.2))
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hθ t).2)
    have h5 := mul_le_mul_of_nonneg_left h3 (hθ t).1
    calc κ * h / 4 ≤ κ * (h / 2) := by linarith [mul_pos hκ hh]
      _ = (1 - θ t) * (κ * (h / 2)) + θ t * (κ * (h / 2)) := by ring
      _ ≤ _ := add_le_add h4 h5
  have hf0 : ∀ t q, 0 < f t q := fun t q => (by positivity : 0 < κ * h / 4).trans_le (hfm t q)
  have h2 := cayley_spec (hW.preimage S.continuous) ((isClosed_tsupport χ).preimage S.continuous)
    (preimage_mono hχW) (P := B)
    (contDiffOn_const.clm_comp ((hPW.comp S.contDiff.contDiffOn fun _ h => h).clm_comp
      contDiffOn_const)) (fun q hq => by
        obtain ⟨hq1, hq2, hq3⟩ := hP' (S q) hq.1
        refine ⟨fun v => S.injective ?_, fun v w => mul_left_cancel₀ hs.1.ne' ?_, fun v hv =>
          pos_of_mul_pos_right ?_ hs.1.le⟩
        · rw [hB, hB, hq1, map_neg]
        · rw [← hSf, ← hSf, hB, hB, hq2]
        · rw [← hSf, hB]
          exact hq3 _ (S.map_ne_zero_iff.2 hv)) (f := f) (χ := fun t q => θ t * χ (S q))
      (((contDiff_const.sub hθ').mul (contDiff_const.mul (hG.comp (contDiff_snd.comp
        contDiff_snd)))).add (hθ'.mul (contDiff_const.mul ((contDiff_const.mul (hG.comp
          (contDiff_snd.comp (S.contDiff.comp contDiff_snd)))).add contDiff_const)))) hf0
      (hθ'.mul (hχ.comp (S.contDiff.comp contDiff_snd)))
      (fun t q => ⟨mul_nonneg (hθ t).1 (hχI _).1, mul_le_one₀ (hθ t).2 (hχI _).1 (hχI _).2⟩)
      (fun t q hq => by rw [hχF _ hq, mul_zero])
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero
  have hf1 : f 0 = fun q => κ * G q.2 := funext fun q => by simp only [f, hθ0]; ring
  have hJ0 (q : Phase) : cayleyPath (E := Phase) (slopeStructure (f 0 q)) (B q) (θ 0 * χ (S q)) =
      slopeStructure (f 0 q) := by
    rw [hθ0, zero_mul]
    exact cayleyPath_zero _ _
  refine ⟨fun t q => cayleyPath (E := Phase) (slopeStructure (f t q)) (B q) (θ t * χ (S q)), f,
    s⁻¹ * h, ⟨fun t => (h2 t).1, fun t => (h2 t).2, fun t q hq => ?_, hfm, fun t q q' => ?_,
      fun t q _ => ?_⟩, hf1 ▸ contDiff_const.mul (hG.comp contDiff_snd), hJ0, fun q hq => ?_,
        fun q v => ?_⟩
  · have h3 : χ (S q) = 0 := hχF _ fun h => by
      refine hq.elim (hχW h).2.1.not_ge fun h4 => (hχW h).2.2.not_ge ?_
      rwa [hS, norm_smul, Real.norm_of_nonneg hs.1.le, ← inv_mul_le_iff₀ hs.1]
    exact (congrArg (cayleyPath (slopeStructure (f t q)) (B q)) (by rw [h3, mul_zero])).trans
      (cayleyPath_zero _ _)
  · have h3 : f t q - f t q' = (1 - θ t) * κ * (G q.2 - G q'.2) +
        θ t * κ * s⁻¹ * (G (s • q.2) - G (s • q'.2)) := by
      simp only [f, f', hS]
      ring
    have h4 := hGl (s • q.2) (s • q'.2)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.1.le] at h4
    have h5 := mul_nonneg (sub_nonneg.2 (hθ t).2) hκ.le
    have h6 := mul_nonneg (mul_nonneg (hθ t).1 hκ.le) (inv_nonneg.2 hs.1.le)
    calc |f t q - f t q'| ≤ (1 - θ t) * κ * |G q.2 - G q'.2| +
          θ t * κ * s⁻¹ * |G (s • q.2) - G (s • q'.2)| := by
          rw [h3]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul ((1 - θ t) * κ), abs_mul (θ t * κ * s⁻¹), abs_of_nonneg h5, abs_of_nonneg h6]
      _ ≤ (1 - θ t) * κ * ‖q.2 - q'.2‖ + θ t * κ * s⁻¹ * (s * ‖q.2 - q'.2‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hGl _ _) h5) (mul_le_mul_of_nonneg_left h4 h6)
      _ = κ * ‖q.2 - q'.2‖ := by
          have := hs.1.ne'
          field_simp
          ring
  · refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hfn t q)
    exact half_le_self hκ.le
  · rw [← hGh _ hq]
    exact (hJ0 q).trans (congrArg slopeStructure (congrFun hf1 q))
  · have h3 : θ 1 = 1 := Real.smoothTransition.one
    have h4 : S.symm.conjContinuousAlgEquiv (slopeStructure (f' (S q))) =
        slopeStructure (f 1 q) := by
      refine ContinuousLinearMap.ext fun v => S.injective ?_
      have h5 : f 1 q = s⁻¹ * f' (S q) := by simp only [f, h3]; ring
      refine (S.apply_symm_apply (slopeStructure (f' (S q)) (S v))).trans ?_
      rw [h5, hS (slopeStructure _ v), hS v, slopeStructure_apply, slopeStructure_apply, smul_neg,
        smul_smul, smul_smul, mul_inv, inv_inv, mul_inv_cancel_left₀ hs.1.ne', mul_comm s]
    have h5 := cayleyPath_map S.symm (slopeStructure (f' (S q))) (P (S q)) (χ (S q)) (S v)
    rw [h4, S.symm_apply_apply] at h5
    have h6 : cayleyPath (slopeStructure (f' (S q))) (P (S q)) (χ (S q)) (S v) =
        S (cayleyPath (slopeStructure (f 1 q)) (B q) (θ 1 * χ (S q)) v) := by
      rw [h3, one_mul, h5, S.apply_symm_apply]
    exact h6.trans (hS _)

end BareCurves
