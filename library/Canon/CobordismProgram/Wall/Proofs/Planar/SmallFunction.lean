import Canon.Lemmas.CobordismLow.SmoothSeparation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Separation.Profinite

/-!
# Small functions with a large derivative along a field on a compact set

On a compact subset of a hyperplane of a finite-dimensional space let a field be given whose
points of tangency to the hyperplane form a totally disconnected set without zeros.  Then smooth
functions of arbitrarily small values have derivatives along the field as large as wanted: near
the points of tangency sums of linear forms cut off on small pieces, elsewhere a steep function of
the distance to the hyperplane with the sign of the field.

## Main results

* `CobordismProgram.Walls.exists_small_fderiv_ge`.
-/

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace CobordismProgram.Walls

/-- A finite clopen partition subordinate to an open cover of a compact totally disconnected
Hausdorff space. -/
theorem exists_clopen_partition {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [TotallyDisconnectedSpace Z] (W : Z → Set Z) (hW : ∀ z, IsOpen (W z)) (hz : ∀ z, z ∈ W z) :
    ∃ (n : ℕ) (c : Fin n → Z) (P : Fin n → Set Z), (∀ i, IsClopen (P i) ∧ P i ⊆ W (c i)) ∧
      ∀ z, ∃! i, z ∈ P i := by
  choose U hU hzU hUW using fun z ↦ compact_exists_isClopen_in_isOpen (hW z) (hz z)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun z ↦ (hU z).isOpen)
    fun z _ ↦ mem_iUnion.2 ⟨z, hzU z⟩
  let c : Fin t.card → Z := fun i ↦ (t.equivFin.symm i : Z)
  refine ⟨t.card, c, fun i ↦ U (c i) \ ⋃ j, ⋃ (_ : j < i), U (c j), fun i ↦
    ⟨(hU _).diff (isClopen_iUnion_of_finite fun j ↦ isClopen_iUnion_of_finite fun _ ↦ hU _),
      sdiff_subset.trans (hUW _)⟩, fun z ↦ ?_⟩
  classical
  have hex : ∃ i, z ∈ U (c i) := by
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact ⟨t.equivFin ⟨w, hw⟩, by simpa [c] using hzw⟩
  refine ⟨Fin.find _ hex, ⟨Fin.find_spec hex, ?_⟩, fun i hi ↦ ?_⟩
  · simp only [mem_iUnion, not_exists]
    exact fun j hj hzj ↦ Fin.find_min hex hj hzj
  · refine le_antisymm (not_lt.1 fun hlt ↦ hi.2 ?_) (not_lt.1 fun hlt ↦ ?_)
    · exact mem_iUnion₂.2 ⟨_, hlt, Fin.find_spec hex⟩
    · exact Fin.find_min hex hlt hi.1

variable {C E : Type*} [TopologicalSpace C] [CompactSpace C] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f V : C → E}

/-- Near the points of tangency: a small function with a derivative above a number there. -/
theorem exists_small_fderiv_gt_of_tangent (hf : Continuous f) (hinj : Injective f)
    (hV : Continuous V) (φ : E →L[ℝ] ℝ) (hZ : IsTotallyDisconnected {c | φ (V c) = 0})
    (hne : ∀ c, φ (V c) = 0 → V c ≠ 0) {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, |h y| ≤ δ) ∧
      ∀ c, φ (V c) = 0 → M < fderiv ℝ h (f c) (V c) := by
  have : T2Space C := T2Space.of_injective_continuous hinj hf
  let Z := {c : C // φ (V c) = 0}
  have : CompactSpace Z := isCompact_iff_compactSpace.1
    (isClosed_eq (φ.continuous.comp hV) continuous_const).isCompact
  have : TotallyDisconnectedSpace Z := totallyDisconnectedSpace_subtype_iff.2 hZ
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let q : Z → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun z ↦ e (V z.1)
  have hq : Continuous q := e.continuous.comp (hV.comp continuous_subtype_val)
  obtain ⟨μ, hμ, hμq⟩ : ∃ μ > (0 : ℝ), ∀ z ∈ (univ : Set Z), μ ≤ ⟪q z, q z⟫ :=
    isCompact_univ.exists_forall_le' (hq.inner hq).continuousOn fun z _ ↦
      real_inner_self_pos.2 fun h ↦ hne z.1 z.2 (e.map_eq_zero_iff.1 h)
  obtain ⟨B, hB⟩ := (isCompact_range hq.norm).bddAbove
  let eL : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := e
  let B' : ℝ := max B 0 * ‖eL‖
  have hB' : 0 ≤ B' := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  let a : ℝ := 2 * (M + 1) / μ
  have ha : 0 < a := by positivity
  let η : ℝ := δ / (2 * (a * B' + 1))
  have hη : 0 < η := by positivity
  obtain ⟨n, z, P, hP, hpart⟩ := exists_clopen_partition
    (fun z ↦ {z' : Z | μ / 2 < ⟪q z, q z'⟫ ∧ dist (f z'.1) (f z.1) < η})
    (fun z ↦ (isOpen_lt (f := fun _ : Z ↦ μ / 2) (g := fun z' ↦ ⟪q z, q z'⟫) continuous_const
      (continuous_const.inner hq)).inter (isOpen_lt (f := fun z' : Z ↦ dist (f z'.1) (f z.1))
        (g := fun _ ↦ η) ((hf.comp continuous_subtype_val).dist continuous_const)
          continuous_const))
    fun z ↦ ⟨by linarith [hμq z (mem_univ z)], by simpa using hη⟩
  let g : Z → E := fun w ↦ f w.1
  have hg : Continuous g := hf.comp continuous_subtype_val
  have hsep : ∀ i, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ EqOn χ 0 (g '' (P i)ᶜ ∪ (Metric.ball (g (z i)) η)ᶜ)
      ∧ EqOn χ 1 (g '' P i) ∧ ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    refine CobordismLow.exists_smooth_separating
      ((((hP i).1.compl.isClosed.isCompact).image hg).isClosed.union
        Metric.isOpen_ball.isClosed_compl) ((hP i).1.isClosed.isCompact.image hg).isClosed ?_
    rw [disjoint_right]
    rintro _ ⟨w, hw, rfl⟩ (⟨w', hw', he⟩ | hball)
    · exact hw' (Subtype.ext (hinj he) ▸ hw)
    · exact hball ((hP i).2 hw).2
  choose χ hχs hχ0 hχ1 hχI using hsep
  let Lam : Fin n → E →L[ℝ] ℝ := fun i ↦ a • (innerSL ℝ (q (z i))).comp eL
  let S : E → ℝ := fun y ↦ ∑ i, χ i y
  let num : E → ℝ := fun y ↦ ∑ i, χ i y * (Lam i y - Lam i (g (z i)))
  let D : E → ℝ := fun y ↦ (S y - 1) ^ 2 + 1
  have hD : ∀ y, 0 < D y := fun y ↦ by positivity
  refine ⟨fun y ↦ num y * (D y)⁻¹, (ContDiff.sum fun i _ ↦ (hχs i).mul
      ((Lam i).contDiff.sub contDiff_const)).mul
        ((((ContDiff.sum fun i _ ↦ hχs i).sub contDiff_const).pow 2 |>.add contDiff_const).inv
          fun y ↦ (hD y).ne'), fun y ↦ ?_, fun c hc ↦ ?_⟩
  · have hnum : |num y| ≤ S y * (a * B' * η) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hχI i y).1]
      by_cases hy : y ∈ Metric.ball (g (z i)) η
      · refine mul_le_mul_of_nonneg_left ?_ (hχI i y).1
        rw [← map_sub]
        change |a * ⟪q (z i), e (y - g (z i))⟫| ≤ _
        rw [abs_mul, abs_of_pos ha, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) ha.le
        refine (mul_le_mul_of_nonneg_left (eL.le_opNorm _) (norm_nonneg _)).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul (mul_le_mul_of_nonneg_right ((hB ⟨_, rfl⟩).trans (le_max_left _ _))
          (norm_nonneg _)) ?_ (norm_nonneg _) hB'
        exact (mem_ball_iff_norm.1 hy).le
      · simp [hχ0 i (Or.inr hy)]
    have hS : 0 ≤ S y := Finset.sum_nonneg fun i _ ↦ (hχI i y).1
    change |num y * (D y)⁻¹| ≤ δ
    rw [abs_mul, abs_of_pos (inv_pos.2 (hD y)), ← div_eq_mul_inv, div_le_iff₀ (hD y)]
    have h₁ : S y ≤ 2 * D y := by nlinarith [sq_nonneg (S y - 5 / 4)]
    have h₂ : 2 * (a * B' * η) ≤ δ := by
      rw [show 2 * (a * B' * η) = δ * (a * B' / (a * B' + 1)) by simp only [η]; field_simp]
      exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (le_add_of_nonneg_right
        zero_le_one))
    calc |num y| ≤ S y * (a * B' * η) := hnum
      _ ≤ 2 * D y * (a * B' * η) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = 2 * (a * B' * η) * D y := by ring
      _ ≤ δ * D y := mul_le_mul_of_nonneg_right h₂ (hD y).le
  · obtain ⟨i, hi, huniq⟩ := hpart ⟨c, hc⟩
    have hval : ∀ j, χ j (f c) = if j = i then 1 else 0 := fun j ↦ by
      split_ifs with h
      · exact h ▸ hχ1 i ⟨⟨c, hc⟩, hi, rfl⟩
      · exact hχ0 j (Or.inl ⟨⟨c, hc⟩, fun hj ↦ h (huniq j hj), rfl⟩)
    -- every cut-off is stationary there
    have hflat : ∀ j, HasFDerivAt (χ j) (0 : E →L[ℝ] ℝ) (f c) := fun j ↦ by
      have h := (((hχs j).differentiable (by simp)) (f c)).hasFDerivAt
      suffices h₀ : fderiv ℝ (χ j) (f c) = 0 by rwa [h₀] at h
      rcases eq_or_ne j i with rfl | hj
      · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y ↦
          (hχI j y).2.trans_eq (by rw [hval, if_pos rfl]))
      · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦
          le_of_eq_of_le (by rw [hval, if_neg hj]) (hχI j y).1)
    have hnum : HasFDerivAt num (Lam i) (f c) := by
      refine (HasFDerivAt.fun_sum fun j _ ↦
        (hflat j).mul ((Lam j).hasFDerivAt.sub_const (Lam j (g (z j))))).congr_fderiv ?_
      simp [hval]
    have hSd : HasFDerivAt S (0 : E →L[ℝ] ℝ) (f c) :=
      (HasFDerivAt.fun_sum fun j _ ↦ hflat j).congr_fderiv (by simp)
    have hS : S (f c) = 1 := by simp [S, hval]
    have hDd : HasFDerivAt (fun y ↦ (D y)⁻¹) (0 : E →L[ℝ] ℝ) (f c) :=
      ((hasDerivAt_inv (hD _).ne').comp_hasFDerivAt (f c)
        (((hSd.sub_const 1).pow 2).add_const 1)).congr_fderiv (by simp)
    rw [(hnum.fun_mul hDd).fderiv]
    simp only [smul_zero, zero_add, show D (f c) = 1 by simp [D, hS], inv_one, one_smul]
    change M < a * ⟪q (z i), e (V c)⟫
    have h : μ / 2 < ⟪q (z i), e (V c)⟫ := ((hP i).2 hi).1
    calc M < M + 1 := by linarith
      _ = a * (μ / 2) := by simp only [a]; field_simp
      _ < _ := mul_lt_mul_of_pos_left h ha

/-- **Small functions with a large derivative along a field.** -/
theorem exists_small_fderiv_ge (hf : Continuous f) (hinj : Injective f) (hV : Continuous V)
    (φ : E →L[ℝ] ℝ) (hφ : ∀ c, φ (f c) = 0) (hZ : IsTotallyDisconnected {c | φ (V c) = 0})
    (hne : ∀ c, φ (V c) = 0 → V c ≠ 0) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, |g y| ≤ δ) ∧ ∀ c, M ≤ fderiv ℝ g (f c) (V c) := by
  obtain ⟨h, hs, hhδ, hpos⟩ := exists_small_fderiv_gt_of_tangent hf hinj hV φ hZ hne (half_pos hδ)
    (le_max_right M 0)
  let G : C → ℝ := fun c ↦ fderiv ℝ h (f c) (V c)
  have hG : Continuous G := ((hs.continuous_fderiv (by simp)).comp hf).clm_apply hV
  have hW : Continuous fun c ↦ φ (V c) := φ.continuous.comp hV
  let K : Set C := {c | G c ≤ max M 0}
  have hK : IsCompact K := (isClosed_le hG continuous_const).isCompact
  obtain ⟨m, hm, hmK⟩ : ∃ m > (0 : ℝ), ∀ c ∈ K, m ≤ |φ (V c)| :=
    hK.exists_forall_le' hW.abs.continuousOn fun c hc ↦
      abs_pos.2 fun h0 ↦ (hpos c h0).not_ge hc
  obtain ⟨A, hA⟩ := (hK.image hG).bddBelow
  let L : ℝ := max ((max M 0 - A) / m) 0
  have hsep : ∀ σ : ℝ, ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ EqOn ψ 0 (f '' {c | σ * φ (V c) ≤ 0}) ∧
      EqOn ψ 1 (f '' (K ∩ {c | m ≤ σ * φ (V c)})) ∧ ∀ y, ψ y ∈ Icc (0 : ℝ) 1 := fun σ ↦ by
    refine CobordismLow.exists_smooth_separating
      ((isClosed_le (continuous_const.mul hW) continuous_const).isCompact.image hf).isClosed
      ((hK.inter_right (isClosed_le continuous_const (continuous_const.mul hW))).image
        hf).isClosed ?_
    rw [disjoint_right]
    rintro _ ⟨c, ⟨-, hc⟩, rfl⟩ ⟨c', hc', he⟩
    rw [hinj he] at hc'
    exact (hm.trans_le hc).not_ge hc'
  obtain ⟨p, hps, hp0, hp1, hpI⟩ := hsep 1
  obtain ⟨r, hrs, hr0, hr1, hrI⟩ := hsep (-1)
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  let k : E → ℝ := fun y ↦ ε * Real.arctan (L / ε * φ y)
  have hk : ∀ y, |k y| ≤ δ / 2 := fun y ↦ by
    rw [abs_mul, abs_of_pos hε]
    have : |Real.arctan (L / ε * φ y)| ≤ 2 := abs_le.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (L / ε * φ y), Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two (L / ε * φ y), Real.pi_le_four]⟩
    exact (mul_le_mul_of_nonneg_left this hε.le).trans_eq (by simp only [ε]; ring)
  refine ⟨fun y ↦ h y + k y * (p y - r y), hs.add ((contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_const.mul φ.contDiff))).mul (hps.sub hrs)),
    fun y ↦ ?_, fun c ↦ ?_⟩
  · refine (abs_add_le _ _).trans ?_
    have : |p y - r y| ≤ 1 := abs_le.2
      ⟨by linarith [(hpI y).1, (hrI y).2], by linarith [(hpI y).2, (hrI y).1]⟩
    rw [abs_mul]
    linarith [hhδ y, (mul_le_of_le_one_right (abs_nonneg (k y)) this).trans (hk y)]
  · have hk0 : k (f c) = 0 := by simp [k, hφ]
    have hkd : HasFDerivAt k (L • φ) (f c) := by
      refine (((φ.hasFDerivAt.const_mul (L / ε)).arctan).const_mul ε).congr_fderiv ?_
      rw [hφ, mul_zero]
      simp [smul_smul, mul_div_cancel₀ _ hε.ne']
    have hd := ((hs.differentiable (by simp)) (f c)).hasFDerivAt.fun_add (hkd.fun_mul
      (((hps.differentiable (by simp)) (f c)).hasFDerivAt.fun_sub
        ((hrs.differentiable (by simp)) (f c)).hasFDerivAt))
    rw [hd.fderiv]
    simp only [hk0, zero_smul, zero_add, add_apply, smul_apply, smul_eq_mul]
    change M ≤ G c + (p (f c) - r (f c)) * (L * φ (V c))
    set W := φ (V c) with hWd
    have hcases : ∀ (ψ : E → ℝ) (σ : ℝ), EqOn ψ 0 (f '' {c | σ * φ (V c) ≤ 0}) →
        (∀ y, ψ y ∈ Icc (0 : ℝ) 1) → 0 ≤ ψ (f c) * (σ * W) := fun ψ σ h0 hI ↦ by
      rcases le_or_gt (σ * W) 0 with h | h
      · rw [h0 ⟨c, h, rfl⟩]
        simp
      · exact mul_nonneg (hI _).1 h.le
    have hP := hcases p 1 hp0 hpI
    have hR := hcases r (-1) hr0 hrI
    have hL : 0 ≤ L := le_max_right _ _
    have heq : (p (f c) - r (f c)) * (L * W) =
        L * (p (f c) * (1 * W)) + L * (r (f c) * (-1 * W)) := by ring
    rw [heq]
    by_cases hc : c ∈ K
    · have hLm : max M 0 ≤ A + L * m := by
        have := (div_le_iff₀ hm).1 (le_max_left ((max M 0 - A) / m) 0)
        linarith
      have hAG : A ≤ G c := hA (mem_image_of_mem G hc)
      have hlow : L * m ≤ L * (p (f c) * (1 * W)) + L * (r (f c) * (-1 * W)) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hL
        rcases le_abs'.1 (hmK c hc) with h | h
        · rw [show r (f c) = 1 from hr1 ⟨c, ⟨hc, show m ≤ -1 * W by linarith⟩, rfl⟩]
          linarith
        · rw [show p (f c) = 1 from hp1 ⟨c, ⟨hc, show m ≤ 1 * W by linarith⟩, rfl⟩]
          linarith
      linarith [le_max_left M 0]
    · have hc' : max M 0 < G c := not_le.1 hc
      linarith [mul_nonneg hL hP, mul_nonneg hL hR, le_max_left M 0]

end CobordismProgram.Walls
