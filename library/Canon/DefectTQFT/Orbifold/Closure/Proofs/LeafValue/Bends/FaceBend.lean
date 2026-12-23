/-
The bend at a face with its differential along the line across it.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.KinkBend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FaceBend

/-!
# The differential of the bend at a face

Along the line across a face the bend is, in the chart, one of the two straight pieces or that
piece sheared across the face.  Hence the vectors along the face go where both pieces send them.

## Main results

* `FurtherProofs.Orbifold.exists_shearFaceBend`: the bend with its differential.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval
open Port (IsRegularAt)
open FieldTheoryResults.Orbifold (exists_chartMove isLocalDiffeomorphAt_of_isRegularAt)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- **The bend at a face with its differential.**  The bend of `exists_faceBend`; moreover on the
line across the face it is read in the chart by a map whose differential is `A` on the vectors
along the face. -/
theorem exists_shearFaceBend {c : E → M} (hc : IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ c 0) {f : E → M}
    (A B : E ≃L[ℝ] E) (m ℓ : E →L[ℝ] ℝ) {w : E} (hw : m w = 1)
    (hA : ∀ x, 0 < m x → 0 < ℓ (A x)) (hB : ∀ x, m x < 0 → ℓ (B x) < 0)
    (hAB : ∀ x, m x = 0 → A x = B x)
    (hf : ∀ᶠ x in 𝓝 0, f x = c (if 0 ≤ m x then A x else B x)) :
    ∃ r > 0, ∀ U ∈ 𝓝 (f 0), ∀ O ∈ 𝓝 (0 : E), ∀ ε > (0 : ℝ),
      ∃ (Θ : M ≃ₜ M) (C : Set M) (G : (ContinuousMap.id M).Homotopy (Θ : C(M, M))) (γ : ℝ → E),
      IsCompact C ∧ C ⊆ U ∧ (∀ t y, y ∉ C → G (t, y) = y) ∧
      (∀ y, (y ∉ C ∨ y ∉ f '' (O ∩ {x | m x = 0})) → IsLocalDiffeomorphAt J J ∞ Θ y) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ (Θ ∘ f) 0 ∧
      Continuous γ ∧ (∀ t, |t| < r → Θ (f (t • w)) = c (γ t)) ∧
      (∀ t, 0 ≤ t → γ t = t • A w) ∧
      (∀ t < (0 : ℝ), ∃ d ∈ Icc (-ε) 1, HasDerivAt γ (B w + d • (A w - B w)) t) ∧
      ∀ t, |t| < r → ∃ (Γ : E → E) (L : E →L[ℝ] E), Θ ∘ f =ᶠ[𝓝 (t • w)] c ∘ Γ ∧
        Γ (t • w) = γ t ∧ HasFDerivAt Γ L (t • w) ∧ ∀ x, m x = 0 → L x = A x := by
  have hb0 : 0 < ℓ (B w) := by simpa using hB (-w) (by simp [hw])
  have ha0 : 0 < ℓ (A w) := hA w (hw ▸ one_pos)
  have hzero : ∀ x, m x = 0 → ℓ (A x) = 0 := fun x hx => by
    by_contra hne
    have := hB (((ℓ (B w) + 1) / ℓ (A x)) • x - w) (by simp [hx, hw])
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, ← hAB x hx,
      div_mul_cancel₀ _ hne] at this
    linarith
  have hsplit : ∀ x, m (x - m x • w) = 0 := fun x => by simp [hw]
  have hlB : ∀ x, ℓ (B x) = m x * ℓ (B w) := fun x => by
    have := hzero _ (hsplit x)
    rw [hAB _ (hsplit x), map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    exact this
  have hlA : ∀ x, ℓ (A x) = m x * ℓ (A w) := fun x => by
    have := hzero _ (hsplit x)
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    exact this
  have hdiff : ∀ x, A x = B x + m x • (A w - B w) := fun x => by
    have := hAB _ (hsplit x)
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_sub_iff_sub_eq_sub] at this
    rw [smul_sub, ← this, add_sub_cancel]
  set V : E := (ℓ (B w))⁻¹ • (A w - B w) with hV
  set n : E := (ℓ (B w))⁻¹ • B w with hn
  have hV0 : 0 < 1 + ℓ V := by
    rw [hV, map_smul, map_sub, smul_eq_mul, show (1 : ℝ) + (ℓ (B w))⁻¹ * (ℓ (A w) - ℓ (B w)) =
      ℓ (A w) / ℓ (B w) by field_simp; ring]
    exact div_pos ha0 hb0
  have hf0 : f 0 = c 0 := by simp [hf.self_of_nhds]
  obtain ⟨W, hW, hchart⟩ := exists_chartMove hc
  have hball : ∀ᶠ x in 𝓝 (0 : E), f x = c (if 0 ≤ m x then A x else B x) ∧ A x ∈ W ∧ B x ∈ W :=
    hf.and (((A.continuous.tendsto' 0 0 (map_zero _)).eventually hW).and
      ((B.continuous.tendsto' 0 0 (map_zero _)).eventually hW))
  have hB0 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ => t • w)
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1 (hB0.eventually hball.eventually_nhds)
  refine ⟨r, hr, fun U hU O hO ε hε => ?_⟩
  rw [hf0] at hU
  obtain ⟨R, hR, hC, hCU, hmove⟩ := hchart U hU
  have hgood : ball (0 : E) R ∩ A.symm ⁻¹' (O ∩ {x | f x = c (if 0 ≤ m x then A x else B x)}) ∈
      𝓝 0 := inter_mem (ball_mem_nhds 0 hR)
    ((A.symm.continuous.tendsto' 0 0 (map_zero _)).eventually (inter_mem hO hf))
  obtain ⟨e, K, hK, hKsub, he, hev, hvel, hdiffe⟩ := exists_shearBend ℓ (n := n) (V := V)
    (by simp [hn, hb0.ne']) hV0 hgood hε
  have hKR : K ⊆ closedBall 0 R := fun z hz => ball_subset_closedBall (hKsub hz).1
  obtain ⟨Θ, G, hfix, hΘ, hout, hin⟩ := hmove e fun z hz => he.eq_self z fun h => hz (hKR h)
  set γ : ℝ → E := fun t => if 0 ≤ t then t • A w else e ((t * ℓ (B w)) • n) with hγ
  have heB : ∀ t : ℝ, (t * ℓ (B w)) • n = t • B w := fun t => by
    rw [hn, smul_smul, mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one]
  have hγc : Continuous γ := by
    refine continuous_if_le continuous_const continuous_id (by fun_prop)
      (e.continuous.comp (by fun_prop)).continuousOn fun t ht => ?_
    rw [← ht]
    simp [he.eq_self_of_nonneg (0 : E) (by simp)]
  have hlin : ∀ᶠ x in 𝓝 (0 : E), Θ (f x) = c (A x) := by
    filter_upwards [hball, (B.continuous.tendsto' 0 0 (map_zero _)).eventually hev]
      with x ⟨hx, hxA, hxB⟩ hxev
    rw [hx]
    split_ifs with h
    · rw [hΘ _ hxA, he.eq_self_of_nonneg _ (by rw [hlA]; positivity)]
    · have hle := (not_le.1 h).le
      rw [hΘ _ hxB, hxev (by rw [hlB]; exact mul_nonpos_of_nonpos_of_nonneg hle hb0.le), hlB,
        hV,
        smul_smul, mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one, ← hdiff]
  refine ⟨Θ, _, G, γ, hC, hCU, hfix, fun y hy => ?_, ?_, hγc, fun t ht => ?_,
    fun t ht => if_pos ht, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hyC : y ∈ c '' closedBall 0 R
    · obtain ⟨z, hz, rfl⟩ := hyC
      refine hin z hz ?_
      by_cases hzK : z ∈ K
      · have hwall := hy.resolve_left fun h => h ⟨z, hz, rfl⟩
        have hne : ℓ z ≠ 0 := fun h0 => hwall (by
          obtain ⟨-, hzO, hzf⟩ := hKsub hzK
          have hm : m (A.symm z) = 0 := by
            have := hlA (A.symm z)
            rw [A.apply_symm_apply, h0] at this
            exact (mul_eq_zero.1 this.symm).resolve_right ha0.ne'
          exact ⟨A.symm z, ⟨hzO, hm⟩, by rw [hzf, if_pos hm.ge, A.apply_symm_apply]⟩)
        refine isLocalDiffeomorphAt_of_isRegularAt ?_
        rcases hne.lt_or_gt with h | h
        · exact ((isOpen_lt ℓ.continuous continuous_const).eventually_mem h).mono fun v hv =>
            he.regular v hv
        · exact ((isOpen_lt continuous_const ℓ.continuous).eventually_mem h).mono fun v hv =>
            IsRegularAt.id.congr_of_eventuallyEq
              (((isOpen_lt continuous_const ℓ.continuous).eventually_mem hv).mono fun u hu =>
                he.eq_self_of_nonneg u (le_of_lt hu))
      · refine isLocalDiffeomorphAt_of_isRegularAt
          ((hK.isClosed.isOpen_compl.eventually_mem hzK).mono fun v hv =>
            IsRegularAt.id.congr_of_eventuallyEq
              ((hK.isClosed.isOpen_compl.eventually_mem hv).mono fun u hu => he.eq_self u hu))
    · exact hout y hyC
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((A.toDiffeomorph.isLocalDiffeomorph 0).comp _ _
        (show IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ c (A 0) by rw [map_zero]; exact hc)) ?_
    exact hlin.mono fun x hx => hx.symm
  · obtain ⟨hx, hxA, hxB⟩ :=
      (hrball (show dist t 0 < r by simpa [Real.dist_eq] using ht)).self_of_nhds
    rw [hx]
    have hm : m (t • w) = t := by simp [hw]
    simp only [hγ]
    rw [hm]
    split_ifs with h
    · rw [hΘ _ hxA, he.eq_self_of_nonneg _ (by rw [hlA, hm]; positivity), map_smul]
    · rw [hΘ _ hxB, heB, map_smul]
  · obtain ⟨d, hd, hder⟩ := hvel (t * ℓ (B w)) (mul_neg_of_neg_of_pos ht hb0)
    refine ⟨d, hd, ?_⟩
    have h := hder.scomp t ((hasDerivAt_id t).mul_const (ℓ (B w)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [hn, hV, smul_add, smul_smul, one_mul]
      rw [mul_inv_cancel₀ hb0.ne', one_smul]
      congr 2
      field_simp
    · filter_upwards [eventually_lt_nhds ht] with s hs
      simp [hγ, not_le.2 hs]
  · have hnear := hrball (show dist t 0 < r by simpa [Real.dist_eq] using ht)
    have hm : m (t • w) = t := by simp [hw]
    rcases lt_trichotomy t 0 with h | rfl | h
    · obtain ⟨D, hD, hD0⟩ := hdiffe (B (t • w))
        (by rw [hlB, hm]; exact mul_neg_of_neg_of_pos h hb0)
      refine ⟨e ∘ B, _, ?_, ?_, hD.comp _ B.hasFDerivAt, fun x hx => ?_⟩
      · filter_upwards [hnear,
          m.continuous.continuousAt.eventually (eventually_lt_nhds (hm.symm ▸ h))]
          with x ⟨hx, _, hxB⟩ hneg
        simp only [comp_apply, hx, if_neg (not_le.2 hneg), hΘ _ hxB]
      · simp [hγ, not_le.2 h, heB]
      · have hℓ : ℓ (B x) = 0 := by rw [hlB, hx, zero_mul]
        have hG : D (B x) = 0 := hD0 (t * ℓ (B w)) (by rw [heB, map_smul]) _ hℓ
        simp [hG, hAB x hx]
    · refine ⟨A, (A : E →L[ℝ] E), ?_, by simp [hγ], A.hasFDerivAt, fun x _ => rfl⟩
      rw [zero_smul]
      exact hlin
    · refine ⟨A, (A : E →L[ℝ] E), ?_, by simp [hγ, h.le], A.hasFDerivAt, fun x _ => rfl⟩
      filter_upwards [hnear,
        m.continuous.continuousAt.eventually (eventually_gt_nhds (hm.symm ▸ h))]
        with x ⟨hx, hxA, _⟩ hpos
      simp only [comp_apply, hx, if_pos hpos.le, hΘ _ hxA,
        he.eq_self_of_nonneg (A x) (by rw [hlA]; positivity)]

end FurtherProofs.Orbifold

end
