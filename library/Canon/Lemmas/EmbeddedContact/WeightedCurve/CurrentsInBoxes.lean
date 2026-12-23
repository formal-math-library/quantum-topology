/-
Sequences of holomorphic currents in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxStructures
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.UniformTaming
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences.Basic

/-!
# Currents in coordinates

Let `X' n` be tamed almost complex structures that tend to `X`.  Holomorphic currents for `X' n`
with bounded action, read in coordinates in which `X` is nearly standard, are curves with bounded
area, however far they are moved in the direction of the line.

## Main results

* `EmbeddedContact.IsBox.exists_sq_le_tamingForm`: the form `ds ∧ α + K dα` in coordinates.
* `EmbeddedContact.exists_isBoxCurve`: sequences of currents in coordinates.
-/

open scoped Manifold ContDiff Topology
open Complex Filter Metric Set FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ} {W : Set (ℂ × ℂ)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The form `ds ∧ α + K dα` in coordinates. -/
theorem IsBox.exists_sq_le_tamingForm (h : IsBox X W Φ J) (hW : IsOpen W)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hX : IsInvariantStructure X)
    (hK : ∀ x w, w ≠ 0 → 0 < tamingForm α 1 K x w (X x w)) {B : Set (ℂ × ℂ)} (hB : IsCompact B)
    (hBW : B ⊆ W) : ∃ μ > 0, ∀ q ∈ B, ∀ v, μ * ‖v‖ ^ 2 ≤
      tamingForm α 1 K (Φ q).2 (boxDeriv Φ q v) (X (Φ q).2 (boxDeriv Φ q v)) := by
  have h1 : ∀ᶠ μ : ℝ in 𝓝 0, ∀ t ∈ B ×ˢ sphere (0 : ℂ × ℂ) 1, μ <
      tamingForm α 1 K (Φ t.1).2 (boxDeriv Φ t.1 t.2) (X (Φ t.1).2 (boxDeriv Φ t.1 t.2)) := by
    refine (hB.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually ?_
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    have hp := hBW hp
    obtain ⟨h1, h2⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
    set x₀ := (Φ p).2
    set b : ℂ × ℂ → ℝ × Space := fun q => ((Φ q).1, extChartAt (𝓡 3) x₀ (Φ q).2) with hb
    have h3 : ∀ᶠ q in 𝓝 p, ∀ v,
        tamingForm α 1 K (Φ q).2 (boxDeriv Φ q v) (X (Φ q).2 (boxDeriv Φ q v)) =
          coeffForm K (chartCoeff α X x₀ (b q).2) (fderiv ℝ b q v) := by
      filter_upwards [hW.mem_nhds hp, (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp)).snd.continuousAt
        (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with q hq hqs v
      have h4 := tamingForm_lineChange (α := α) (X := X) K ((extChartAt (𝓡 3) x₀).map_source hqs)
        (fderiv ℝ b q v)
      have h5 := fderiv_extChartAt_eq ((h.contMDiffOn.contMDiffAt
        (hW.mem_nhds hq)).mdifferentiableAt (by simp)) hqs
      have h6 : lineChange x₀ (Φ q).2 (Φ q).2 (fderiv ℝ b q v) = boxDeriv Φ q v := by
        rw [hb, h5]
        exact DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source _) hqs) _
      simp only [(extChartAt (𝓡 3) x₀).left_inv hqs, h6] at h4
      exact h4
    have h4 : ContinuousAt (fun t : (ℂ × ℂ) × ℂ × ℂ => coeffForm K (chartCoeff α X x₀ (b t.1).2)
        (fderiv ℝ b t.1 t.2)) (p, v) := by
      have h4 : ContinuousAt (chartCoeff α X x₀) (b p).2 :=
        (continuousOn_chartCoeff hα hX x₀).continuousAt
          ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      have h5 : ContinuousAt (fun t : (ℂ × ℂ) × ℂ × ℂ => chartCoeff α X x₀ (b t.1).2) (p, v) :=
        ContinuousAt.comp (g := fun q => chartCoeff α X x₀ (b q).2) (x := (p, v))
          (ContinuousAt.comp (g := chartCoeff α X x₀) h4 h1.continuousAt.snd) continuousAt_fst
      exact (continuous_coeffForm K).continuousAt.comp (h5.prodMk
        (((h1.fderiv_right (m := ∞) (by simp)).continuousAt.comp
          continuousAt_fst).clm_apply continuousAt_snd))
    have h5 : 0 < coeffForm K (chartCoeff α X x₀ (b p).2) (fderiv ℝ b p v) := by
      refine coeffForm_chartCoeff_pos (hK x₀) _ ?_
      rw [h2.fderiv]
      exact (map_ne_zero_iff _ (h.injective_boxDeriv p hp)).2 (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
    have h6 := (continuousAt_fst (p := ((0 : ℝ), p, v))).eventually_lt
      (ContinuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), p, v)) h4 continuousAt_snd) h5
    filter_upwards [h6, (continuousAt_fst.comp continuousAt_snd).eventually h3] with t h7 h8
    exact h7.trans_eq (h8 _).symm
  obtain ⟨μ, hμ, hμ0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨μ, hμ0, fun q hq v => ?_⟩
  have h2 (c : ℝ) (v : ℂ × ℂ) : tamingForm α 1 K (Φ q).2 (boxDeriv Φ q (c • v))
      (X (Φ q).2 (boxDeriv Φ q (c • v))) =
        c ^ 2 * tamingForm α 1 K (Φ q).2 (boxDeriv Φ q v) (X (Φ q).2 (boxDeriv Φ q v)) := by
    rw [tamingForm_eq, tamingForm_eq, map_smul, coeffForm_smul]
  obtain rfl | hv := eq_or_ne v 0
  · simpa using (h2 0 0).ge
  · have h3 := hμ (q, ‖v‖⁻¹ • v) ⟨hq, by simp [norm_smul, hv]⟩
    rw [h2, inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h3
    exact h3.le

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsBox.mono (h : IsBox X W Φ J) {V : Set (ℂ × ℂ)} (hV : V ⊆ W) : IsBox X V Φ J where
  contMDiffOn := h.contMDiffOn.mono hV
  injOn := h.injOn.mono hV
  injective_boxDeriv p hp := h.injective_boxDeriv p (hV hp)
  contDiffOn := h.contDiffOn.mono hV
  boxDeriv_apply p hp := h.boxDeriv_apply p (hV hp)

omit [IsManifold (𝓡 3) ∞ M] in
theorem boxDeriv_raise (a : ℝ) (q : ℂ × ℂ) : boxDeriv (raise a ∘ Φ) q = boxDeriv Φ q :=
  congrArg (ContinuousLinearMap.prod · _) (fderiv_add_const a)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Coordinates, moved in the direction of the line. -/
theorem IsBox.raise (h : IsBox X W Φ J) (a : ℝ) : IsBox X W (raise a ∘ Φ) J where
  contMDiffOn :=
    ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun s : ℝ => s + a).contMDiff.comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn h.contMDiffOn)).prodMk
        (contMDiff_snd.comp_contMDiffOn h.contMDiffOn)
  injOn := fun _ hp _ hq hpq => h.injOn hp hq
    (Prod.ext (add_left_injective a (congrArg Prod.fst hpq)) (congrArg Prod.snd hpq :))
  injective_boxDeriv p hp := boxDeriv_raise (Φ := Φ) a p ▸ h.injective_boxDeriv p hp
  contDiffOn := h.contDiffOn
  boxDeriv_apply p hp := boxDeriv_raise (Φ := Φ) a p ▸ h.boxDeriv_apply p hp

/-- **Currents in coordinates**: their parts of bounded height have bounded area. -/
theorem exists_isBoxCurve [T2Space M] [CompactSpace M]
    {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {N : ℕ → ℕ}
    {d : ∀ n, Fin (N n) → ℕ} {A : ∀ n, Fin (N n) → Set ℂ} {φ : ∀ n, Fin (N n) → ℂ → ℝ × M}
    {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {L : ℝ} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hX : IsTamedStructure α X) (hX' : ∀ n, IsTamedStructure (α' n) (X' n))
    (hlim : TendstoStructure α X α' X')
    (ht : ∀ n, IsTiledCurrent (d n) (A n) (φ n) (α' n) (X' n) p m (Z n) (c n))
    (hL : ∀ n, action (α' n) p ≤ L) (hΦ : IsBox X (ball 0 3) Φ J)
    (hJ : ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9) :
    ∃ (K : ℝ) (J' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), TendstoUniformlyOn J' J atTop (ball 0 2) ∧
      ∀ᶠ n in atTop, IsNearlyStandard (J' n) K (ball 0 2) ∧ IsBox (X' n) (ball 0 2) Φ (J' n) ∧
        ∀ a : ℝ, IsBoxCurve (J' n) K (ball 0 2) {q | raise a (Φ q) ∈ Z n}
          (boxMeasure (d n) (A n) (φ n) (raise a ∘ Φ) (ball 0 2))
          (inBox (φ n) (raise a ∘ Φ) (ball 0 2)) (boxVector (φ n) (raise a ∘ Φ) (ball 0 2))
          fun D => c n (raise a ∘ Φ ∘ D) := by
  have h23 : closedBall (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨K₀, hK₀, h1, h2⟩ := exists_forall_tamingForm_le hα hX hlim
  obtain ⟨μ, hμ, h3⟩ := hΦ.exists_sq_le_tamingForm isOpen_ball hα hX.toIsInvariantStructure h1
    (isCompact_closedBall 0 2) h23
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 2).exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono h23))
  obtain ⟨f, a₀, b₀, κ, hf, ha, hb, hκ, hf', hfR⟩ := exists_weight hK₀ R
  obtain ⟨h4, K₁, h5⟩ := hΦ.exists_isNearlyStandard hX.toIsInvariantStructure
    (fun n => (hX' n).toIsInvariantStructure) hlim hJ
  have hf0 (s : ℝ) : 0 ≤ f s := (mul_nonneg hK₀.le (hf' s).1).trans (hf' s).2
  obtain ⟨s₁, ha₀⟩ := ha.exists
  obtain ⟨s₂, hb₀⟩ := hb.exists
  refine ⟨max K₁ (max ((κ * (μ / 2))⁻¹ * (b₀ * L)) 16), fun n => boxStructure (X' n) Φ, h4, ?_⟩
  filter_upwards [h2, h5] with n h6 h7
  have h8 := (hΦ.isBox_boxStructure isOpen_ball (hX' n).toIsInvariantStructure).mono
    (ball_subset_closedBall.trans h23)
  have h9 : IsNearlyStandard (boxStructure (X' n) Φ) (max K₁ (max ((κ * (μ / 2))⁻¹ * (b₀ * L)) 16))
      (ball 0 2) := ⟨h7.apply_apply, h7.norm_sub_smul_le, fun p q hp hq =>
    (h7.norm_sub_le p q hp hq).trans (by gcongr; exact le_max_left _ _)⟩
  have h10 (x : M) (w : ℝ × Space) : 0 ≤ tamingForm (α' n) 1 K₀ x w (X' n x w) := by
    obtain rfl | hw := eq_or_ne w 0
    · have h10 := coeffForm_smul K₀ (α' n x, Manifold.extDeriv (𝓡 3) (α' n) x, X' n x) 0 0
      rw [smul_zero, zero_pow two_ne_zero, zero_mul] at h10
      exact (tamingForm_eq K₀ x 0).trans h10 |>.ge
    · linarith [h1 x w hw, h6 x w]
  refine ⟨h9, h8, fun a => ?_⟩
  have h11 (s : ℝ) : deriv (fun s => f (s - a)) s = deriv f (s - a) := deriv_comp_sub_const ..
  obtain ⟨h12, h13⟩ := (ht n).integral_sq_le (h8.raise a) isOpen_ball (hX' n) (half_pos hμ) hκ h10
    (fun q hq v => by
      have h12 := h3 q (ball_subset_closedBall hq) v
      have h13 := h6 (Φ q).2 (boxDeriv Φ q v)
      rw [boxDeriv_raise]
      change _ ≤ tamingForm (α' n) 1 K₀ (Φ q).2 (boxDeriv Φ q v) (X' n (Φ q).2 (boxDeriv Φ q v))
      linarith)
    (hf.comp (contDiff_id.sub contDiff_const) : ContDiff ℝ ∞ fun s => f (s - a))
    ((tendsto_atBot_add_const_right atBot (-a) tendsto_id).eventually ha)
    ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).eventually hb)
    (fun s => (h11 s).symm ▸ hf' (s - a)) (fun q hq => by
      refine (hfR ((Φ q).1 + a - a) ?_).trans_eq (h11 _).symm
      simpa using hR q (ball_subset_closedBall hq))
  refine ⟨(ht n).isHolomorphicCycle (h8.raise a) isOpen_ball h9 h12, ?_, h13.trans ?_,
    fun q r hq hqZ hr => ?_, fun D hD hDW _ => (ht n).hasDiscIntegral _ _ _ _ D isOpen_ball
      (h8.raise a) h9 hD hDW⟩
  · refine ae_boxMeasure (ht n).measurableSet
      ((ht n).measurableSet_boxPart (h8.raise a) isOpen_ball) fun j ζ hζ => ?_
    obtain ⟨U, -, hAU, hUZ, -⟩ := (ht n).exists_isHolomorphicMap j
    have h14 := hUZ (hAU hζ.1)
    rwa [← Function.invFunOn_eq hζ.2] at h14
  · refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have h14 := mul_le_mul_of_nonneg_left (hL n) (hb₀ ▸ hf0 s₂)
    have h15 := mul_nonneg (ha₀ ▸ hf0 s₁) (action_nonneg (α := α' n) (q := m))
    linarith
  · obtain ⟨q', hq', h14⟩ :=
      (ht n).exists_sq_le_setIntegral (h8.raise a) isOpen_ball h9 h12 hq hqZ hr
    exact ⟨q', hq', h14.mono fun s hs => hs.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _))
      (MeasureTheory.integral_nonneg fun _ => by positivity))⟩

end EmbeddedContact
