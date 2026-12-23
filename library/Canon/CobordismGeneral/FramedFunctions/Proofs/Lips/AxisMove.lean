import Canon.CobordismGeneral.FramedFunctions.Proofs.Lips.AxisSmall

/-!
# Clearing an axis of the lips

If around each point of the axis which is not good a box can be cleared, whatever small change was
made before, then finitely many boxes clear a compact set: each change is small enough to keep the
boxes already cleared and to let no new bad point appear outside them.

## Main results

* `CobordismGeneral.FramedFunctions.exists_axisMove_of_boxes`: the finite induction.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Type} [TopologicalSpace P] [T2Space P]
  {U : Set (((ℝ × Y) × Z) × P)} {f : ((ℝ × Y) × Z) × P → ℝ}

/-- The points of the axis in a compact set which are not good form a compact set. -/
theorem isCompact_setOf_axisPoint_not_good (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (v : Z)
    {C : Set (((ℝ × Y) × Z) × P)} (hC : IsCompact C) (hCU : C ⊆ U) :
    IsCompact {q | q ∈ C ∧ IsAxisPoint f v q ∧ ¬ IsAxisGood f v q} := by
  have hS := hC.prod (isCompact_sphere (0 : Y × ℝ) 1)
  have h₁ := ((hf.fibreDeriv hU).continuousOn.mono hCU).comp continuousOn_fst
    fun (z : (((ℝ × Y) × Z) × P) × (Y × ℝ)) (hz : z ∈ C ×ˢ Metric.sphere 0 1) ↦ hz.1
  have h₂ := (((hf.fibreDeriv hU).fibreDeriv hU).continuousOn.mono hCU).comp continuousOn_fst
    fun (z : (((ℝ × Y) × Z) × P) × (Y × ℝ)) (hz : z ∈ C ×ˢ Metric.sphere 0 1) ↦ hz.1
  set S := C ×ˢ Metric.sphere (0 : Y × ℝ) 1
  have hH : ∀ (a b : (((ℝ × Y) × Z) × P) × (Y × ℝ) → (ℝ × Y) × Z), Continuous a → Continuous b →
      ContinuousOn (fun z ↦ fibreDeriv (fibreDeriv f) z.1 (a z) (b z)) S := fun a b ha hb ↦
    (h₂.clm_apply ha.continuousOn).clm_apply hb.continuousOn
  let φ : (((ℝ × Y) × Z) × P) × (Y × ℝ) → _ × ℝ × ℝ := fun z ↦
    (fibreDeriv f z.1, fibreDeriv (fibreDeriv f) z.1 first first,
      fibreDeriv (fibreDeriv f) z.1 first (0, v))
  have hφ : ContinuousOn φ S := h₁.prodMk ((hH _ _ continuous_const continuous_const).prodMk
    (hH _ _ continuous_const continuous_const))
  have hle : IsCompact {z | z ∈ S ∧
      fibreDeriv (fibreDeriv f) z.1 (nextVec v z.2) (nextVec v z.2) ≤ 0} :=
    hS.of_isClosed_subset ((hH _ _ (by fun_prop) (by fun_prop)).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic) fun z hz ↦ hz.1
  have hZ : IsCompact ({z | z ∈ S ∧
      fibreDeriv (fibreDeriv f) z.1 (nextVec v z.2) (nextVec v z.2) ≤ 0} ∩
        ((S ∩ φ ⁻¹' {0}) ∩ ⋂ w : Y, (S ∩ (fun z ↦
          fibreDeriv (fibreDeriv f) z.1 first (inner₁ ((0 : ℝ), w))) ⁻¹' {0}))) :=
    hle.inter_right ((hφ.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton).inter
      (isClosed_iInter fun w ↦ (hH _ _ continuous_const
        continuous_const).preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton))
  convert hZ.image continuous_fst using 1
  ext q
  simp only [mem_image, mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
    φ, Prod.mk_eq_zero]
  refine ⟨fun ⟨hq, hp, hg⟩ ↦ ?_, ?_⟩
  · simp only [IsAxisGood, not_forall, not_lt] at hg
    obtain ⟨u, hu, hle⟩ := hg
    have hu' : (q, ‖u‖⁻¹ • u) ∈ S := ⟨hq, by simp [norm_smul, norm_ne_zero_iff.2 hu]⟩
    refine ⟨(q, ‖u‖⁻¹ • u), ⟨⟨hu', ?_⟩, ⟨hu', hp.1, hp.2.1, hp.2.2.2⟩, fun w ↦
      ⟨hu', hp.2.2.1 w⟩⟩, rfl⟩
    have hlin : nextVec v (‖u‖⁻¹ • u) = ‖u‖⁻¹ • nextVec v u := by simp [nextVec, mul_smul]
    simp only [hlin, map_smul, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
  · rintro ⟨z, ⟨⟨hz, hle⟩, ⟨-, h1, h2, h3⟩, hw⟩, rfl⟩
    exact ⟨hz.1, ⟨h1, h2, fun w ↦ (hw w).2, h3⟩, fun hg ↦
      not_lt.2 hle (hg z.2 (Metric.ne_of_mem_sphere hz.2 one_ne_zero))⟩

/-- **The finite induction.** If every point of the axis in a compact set which is not good has a
compact neighbourhood which small changes can clear inside an open set, one small change there
clears the compact set. -/
theorem exists_axisMove_of_boxes (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (v : Z)
    {W : Set (((ℝ × Y) × Z) × P)} {C : Set (((ℝ × Y) × Z) × P)} (hC : IsCompact C) (hCU : C ⊆ U)
    (hbox : ∀ q₀ ∈ C, IsAxisPoint f v q₀ → ¬ IsAxisGood f v q₀ →
      ∃ c ∈ 𝓝 q₀, IsCompact c ∧ ∃ δ₀ > 0, ∀ h, IsAxisSmall v δ₀ h → ∀ ε > 0,
        ∃ h' S, IsAxisSmall v ε h' ∧ IsCompact S ∧ S ⊆ W ∧ (∀ q ∉ S, h' q = 0) ∧
          ∀ q ∈ c, IsAxisPoint (fun p ↦ f p + h p + h' p) v q →
            IsAxisGood (fun p ↦ f p + h p + h' p) v q) {ε : ℝ} (hε : 0 < ε) :
    ∃ h S, IsAxisSmall v ε h ∧ IsCompact S ∧ S ⊆ W ∧ (∀ q ∉ S, h q = 0) ∧
      ∀ q ∈ C, IsAxisPoint (fun p ↦ f p + h p) v q → IsAxisGood (fun p ↦ f p + h p) v q := by
  choose! c hc hcc δ₀ hδ₀ hclear using hbox
  obtain ⟨t, htB, htcov⟩ := (isCompact_setOf_axisPoint_not_good hU hf v hC hCU).elim_nhds_subcover
    (fun q ↦ interior (c q)) fun q hq ↦ interior_mem_nhds.2 (hc q hq.1 hq.2.1 hq.2.2)
  -- the boxes one after the other
  have key : ∀ t' ⊆ t, ∀ ε > 0, ∃ h S, IsAxisSmall v ε h ∧ IsCompact S ∧ S ⊆ W ∧
      (∀ q ∉ S, h q = 0) ∧ ∀ i ∈ t', ∀ q ∈ C ∩ c i,
        IsAxisPoint (fun p ↦ f p + h p) v q → IsAxisGood (fun p ↦ f p + h p) v q := by
    classical
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      exact fun _ ε hε ↦ ⟨_, ∅, isAxisSmall_zero hε.le, isCompact_empty, empty_subset _,
        fun _ _ ↦ rfl, by simp⟩
    | insert k t' hk ih =>
      intro hsub ε hε
      rw [Finset.insert_subset_iff] at hsub
      obtain ⟨hkC, hkp, hkg⟩ := htB k hsub.1
      obtain ⟨h, S, hh, hS, hSW, h0, hgood⟩ :=
        ih hsub.2 (min (ε / 2) (δ₀ k)) (lt_min (half_pos hε) (hδ₀ k hkC hkp hkg))
      have hK : IsCompact (⋃ i ∈ t', C ∩ c i) := t'.isCompact_biUnion fun i hi ↦
        hC.inter (hcc i (htB i (hsub.2 hi)).1 (htB i (hsub.2 hi)).2.1 (htB i (hsub.2 hi)).2.2)
      obtain ⟨δ, hδ, hkeep⟩ := exists_axis_margin hU
        (f := fun p ↦ f p + h p) (hf.add (hh.smooth.mono (subset_univ U))) v hK
        (iUnion₂_subset fun i _ ↦ inter_subset_left.trans hCU) (O := ∅) isOpen_empty
        fun q hq hp hg ↦ by
          obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 hq
          exact absurd (hgood i hi q hqi hp) hg
      obtain ⟨h', S', hh', hS', hS'W, h0', hgood'⟩ := hclear k hkC hkp hkg h
        (hh.mono (min_le_right _ _)) (min (ε / 2) δ) (lt_min (half_pos hε) hδ)
      have he : (fun p ↦ f p + (h p + h' p)) = fun p ↦ f p + h p + h' p := funext fun p ↦
        (add_assoc _ _ _).symm
      refine ⟨fun p ↦ h p + h' p, S ∪ S', ((hh.mono (min_le_left _ _)).add
        (hh'.mono (min_le_left _ _))).mono (by linarith), hS.union hS', union_subset hSW hS'W,
        fun q hq ↦ ?_, fun i hi q hq hp ↦ ?_⟩
      · simp only [mem_union, not_or] at hq
        simp [h0 q hq.1, h0' q hq.2]
      rw [he] at hp ⊢
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hgood' q hq.2 hp
      · by_contra hg
        exact hkeep h' (hh'.mono (min_le_right _ _)) q (mem_iUnion₂.2 ⟨i, hi, hq⟩) hp hg
  obtain ⟨δ₁, hδ₁, hmargin⟩ := exists_axis_margin hU hf v hC hCU
    (O := ⋃ i ∈ t, interior (c i)) (isOpen_biUnion fun i _ ↦ isOpen_interior)
    fun q hq hp hg ↦ htcov ⟨hq, hp, hg⟩
  obtain ⟨h, S, hh, hS, hSW, h0, hgood⟩ := key t subset_rfl (min ε δ₁) (lt_min hε hδ₁)
  refine ⟨h, S, hh.mono (min_le_left _ _), hS, hSW, h0, fun q hq hp ↦ by_contra fun hg ↦ ?_⟩
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hmargin h (hh.mono (min_le_right _ _)) q hq hp hg)
  exact hg (hgood i hi q ⟨hq, interior_subset hqi⟩ hp)

end CobordismGeneral.FramedFunctions
