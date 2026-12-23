/-
Generic almost complex structures of a bordered diagram.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Generic admissible almost complex structures

For an almost complex structure on the surface, inducing the orientation is a closed condition:
`Im (v̄ · Jv)` cannot vanish for `v ≠ 0`.  So the admissible structures split over a given set are
the smooth paths with values in closed sets and form a Baire space.  Hence generic properties can
be intersected, and each is attained.

## Main results

* `BorderedFloer.baireSpace_structuresSplitOver`: the Baire property.
* `BorderedFloer.holdsForGenericStructure_and`: generic properties can be intersected.
* `BorderedFloer.exists_of_holdsForGenericStructure`: a generic property holds somewhere.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

namespace BorderedFloer

/-- For a real endomorphism of the plane with square `-1`, weak positivity of `Im (v̄ · Lv)` is
strict positivity at nonzero vectors. -/
theorem im_conj_mul_pos_of_nonneg {L : ℂ →L[ℝ] ℂ} (hsq : ∀ v, L (L v) = -v)
    (hnn : ∀ v, 0 ≤ ((starRingEnd ℂ) v * L v).im) {v : ℂ} (hv : v ≠ 0) :
    0 < ((starRingEnd ℂ) v * L v).im := by
  refine lt_of_le_of_ne (hnn v) fun h => hv ?_
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.2 hv
  set c : ℝ := ((starRingEnd ℂ) v * L v).re / Complex.normSq v with hc
  have hLv : L v = c • v := by
    have e : (starRingEnd ℂ) v * L v = (((starRingEnd ℂ) v * L v).re : ℂ) :=
      Complex.ext (by simp) (by rw [← h]; simp)
    rw [Complex.real_smul, hc, Complex.ofReal_div, ← e, div_mul_eq_mul_div,
      eq_div_iff (by exact_mod_cast hn.ne'), mul_right_comm, ← Complex.normSq_eq_conj_mul_self,
      mul_comm]
  have h2 := hsq v
  rw [hLv, map_smul, hLv, smul_smul] at h2
  have h3 : (c * c + 1) • v = 0 := by rw [add_smul, h2, one_smul, neg_add_cancel]
  exact (smul_eq_zero.1 h3).resolve_left (by nlinarith [mul_self_nonneg c])

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The admitted values of a structure at a point: square `-1`, inducing the orientation weakly,
and the complex structure over `V`. -/
def splitStructureValues (V : Set H.Surface) : ℝ → H.Surface → Set (ℂ →L[ℝ] ℂ) := fun _ a =>
  {L | ∀ v, L (L v) = -v ∧ 0 ≤ ((starRingEnd ℂ) v * L v).im ∧ (a ∈ V → L v = Complex.I * v)}

/-- The admitted values form closed sets. -/
theorem isClosed_splitStructureValues (V : Set H.Surface) (s : ℝ) (a : H.Surface) :
    IsClosed (splitStructureValues H V s a) := by
  have hev : ∀ v : ℂ, Continuous fun L : ℂ →L[ℝ] ℂ => L v := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).continuous
  have h : splitStructureValues H V s a = ⋂ v : ℂ, {L | L (L v) = -v} ∩
      ({L | 0 ≤ ((starRingEnd ℂ) v * L v).im} ∩ {L | a ∈ V → L v = Complex.I * v}) := by
    ext L
    simp [splitStructureValues, forall_and]
  rw [h]
  refine isClosed_iInter fun v =>
    (isClosed_eq (continuous_id.clm_apply (hev v)) continuous_const).inter
      ((isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_const.mul (hev v)))).inter ?_)
  by_cases ha : a ∈ V
  · simpa [ha] using isClosed_eq (hev v) (continuous_const (y := Complex.I * v))
  · simp [ha]

/-- The admissible structures split over `V` are the smooth paths with the admitted values. -/
theorem structuresSplitOver_eq_smoothPaths (V : Set H.Surface) :
    H.structuresSplitOver V =
      FloerAnalysis.PathSpace.smoothPaths ℂ (splitStructureValues H V) := by
  ext J
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1 h.1
    refine ⟨h2, fun s hs a v => ⟨h1 s hs a v, ?_, fun ha => (h.2 s hs).2 a ha v⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact ((h.2 s hs).1 a v hv).le
  · refine ⟨FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.2
      ⟨fun s hs a v => (h.2 s hs a v).1, h.1⟩, fun s hs =>
        ⟨fun a v => ?_, fun a ha v => (h.2 s hs a v).2.2 ha⟩⟩
    exact im_conj_mul_pos_of_nonneg (fun w => (h.2 s hs a w).1) (fun w => (h.2 s hs a w).2.1)

/-- The admissible structures split over `V` form a Baire space. -/
theorem baireSpace_structuresSplitOver (V : Set H.Surface) :
    BaireSpace (H.structuresSplitOver V) := by
  rw [structuresSplitOver_eq_smoothPaths]
  exact FloerAnalysis.PathSpace.baireSpace_smoothPaths fun s _ a =>
    isClosed_splitStructureValues H V s a

/-- Properties of generic structures can be intersected. -/
theorem holdsForGenericStructure_and {P Q : H.StructureFamily → Prop}
    (hP : H.HoldsForGenericStructure P) (hQ : H.HoldsForGenericStructure Q) :
    H.HoldsForGenericStructure fun J => P J ∧ Q J := by
  intro V h1 h2 h3
  have := baireSpace_structuresSplitOver H V
  obtain ⟨G, hG, hGd, hGP⟩ := hP V h1 h2 h3
  obtain ⟨G', hG', hG'd, hG'Q⟩ := hQ V h1 h2 h3
  exact ⟨G ∩ G', hG.inter hG', hGd.inter_of_Gδ hG hG' hG'd, fun J hJ =>
    ⟨hGP J hJ.1, hG'Q J hJ.2⟩⟩

/-- The puncture has neighbourhoods over which structures may be split. -/
theorem exists_splitRegion :
    ∃ V, IsOpen V ∧ H.puncture ∈ V ∧ closure V ⊆ H.endChart.source := by
  obtain ⟨hp, h0, ht, -, -⟩ := H.endChart_spec
  refine ⟨H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 2),
    H.endChart.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, by simp [h0]⟩, ?_⟩
  have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ H.endChart.target := by
    rw [ht]
    exact Metric.closedBall_subset_ball (by norm_num)
  refine (closure_minimal ?_ (((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono hsub)).isClosed)).trans ?_
  · rintro a ⟨ha, hb⟩
    exact ⟨H.endChart a, Metric.ball_subset_closedBall hb, H.endChart.left_inv ha⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact H.endChart.map_target (hsub hw)

/-- The complex structure of the surface is an admissible structure split everywhere. -/
theorem smul_I_mem_structuresSplitOver (V : Set H.Surface) :
    ((fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) :
      EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V :=
  ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun s _ => ⟨fun a v hv => by
    show 0 < ((starRingEnd ℂ) v * (Complex.I * v)).im
    rw [mul_left_comm, Complex.conj_mul']
    simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hv) 2, fun _ _ _ => rfl⟩⟩

/-- There are structures split over any set. -/
theorem nonempty_structuresSplitOver (V : Set H.Surface) : Nonempty (H.structuresSplitOver V) :=
  ⟨⟨_, smul_I_mem_structuresSplitOver H V⟩⟩

/-- A property of generic structures holds for some admissible structure. -/
theorem exists_of_holdsForGenericStructure {P : H.StructureFamily → Prop}
    (hP : H.HoldsForGenericStructure P) :
    ∃ V, IsOpen V ∧ H.puncture ∈ V ∧ closure V ⊆ H.endChart.source ∧
      ∃ J ∈ H.structuresSplitOver V, P J := by
  obtain ⟨V, h1, h2, h3⟩ := exists_splitRegion H
  obtain ⟨G, -, hG, hGP⟩ := hP V h1 h2 h3
  have := nonempty_structuresSplitOver H V
  obtain ⟨J, hJ⟩ := hG.nonempty
  exact ⟨V, h1, h2, h3, J, J.2, hGP J hJ⟩

end BorderedFloer
