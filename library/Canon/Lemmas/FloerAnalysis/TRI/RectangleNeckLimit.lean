/-
The charts of a sequence of plumbed rectangles of growing height in moved coordinates.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.TRI.NeckEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBand
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTopCoordinates

/-!
# The ends and the neck in moved coordinates

When the height of a plumbed rectangle grows, each of its parts is read in the coordinates of the
strip moved to its middle vertex.  Deep in the two ends that it keeps and in the neck the
structures are exactly paths, so these are bounded ends and a bounded neck of the equations of the
paths, and near the middle vertex the time of the strip is bounded (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.IsHolomorphicRectangle.isStripSolution_shift`: the equation in moved coordinates.
* `FloerAnalysis.MultiAnalyticData.isBoundedEnd_chart`,
  `FloerAnalysis.MultiAnalyticData.isBoundedNeck_chart`: ends and necks in given charts.
* `FloerAnalysis.MultiAnalyticData.isBoundedEnd_shift`,
  `FloerAnalysis.MultiAnalyticData.isBoundedNeck_shift`: the ends and the neck.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- In the chart at `-1` the time of the strip is less than one before the time `-11/50`. -/
theorem abs_im_stripInv_negI_mul_stripMap_lt {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1)
    (ht : w.im ≤ -(11 / 50)) : |(stripInv (-I * stripMap w)).im| < 1 := by
  have hE : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by rw [norm_exp]; simp
  have h3 : 83 / 50 ≤ ‖cexp (π * I * w)‖ := by
    rw [hE]
    have h := Real.add_one_le_exp (-(π * w.im))
    have hp : π * w.im ≤ π * -(11 / 50) := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
    linarith [Real.pi_gt_three]
  have h1 : cexp (π * I * w) + 1 ≠ 0 := fun e => by
    rw [add_eq_zero_iff_eq_neg] at e
    rw [e, norm_neg, norm_one] at h3
    linarith
  obtain ⟨-, hH⟩ := halfPlanePoint_negI_mul_stripMap
    (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2) h1
  rw [im_stripInv, hH, norm_div, abs_div, abs_neg, abs_of_pos Real.pi_pos,
    div_lt_one Real.pi_pos]
  set E := cexp (π * I * w)
  have hp : 0 < ‖E + 1‖ := norm_pos_iff.2 h1
  have e₁ : ‖E + 1‖ ≤ ‖E‖ + 1 := (norm_add_le E 1).trans_eq (by rw [norm_one])
  have e₂ : ‖E‖ - 1 ≤ ‖E + 1‖ := by
    simpa using norm_sub_norm_le E (-1)
  have e₃ : ‖E - 1‖ ≤ ‖E‖ + 1 := (norm_sub_le E 1).trans_eq (by rw [norm_one])
  have e₄ : ‖E‖ - 1 ≤ ‖E - 1‖ := by
    simpa using norm_sub_norm_le E 1
  have hlo : 1 / (101 / 25) ≤ ‖E - 1‖ / ‖E + 1‖ := by
    rw [le_div_iff₀ hp]
    linarith
  have hhi : ‖E - 1‖ / ‖E + 1‖ ≤ 101 / 25 := by
    rw [div_le_iff₀ hp]
    linarith
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hlo)
  have hl' := Real.one_sub_inv_le_log_of_pos (lt_of_lt_of_le (by norm_num) hlo)
  have hinv : (‖E - 1‖ / ‖E + 1‖)⁻¹ ≤ 101 / 25 := by
    simpa using inv_anti₀ (by norm_num) hlo
  rw [abs_lt]
  constructor <;> linarith [Real.pi_gt_d2]

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- Maps that agree with a bounded piece on the closed strip are one. -/
theorem IsBoundedPiece.congr_strip {T₀ T₁ : Set X} {e : X → W} {D : Set (ℝ × ℝ)}
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v v' : ℕ → ℝ × ℝ → X} (h : IsBoundedPiece T₀ T₁ e D J J' v)
    (heq : ∀ n, EqOn (v' n) (v n) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    IsBoundedPiece T₀ T₁ e D J J' v' := by
  refine ⟨h.target, h.isOpen, fun n => (h.solution n).congr_strip fun p hp => heq n hp.2,
    h.family, fun η hη δ hδ => ?_, h.tendsto_coeff⟩
  obtain ⟨ρ, hρ, hsm⟩ := h.small η hη δ hδ
  refine ⟨ρ, hρ, fun n z hz s hs hzD => (le_of_eq ?_).trans (hsm n z hz s hs hzD)⟩
  refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
    measurableSet_closedBall) fun w hw => ?_
  rw [Filter.EventuallyEq.fderiv_eq]
  exact eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) fun q hq => congrArg e (heq n hq)

end Pieces

/-- The translation of the disc as a map of the plane. -/
theorem coe_diskShift_eq_stripShift (c : ℝ) (z : closedBall (0 : ℂ) 1) :
    (diskShift c z : ℂ) = stripShift c z := by
  simp [diskShift, stripShift, shiftParam]

/-- A map moved by a translation, in a chart. -/
theorem cornerForm_comp_diskShift {X : Type*} [TopologicalSpace X] (c : ℝ) (r : Circle)
    (u : C(closedBall (0 : ℂ) 1, X)) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    cornerForm (r : ℂ) (diskExtension (u.comp (diskShift c))) p =
      diskExtension u (stripShift c (discChart r (p.1 + p.2 * I))) := by
  have hz := mem_closedBall_zero_iff.2
    (norm_discChart_le (Circle.norm_coe r) (re_coord_mem hp))
  rw [cornerForm, StripDisc.diskExtension_apply hz, ContinuousMap.comp_apply,
    StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2
      (norm_stripShift_le c (mem_closedBall_zero_iff.1 hz)))]
  exact congrArg u (Subtype.ext (coe_diskShift_eq_stripShift c _))

/-- A translated chart of the strip is the chart at a later time. -/
theorem stripShift_discChart_one (c : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    stripShift c (discChart 1 (p.1 + p.2 * I)) =
      discChart 1 (((p + (0, c)).1 : ℂ) + ((p + (0, c)).2 : ℂ) * I) := by
  have h := stripShift_trianglePoint c (x := p) hp
  simpa [trianglePoint, discChart] using h

/-- In a moved chart a rectangle solves the equation on open sets whose left edge avoids the two
middle vertices. -/
theorem IsHolomorphicRectangle.isStripSolution_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {Ta Tb Tc Td T₀ : Set X} {h : ℝ}
    {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) (c : ℝ) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hleft : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D →
      t + c ≠ 0 ∧ t + c ≠ h ∧ f (stripMap (((t + c : ℝ) : ℂ) * I)) ∈ T₀) :
    IsStripSolution T₀ Ta (fun p => J (stripShift c (discChart 1 (p.1 + p.2 * I)))) D
      fun p => f (stripShift c (discChart 1 (p.1 + p.2 * I))) := by
  have hc : Continuous fun p : ℝ × ℝ => p + ((0 : ℝ), -c) := continuous_id.add continuous_const
  have h' := (hf.isStripSolution (T₀ := T₀) (hD.preimage hc) fun t ht => by
    have := hleft (t + -c) (by simpa using ht)
    simpa using this).translate_preimage c
  have hset : (fun z : ℝ × ℝ => z + (0, c)) ⁻¹' ((fun p : ℝ × ℝ => p + (0, -c)) ⁻¹' D) = D := by
    ext p
    show p + ((0 : ℝ), c) + (0, -c) ∈ D ↔ p ∈ D
    rw [show p + ((0 : ℝ), c) + (0, -c) = p by ext <;> simp]
  rw [hset] at h'
  refine (h'.congr_strip fun p hp => ?_).congr_structure fun p hp => ?_
  · show _ = cornerForm 1 f _
    rw [cornerForm, stripShift_discChart_one c hp.2]
  · rw [stripShift_discChart_one c ⟨Ioo_subset_Icc_self hp.2.1, mem_univ _⟩]

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {c₀ c₁ : Fin N} {s : ℕ → ℝ} {A : ℝ}
  {Q : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

include he in
/-- **An end in a chart.**  Beyond the time `T` of an end on which the structures are the path
`Q`, maps that are the rectangles in the charts `κ n` are a bounded end. -/
theorem isBoundedEnd_chart (hne : c₀ ≠ c₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {T : ℝ}
    {κ : ℕ → ℂ → ℂ}
    (hsq : HasSmallSquares e (fun _ => {p | T < σ * p.2})
      fun n p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hv : ∀ n, EqOn (v n) (fun p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hs : ∀ n, IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
      (fun p => J n (κ n (p.1 + p.2 * I))) {p | T < σ * p.2}
      fun p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
    (heq : ∀ n, ∀ p ∈ {p : ℝ × ℝ | T < σ * p.2} ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      J n (κ n (p.1 + p.2 * I)) = Q p.1)
    (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he _ _ hne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) e
      {p | T < σ * p.2} σ (T + 2) A (fun _ p => Q p.1) (fun p => Q p.1) Q v := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hpsq, hcont, hcor⟩ := Δ.path_facts hQ hne
  have hp := (isBoundedPiece_polygon he hne (U := {p : ℝ × ℝ | T < σ * p.2})
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd)) hsq (F := fun p => Q p.1)
    (fun δ _ => ⟨_, (Δ.pairData c₀ c₁ hne).toNearlySymmetricData.isStructureFamily_const hQ ℕ,
      fun _ _ _ _ => rfl⟩)
    (fun x z hz _ y hy => hcont x z hz y hy) hs heq).congr_strip (v' := v) hv
  refine ⟨hp, hσ, fun z _ hzT w hw => ?_, hA, ⟨fun _ => Q, fun _ _ _ _ => rfl, hcont⟩, hpsq,
    hcont, hcor⟩
  have h := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 hw))
  rw [Real.dist_eq, abs_le] at h
  show T < σ * w.2
  rcases hσ with rfl | rfl <;> linarith [h.1, h.2]

include he in
/-- **An end in moved coordinates.**  Beyond the time `T` of an end on which the structures are
the path `Q`, the moved rectangles are a bounded end. -/
theorem isBoundedEnd_shift (hne : c₀ ≠ c₁) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {r : Circle} {T : ℝ}
    (hsq : HasSmallSquares e (fun _ => {p | T < σ * p.2}) fun n p =>
      diskExtension (u n) (stripShift (s n) (discChart r (p.1 + p.2 * I))))
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hs : ∀ n, IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
      (fun p => J n (stripShift (s n) (discChart r (p.1 + p.2 * I)))) {p | T < σ * p.2}
      fun p => diskExtension (u n) (stripShift (s n) (discChart r (p.1 + p.2 * I))))
    (heq : ∀ n, ∀ p ∈ {p : ℝ × ℝ | T < σ * p.2} ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      J n (stripShift (s n) (discChart r (p.1 + p.2 * I))) = Q p.1)
    (hA : ∀ n, dirichletIntegral (e ∘ fun p : ℝ × ℝ =>
      diskExtension (u n) (stripShift (s n) (discChart r (p.1 + p.2 * I)))) univ ≤
        ENNReal.ofReal A) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he _ _ hne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) e
      {p | T < σ * p.2} σ (T + 2) A (fun _ p => Q p.1) (fun p => Q p.1) Q
      fun n => cornerForm (r : ℂ) (diskExtension ((u n).comp (diskShift (s n)))) :=
  Δ.isBoundedEnd_chart he hne hσ (κ := fun n w => stripShift (s n) (discChart r w)) hsq
    (fun _ _ hp => cornerForm_comp_diskShift _ r _ hp) hQ hs heq fun n =>
      (le_of_eq (dirichletIntegral_congr (fun _ hp => congrArg e (cornerForm_comp_diskShift _ r _
        ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)) MeasurableSet.univ)).trans (hA n)

include he in
/-- **The neck in a chart.**  On bands on which the structures are the path `Q`, maps that are
the rectangles in the charts `κ n` are a bounded neck. -/
theorem isBoundedNeck_chart (hne : c₀ ≠ c₁) {b c : ℕ → ℝ} (hbc : ∀ n, b n ≤ c n)
    {κ : ℕ → ℂ → ℂ}
    (hsq : HasSmallSquares e (fun n => neckDomain (b n - 1) (c n + 1))
      fun n p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hv : ∀ n, EqOn (v n) (fun p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hs : ∀ n, IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
      (fun p => J n (κ n (p.1 + p.2 * I))) (neckDomain (b n - 1) (c n + 1))
      fun p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
    (heq : ∀ n, ∀ p ∈ neckDomain (b n - 1) (c n + 1) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      J n (κ n (p.1 + p.2 * I)) = Q p.1)
    (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he _ _ hne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedNeck (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) e
      A b c Q v := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨-, hcont, hcor⟩ := Δ.path_facts hQ hne
  have hsub : ∀ n, neckDomain (b n) (c n) ⊆ neckDomain (b n - 1) (c n + 1) := fun n p hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  refine ⟨he _ _ hne, hbc, fun n => ?_,
    (Δ.pairData c₀ c₁ hne).toNearlySymmetricData.isStructureFamily_const hQ Unit,
    fun η hη => ?_, hA, hcont, hcor⟩
  · have hopen : IsOpen (neckDomain (b n) (c n)) :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
    exact (((hs n).congr_structure fun p hp => (heq n p hp).symm).congr_strip
      fun p hp => hv n hp.2).mono hopen (hsub n)
  · obtain ⟨ρ, hρ, hmain⟩ := hsq η hη (1 / 2) one_half_pos
    refine ⟨ρ, hρ, fun n z hz t ht hzD => ?_⟩
    rcases lt_or_ge t 0 with ht0 | ht0
    · simp [closedBall_eq_empty.2 ht0]
    obtain ⟨h1, h2⟩ := hzD (mem_closedBall_self ht0)
    refine (le_of_eq ?_).trans (hmain n z hz t ht fun w hw => ?_)
    · refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        measurableSet_closedBall) fun w hw => ?_
      rw [Filter.EventuallyEq.fderiv_eq]
      exact eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) fun q hq => congrArg e (hv n hq)
    · have h := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 hw))
      rw [Real.dist_eq, abs_le] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩

include he in
/-- **The neck in moved coordinates.**  On bands on which the structures are the path `Q`, the
moved rectangles are a bounded neck. -/
theorem isBoundedNeck_shift (hne : c₀ ≠ c₁) {b c : ℕ → ℝ} (hbc : ∀ n, b n ≤ c n)
    (hsq : HasSmallSquares e (fun n => neckDomain (b n - 1) (c n + 1)) fun n p =>
      diskExtension (u n) (stripShift (s n) (discChart 1 (p.1 + p.2 * I))))
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hs : ∀ n, IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
      (fun p => J n (stripShift (s n) (discChart 1 (p.1 + p.2 * I))))
      (neckDomain (b n - 1) (c n + 1))
      fun p => diskExtension (u n) (stripShift (s n) (discChart 1 (p.1 + p.2 * I))))
    (heq : ∀ n, ∀ p ∈ neckDomain (b n - 1) (c n + 1) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      J n (stripShift (s n) (discChart 1 (p.1 + p.2 * I))) = Q p.1)
    (hA : ∀ n, dirichletIntegral (e ∘ fun p : ℝ × ℝ =>
      diskExtension (u n) (stripShift (s n) (discChart 1 (p.1 + p.2 * I)))) univ ≤
        ENNReal.ofReal A) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he _ _ hne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedNeck (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) e
      A b c Q fun n => cornerForm 1 (diskExtension ((u n).comp (diskShift (s n)))) := by
  have hform : ∀ n, EqOn (cornerForm 1 (diskExtension ((u n).comp (diskShift (s n)))))
      (fun p => diskExtension (u n) (stripShift (s n) (discChart 1 (p.1 + p.2 * I))))
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun n p hp => by
    simpa using cornerForm_comp_diskShift (s n) 1 (u n) hp
  exact Δ.isBoundedNeck_chart he hne hbc (κ := fun n w => stripShift (s n) (discChart 1 w)) hsq
    hform hQ hs heq fun n =>
      (le_of_eq (dirichletIntegral_congr (fun p hp => congrArg e (hform n
        ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)) MeasurableSet.univ)).trans (hA n)

end MultiAnalyticData

end FloerAnalysis
