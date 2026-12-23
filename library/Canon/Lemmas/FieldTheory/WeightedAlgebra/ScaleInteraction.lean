/-
The interactions at the special scales of a theory without loops and its inner translations.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Interactions
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.InteractionLine
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.ScaleLimit
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.SlotPotential
import Canon.Lemmas.FieldTheory.WeightedAlgebra.CounitDerivation
import Canon.Lemmas.FieldTheory.WeightedAlgebra.ScaleKernel

/-!
# Inner translations of the interactions at the special scales

The translations of the theory of a weighted algebra are commutators with affine vector fields, a
constant and a derivation.  At the scale of radius `r` the linear part changes by a potential.  For
a quantisation without loops the vector field at a scale takes the interaction there to the
quadratic functional that the constant makes of the classical interaction: the value does not depend
on the scale, and has this limit at small scales.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.tendstoSmoothly_applyAt_scaleOp`: the linear parts at
  small scales.
* `BVTheory.WeightedAlgebra.TranslationGhosts.scaleField_interaction`: the value at a scale.
* `BVTheory.WeightedAlgebra.TranslationGhosts.scaleField_interaction_line`: the value between two
  scales.
-/

open scoped Manifold ContDiff Matrix Topology
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables Set Filter

noncomputable section

namespace BVTheory.WeightedAlgebra.TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} {G : A.TranslationGhosts} {K : A.Contractions}

/-- The linear part of the vector field at a scale in one place of an array: the derivation and the
potential of an array. -/
theorem applyAt_scaleOp (i : Fin (n + 1)) {k : ℕ} (p : Fin k) {s : Kernel A.fields k}
    (hs : IsSmoothKernel s) (r : ℝ) :
    applyAt 1 (G.scaleOp K i r) p s = applyAt 1 (matrixOp (G.matrix i)) p s +
      applyAt 0 (ballPotential r : FieldOp A.fields) p
        (applyAt 1 (K.gaugeOp ∘ G.ghostOp i : FieldOp A.fields) p s) := by
  have hg := (G.isFieldOperator_ghostOp i).isProperFieldMap
  have e : applyAt 1 (ballPotential r ∘ K.gaugeOp ∘ G.ghostOp i : FieldOp A.fields) p s =
      applyAt 1 (K.gaugeOp ∘ ballPotential r ∘ G.ghostOp i : FieldOp A.fields) p s :=
    applyAt_congr_op (fun u hu => ballPotential_firstOrder
      (contMDiff_iff_contDiff.1 (hg.contMDiff_apply hu)) r _) 1 p hs
  rw [(isTransposePair_ballPotential (fun _ => rfl) r).left.applyAt_applyAt_self
    (K.isFieldOperator_gaugeOp.isProperFieldMap.comp hg) 0 1 p hs, zero_add, e]
  exact funext₂ fun x α => mul_add _ _ _

/-- **The linear parts at small scales tend to the derivation** in each place of an array. -/
theorem tendstoSmoothly_applyAt_scaleOp (i : Fin (n + 1)) {k : ℕ} (p : Fin k)
    {s : Kernel A.fields k} (hs : IsSmoothKernel s) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoSmoothly (powModel (n + 1) k) (fun j => applyAt 1 (G.scaleOp K i (r j)) p s)
      (applyAt 1 (matrixOp (G.matrix i)) p s) := by
  have hR := (K.isFieldOperator_gaugeOp.isProperFieldMap.comp
    (G.isFieldOperator_ghostOp i).isProperFieldMap).isSmoothKernel_applyAt 1 p hs
  have hM := (G.isFieldOperator_matrix i).isProperFieldMap.isSmoothKernel_applyAt 1 p hs
  have h := (tendstoSmoothly_const hM).add (tendstoSmoothly_applyAt_ballPotential 0 p hR hr)
  simp only [Pi.zero_apply, add_zero] at h
  simp only [applyAt_scaleOp i p hs]
  exact h

/-- The supports of the linear parts at the scales below one, in one place of an array. -/
theorem tsupport_applyAt_scaleOp_subset (i : Fin (n + 1)) {k : ℕ} (p : Fin k)
    {s : Kernel A.fields k} (hs : IsSmoothKernel s) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    tsupport (applyAt 1 (G.scaleOp K i r) p s) ⊆ Metric.cthickening 1 (tsupport s) := by
  refine closure_minimal (fun x hx => by_contra fun hn => hx (funext fun α => ?_))
    Metric.isClosed_cthickening
  rw [applyAt_eq, G.scaleOp_apply_eq_zero i K hr
    (contMDiff_iff_contDiff.1 (hs.contMDiff_slotField p x α)) fun y hy => ?_]
  · simp
  have hy' : Function.update x p y ∉ tsupport s := fun h => hn <|
    Metric.mem_cthickening_of_dist_le _ _ _ _ h ((dist_pi_le_iff zero_le_one).2 fun q => ?_)
  · have hc : Continuous fun y => Function.update x p y := by fun_prop
    filter_upwards [hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hy')] with z hz
    exact funext fun c => congrFun hz _
  · rcases eq_or_ne q p with rfl | hq
    · simpa [dist_comm] using (Metric.mem_closedBall.1 hy).trans hr1
    · simp [hq]

variable (h : G.IsCompatible K) (hf : K.gaugeFixing.IsFlat) (I : Quantisation K.gaugeFixing)

/-- The quadratic functional is the contraction of the interaction with the constant. -/
theorem ghostTerm_eq (i : Fin (n + 1)) : G.ghostTerm i =
    affineDerivation (fun _ a => -G.ghost i a) 0 (toClassicalTheory A.theory).interaction := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · rw [ghostTerm, onSmooth_apply _ hw, affineDerivation_zero_apply _
      (toClassicalTheory A.theory).isDistribution_interaction hw]
  · simp [ghostTerm, affineDerivation, onSmooth_of_not _ hw]

include h in
/-- The derivation takes the classical interaction to the quadratic functional. -/
theorem affineDerivation_matrixOp (i : Fin (n + 1)) {m : ℕ} {w : Kernel A.fields m}
    (hw : IsTestKernel w) : affineDerivation (fun _ a => -G.ghost i a) (matrixOp (G.matrix i))
      (toClassicalTheory A.theory).interaction m w = G.ghostTerm i m w := by
  rw [affineDerivation_apply _ _ _ hw.1, ghostTerm, onSmooth_apply _ hw.1, add_eq_left]
  exact G.sum_interaction_applyAt h.sum_der_counit i m hw.parity

/-- The interaction is cubic. -/
theorem interaction_eq_zero_of_ne {k : ℕ} (hk : k ≠ 3) : interaction A.theory k = 0 := by
  rcases lt_or_gt_of_ne hk with hk | hk
  · exact interaction_eq_zero _ hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 + 1 := ⟨k - 4, by omega⟩
  funext s
  simp [interaction, extendTest, actionTerm, pairingFunctional, applyFirst, bracket]

include h in
/-- The vector field at a scale moves to that at another one along the flow of interactions. -/
theorem isAffineFlow_scaleOp (i : Fin (n + 1)) {r s : ℝ} {hr : 0 < r} {hs : 0 < s}
    {P : Kernel A.fields 2} (hP : IsPropagatorDifference (hf.scale hr) (hf.scale hs) P) :
    IsAffineFlow P (fun _ a => -G.ghost i a) (G.scaleOp K i r)
      (G.scaleOp K i s - G.scaleOp K i r)
      (Pi.single 0 (toClassicalTheory A.theory).interaction) where
  isOddAffineField :=
    { toIsOddFieldMap := G.isOddFieldMap_scaleOp i K r
      contMDiff := contMDiff_const
      apply_eq_zero := fun _ _ hc => G.ghost_eq_zero i hc
      projectField_eq := projectField_euclideanBundle _ _ }
  isOddFieldMap := by
    have hr := G.isOddFieldMap_scaleOp i K r
    have hs := G.isOddFieldMap_scaleOp i K s
    rw [show G.scaleOp K i s - G.scaleOp K i r = G.scaleOp K i s + (-1 : ℝ) • G.scaleOp K i r by
      module]
    exact ⟨hs.isProperFieldMap.add (hr.isProperFieldMap.const_smul _),
      hs.isHomogeneousFieldMap.add (hr.isHomogeneousFieldMap.const_smul _), hs.odd⟩
  sum_applyAt := sum_applyAt_scaleOp_propagator h i hf hr hs hP r
  sum_applyAt_map := by
    have e : ∀ j, applyAt 1 (G.scaleOp K i s - G.scaleOp K i r) j P =
        applyAt 1 (G.scaleOp K i s) j P - applyAt 1 (G.scaleOp K i r) j P := fun j =>
      funext₂ fun x α => mul_sub _ _ _
    simp only [e, Finset.sum_sub_distrib, sum_applyAt_scaleOp_propagator h i hf hr hs hP, sub_zero]
  isInteraction := (toClassicalTheory A.theory).isInteraction_single
  apply_eq_zero j l hjl := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Pi.single_eq_same]
      exact interaction_eq_zero_of_ne fun hl => hjl ⟨rfl, hl⟩
    · rw [Pi.single_eq_of_ne hj]
      rfl
  kernelField_eq v hv := by
    rw [Pi.single_eq_same, ← ghostTerm_eq, kernelField_ghostTerm_propagator i hf hr hs hP hv]
    rfl

variable (hI : ∀ (r : ℝ) (hr : 0 < r) (j : ℕ), j ≠ 0 → I.interaction (hf.scale hr) j = 0)
  (i : Fin (n + 1)) {r : ℝ} (hr : 0 < r)
include h hI

/-- **The vector field at a scale takes the interaction to the quadratic functional**, for a
quantisation without loops at the special scales. -/
theorem affineDerivation_scaleOp_interaction (j : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel A.fields m}
    (hw : IsTestKernel w) :
    affineDerivation (fun _ a => -G.ghost i a) (G.scaleOp K i r)
      (I.interaction (hf.scale hr) j) m w =
        affineDerivation (fun _ a => -G.ghost i a) 0
          ((Pi.single 0 (toClassicalTheory A.theory).interaction : Series A.fields) j) m w := by
  induction hN : seriesRank (j, m) using Nat.strong_induction_on generalizing r j m with
  | _ N ih =>
  subst hN
  rcases eq_or_ne j 0 with rfl | hj
  swap
  · rw [hI r hr j hj, Pi.single_eq_of_ne hj, map_zero, map_zero]
  have hρ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hρ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    simp
  have hlim := (hf.tendsToZero_scale hρ h0).tendsto_affineDerivation
    (hf.propagatorsTendToZero_scale hρ h0) (I.isInteractionSequence (hf.tendsToZero_scale hρ h0)
      (hf.propagatorsTendToZero_scale hρ h0)) (g := fun _ a => -G.ghost i a) contMDiff_const hm hw
    (hw.2.cthickening (r := 1)) (A := fun k => G.scaleOp K i (1 / ((k : ℝ) + 1)))
    (fun k p => (tsupport_applyAt_scaleOp_subset i p hw.1.parity (hρ k).le (hρ1 k)).trans
      (Metric.cthickening_subset_of_subset 1 (tsupport_parity_subset w)))
    fun p => tendstoSmoothly_applyAt_scaleOp i p hw.1.parity h0
  rw [affineDerivation_matrixOp h i hw] at hlim
  rw [Pi.single_eq_same, ← ghostTerm_eq]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ?_) hlim
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (hf.scale hr) (hf.scale (hρ k))
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := isRGFlow_iff_isInteractionLine.1 (I.isRGFlow _ _ P hP)
  have e := (isAffineFlow_scaleOp h hf i hP).affineDerivation_eq hP.isContractionKernel hγ hm
    (fun j l hjl hl v hv => by rw [hγ0]; exact ih _ hjl hr j hl hv rfl) 1 hw
  rw [hγ0, hγ1] at e
  simpa using e.symm

/-- The same with the values written out. -/
theorem scaleField_interaction {m : ℕ} (hm : 0 < m) {w : Kernel A.fields m} (hw : IsTestKernel w) :
    I.interaction (hf.scale hr) 0 (1 + m)
        (insertField (fun _ a => -G.ghost i a) (BVTheory.parity w)) +
      opDerivation (G.scaleOp K i r) (I.interaction (hf.scale hr) 0 m) w = G.ghostTerm i m w := by
  rw [← affineDerivation_apply _ _ _ hw.1, affineDerivation_scaleOp_interaction h hf I hI i hr 0 hm
    hw, Pi.single_eq_same, ghostTerm_eq]

/-- **On the line between two scales** the combination of their vector fields takes the interaction
to the quadratic functional. -/
theorem scaleField_interaction_line {s : ℝ} (hs : 0 < s) (t : ℝ) (j : ℕ) {m : ℕ} (hm : 0 < m)
    {w : Kernel A.fields m} (hw : IsTestKernel w) :
    I.interaction (Parametrix.line (hf.scale hr) (hf.scale hs) t) j (1 + m)
        (insertField (fun _ a => -G.ghost i a) (BVTheory.parity w)) +
      (1 - t) * opDerivation (G.scaleOp K i r)
        (I.interaction (Parametrix.line (hf.scale hr) (hf.scale hs) t) j m) w +
      t * opDerivation (G.scaleOp K i s)
        (I.interaction (Parametrix.line (hf.scale hr) (hf.scale hs) t) j m) w =
      (Pi.single 0 (G.ghostTerm i) : Series A.fields) j m w := by
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (hf.scale hr) (hf.scale hs)
  let γ : ℝ → Series A.fields := fun t =>
    I.interaction (Parametrix.line (hf.scale hr) (hf.scale hs) t)
  have hγ0 : γ 0 = I.interaction (hf.scale hr) := by simp [γ, Parametrix.line_zero]
  have hγ : IsInteractionLine P γ := ⟨fun t => I.isInteraction _, fun i m hm w hw t =>
    I.hasDerivAt_interaction (fun a b => Parametrix.isPropagatorDifference_line hP a b) i hm hw t⟩
  have hstart := fun (j : ℕ) {l : ℕ} (hl : 0 < l) {v : Kernel A.fields l} (hv : IsTestKernel v) =>
    affineDerivation_scaleOp_interaction h hf I hI i hr j hl hv
  have hA := isAffineFlow_scaleOp h hf i hP
  have e := (hA.affineDerivation_eq hP.isContractionKernel hγ hm
    (fun j l _ hl v hv => hγ0 ▸ hstart j hl hv) t hw).trans (hγ0 ▸ hstart j hm hw)
  have hd := (hγ.isInteraction t).isDistribution j m
  have hr' := hA.isOddAffineField.isProperFieldMap
  have hs' := (G.isOddFieldMap_scaleOp i K s).isProperFieldMap
  rw [affineDerivation_apply _ _ _ hw.1, opDerivation_add_smul hd hr'
    hA.isOddFieldMap.isProperFieldMap t hw, show G.scaleOp K i s - G.scaleOp K i r =
      G.scaleOp K i s + (-1 : ℝ) • G.scaleOp K i r by module,
    opDerivation_add_smul hd hs' hr' (-1) hw] at e
  have hq : (Pi.single 0 (G.ghostTerm i) : Series A.fields) j =
      affineDerivation (fun _ a => -G.ghost i a) 0
        ((Pi.single 0 (toClassicalTheory A.theory).interaction : Series A.fields) j) := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same, ghostTerm_eq]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  rw [hq, ← e]
  ring

end BVTheory.WeightedAlgebra.TranslationGhosts
