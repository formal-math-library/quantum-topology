/-
The translations of the quantum observables of the theory of a weighted algebra are null homotopic.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Homotopy
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Anticommutator
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.DegreeZero
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Interaction
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.ScaleDerivation
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Invariant
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Action
import Canon.Lemmas.FieldTheory.WeightedAlgebra.ScaleInteraction

/-!
# Inner translations of quantum observables

In the theory of a weighted algebra with translation ghosts the affine vector fields of a constant
and of the derivations at the special scales make derivations of the quantum observables of a
quantisation without loops.  Their commutators with the differential are the translations.

## Main definitions

* `BVTheory.WeightedAlgebra.TranslationGhosts.scaleDerivation`: the derivations at the scales.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.isScaleDerivation`: the flow intertwines them.
* `BVTheory.WeightedAlgebra.TranslationGhosts.scaleDifferential_scaleDerivation`: their commutators
  with the differential are the translations.
* `BVTheory.WeightedAlgebra.TranslationGhosts.exists_quantum_translationAction`: the translations
  act smoothly on the quantum observables, and the action is trivialised up to homotopy.
-/

open scoped Manifold ContDiff Matrix Topology
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables Set Filter

noncomputable section

namespace BVTheory.WeightedAlgebra.TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)}

section

variable (G : A.TranslationGhosts) (K : A.Contractions) (i : Fin (n + 1)) (r : ℝ)

/-- The derivation of the observables at the scale of radius `r`. -/
def scaleDerivation : Jet A.fields →ₗ[ℝ] Jet A.fields :=
  affineDerivation (fun _ a => -G.ghost i a) (G.scaleOp K i r)

/-- The affine vector field at the scale of radius `r`. -/
theorem isOddAffineField_scaleOp :
    IsOddAffineField (-1) (fun _ a => -G.ghost i a) (G.scaleOp K i r) where
  toIsOddFieldMap := G.isOddFieldMap_scaleOp i K r
  contMDiff := contMDiff_const
  apply_eq_zero _ _ hc := G.ghost_eq_zero i hc
  projectField_eq := projectField_euclideanBundle _ _

/-- It acts by a derivation of odd degree. -/
theorem isOddDerivation_scaleDerivation : IsOddDerivation (-1) (G.scaleDerivation K i r) :=
  (isOddAffineField_scaleOp G K i r).isOddDerivation

end

variable {G : A.TranslationGhosts} {K : A.Contractions} (h : G.IsCompatible K)
  (hf : K.gaugeFixing.IsFlat) {I : Quantisation K.gaugeFixing}
  (hI : ∀ (r : ℝ) (hr : 0 < r) (j : ℕ), j ≠ 0 → I.interaction (hf.scale hr) j = 0)
  (i : Fin (n + 1)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)

/-- The quadratic functional has two arguments. -/
theorem ghostTerm_eq_zero {m : ℕ} (hm : m ≠ 2) : G.ghostTerm i m = 0 := by
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [ghostTerm, onSmooth_apply _ hw]
    exact congrFun (interaction_eq_zero_of_ne (by omega)) _
  · simp [ghostTerm, onSmooth_of_not _ hw]

/-- The field that a kernel and the quadratic functional make is linear. -/
theorem kernelField_ghostTerm_eq {P : Kernel A.fields 2} {B : FieldOp A.fields}
    (hB : ∀ v : Kernel A.fields 1, IsSmoothKernel v →
      kernelField P (-1) (G.ghostTerm i) 1 v = linearInsertion B 1 v) (k : ℕ)
    {v : Kernel A.fields k} (hv : IsSmoothKernel v) :
    kernelField P (-1) (G.ghostTerm i) k v = linearInsertion B k v := by
  rcases eq_or_ne k 1 with rfl | hk
  · exact hB v hv
  · rw [linearInsertion_of_ne B hk]
    exact funext₂ fun z c => by simp [kernelField, ghostTerm_eq_zero i (m := 1 + k) (by omega)]

include h hI

/-- On the line between two scales the value of the derivations on the interactions is the quadratic
functional. -/
theorem isValueOnInteraction_line (t : ℝ) : IsValueOnInteraction
    ((1 - t) • G.scaleDerivation K i r + t • G.scaleDerivation K i s)
    (I.interaction (Parametrix.line (hf.scale hr) (hf.scale hs) t))
    (Pi.single 0 (G.ghostTerm i)) :=
  isValueOnInteraction_affineDerivation (isOddAffineField_scaleOp G K i r)
    (isOddAffineField_scaleOp G K i s) (I.isInteraction _) (sub_add_cancel 1 t) fun j _ hl _ hv =>
      scaleField_interaction_line h hf I hI i hr hs t j hl hv

/-- At a scale the value of the derivation on the interaction is the quadratic functional. -/
theorem isValueOnInteraction_scale : IsValueOnInteraction (G.scaleDerivation K i r)
    (I.interaction (hf.scale hr)) (Pi.single 0 (G.ghostTerm i)) := by
  simpa [Parametrix.line_zero] using isValueOnInteraction_line h hf hI i hr hr 0

/-- The derivations at two scales differ by the cross terms of the propagator with the quadratic
functional. -/
theorem scaleDerivation_sub {P : Kernel A.fields 2}
    (hP : IsPropagatorDifference (hf.scale hr) (hf.scale hs) P) {p : ℤ} {X : Series A.fields}
    (hX : ∀ j, IsClassicalObservable univ p (X j)) (j : ℕ) {m : ℕ} {w : Kernel A.fields m}
    (hw : IsTestKernel w) :
    G.scaleDerivation K i s (X j) m w - G.scaleDerivation K i r (X j) m w =
      -seriesCross P (Pi.single 0 (G.ghostTerm i)) X j m w := by
  have hPc := hP.isContractionKernel
  have hB := (isAffineFlow_scaleOp h hf i hP).isOddFieldMap
  have hS := fun r => (G.isOddFieldMap_scaleOp i K r).isProperFieldMap
  rw [(isValueOnInteraction_scale h hf hI i hr).seriesCross_eq_coderivation hPc.isSmoothKernel
    hPc.isProper hPc.apply_eq_zero hPc.projectKernel_eq hPc.reindex_eq
    (isOddDerivation_scaleDerivation G K i r) (I.isInteraction _)
    (fun l => Pi.single_eq_of_ne l.succ_ne_zero _) hX
    (N := linearInsertion (G.scaleOp K i s - G.scaleOp K i r))
    (fun k => hB.isProperFieldMap.isInsertion_linearInsertion hB.isHomogeneousFieldMap k)
    (fun k v hv => by
      rw [Pi.single_eq_same]
      refine kernelField_ghostTerm_eq i (fun v hv => ?_) k hv.1
      rw [kernelField_ghostTerm_propagator i hf hr hs hP hv]
      rfl) j hw, zero_add, hB.coderivation_linearInsertion (hX j), observableDerivation,
    opDerivationSmooth_apply _ _ hw.1, scaleDerivation, scaleDerivation,
    affineDerivation_apply _ _ _ hw.1, affineDerivation_apply _ _ _ hw.1,
    show G.scaleOp K i s - G.scaleOp K i r = G.scaleOp K i s + (-1 : ℝ) • G.scaleOp K i r by module,
    opDerivation_add_smul ((hX j).isDistribution m) (hS s) (hS r) (-1) hw,
    show p * -1 + -1 * (p + -1 + 0) = 2 * -p + 1 by ring, (even_two_mul (-p)).add_one.neg_one_zpow]
  ring

/-- **The flow of observables intertwines the derivations** at two scales. -/
theorem isObservableFlow_scaleDerivation {P : Kernel A.fields 2}
    (hP : IsPropagatorDifference (hf.scale hr) (hf.scale hs) P) {p : ℤ} {X Y : Series A.fields}
    (hX : ∀ j, IsClassicalObservable univ p (X j))
    (hXY : IsObservableFlow P (I.interaction (hf.scale hr)) X Y) :
    IsObservableFlow P (I.interaction (hf.scale hr)) (fun j => G.scaleDerivation K i r (X j))
      fun j => G.scaleDerivation K i s (Y j) :=
  have hPc := hP.isContractionKernel
  have hD := isOddAffineField_scaleOp G K i
  have hPD := fun t => (hD t).isInvariantContraction hPc.isSmoothKernel hPc.apply_eq_zero
    (sum_applyAt_scaleOp_propagator h i hf hr hs hP t)
  I.isObservableFlow_map hP (isOddDerivation_scaleDerivation G K i r)
    (isOddDerivation_scaleDerivation G K i s) (hPD r) (hPD s)
    (isValueOnInteraction_line h hf hI i hr hs)
    (fun _ hX j _ _ hw => scaleDerivation_sub h hf hI i hr hs hP hX j hw) hX hXY

omit h hI in
/-- The linear parts of the vector fields at small scales enlarge supports little. -/
theorem exists_forall_scaleOp_eq_zero {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (h0 : Tendsto r atTop (𝓝 0))
    {U C : Set (Rn (n + 1))} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ C₁ C', C ⊆ interior C₁ ∧ IsCompact C' ∧ C' ⊆ U ∧ ∀ᶠ j in atTop, ∀ u : Rn (n + 1) → _,
      ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, Fin A.fields.size → ℝ) ∞ u → (∀ y ∈ C', u =ᶠ[𝓝 y] 0) →
        ∀ x ∈ C₁, G.scaleOp K i (r j) u x = 0 := by
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_cthickening_subset_open hU hCU
  refine ⟨Metric.cthickening (δ / 2) C, Metric.cthickening δ C, ?_, hC.cthickening, hsub, ?_⟩
  · exact (Metric.self_subset_thickening (half_pos hδ) C).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  · filter_upwards [h0.eventually (eventually_lt_nhds (half_pos hδ))] with j hj u hu hu0 x hx
    refine G.scaleOp_apply_eq_zero i K (hr j).le (contMDiff_iff_contDiff.1 hu) fun y hy => hu0 y ?_
    refine Metric.cthickening_mono (by linarith) _ (Metric.cthickening_cthickening_subset (hr j).le
      (half_pos hδ).le C (Metric.mem_cthickening_of_dist_le _ _ _ _ hx hy))

/-- **The derivations at the special scales** are a derivation of the quantum observables. -/
theorem isScaleDerivation {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (h0 : Tendsto r atTop (𝓝 0)) :
    I.IsScaleDerivation (fun j => hf.scale (hr j)) (-1) fun j => G.scaleDerivation K i (r j) :=
  IsOddAffineField.isScaleDerivation (fun j => isOddAffineField_scaleOp G K i (r j))
    (fun j _ hP _ _ _ hX hXY =>
      isObservableFlow_scaleDerivation h hf hI i (hr 0) (hr j) hP hX hXY)
    fun _ _ hU hC hCU => exists_forall_scaleOp_eq_zero i hr h0 hU hC hCU

omit hI in
/-- The derivations at a scale anticommute. -/
theorem scaleDerivation_anticomm (i j : Fin (n + 1)) (r : ℝ) {p : ℤ} {X : Jet A.fields}
    (hX : IsClassicalObservable univ p X) : G.scaleDerivation K i r (G.scaleDerivation K j r X) =
      -G.scaleDerivation K j r (G.scaleDerivation K i r X) :=
  eq_neg_of_add_eq_zero_left <| (isOddAffineField_scaleOp G K i r).affineDerivation_anticomm_eq_zero
    hX (isOddAffineField_scaleOp G K j r)
    (by rw [G.scaleOp_ghost, G.scaleOp_ghost, add_zero]) fun _ hu =>
      h.scaleOp_scaleOp i j (contMDiff_iff_contDiff.1 hu) r

omit h hI in
/-- The differential of a constant. -/
theorem differential_const (c : Fin A.size → ℝ) :
    (toClassicalTheory A.theory).differential (fun _ => c) = 0 := by
  funext x
  refine (congrFun (congrFun A.toFieldOp_bracket _) x).trans <|
    (firstOrder_apply _ _ contDiff_const x).trans (Finset.sum_eq_zero fun j _ => ?_)
  rw [partialDeriv_const]
  exact map_zero (A.genMul j)

omit h hI in
/-- The field of the kernel of the BV Laplacian and the quadratic functional is the commutator of
the differential and the linear part, plus the translation. -/
theorem kernelField_ghostTerm_commutator {P : Kernel A.fields 2}
    (hP : IsRegularisedKernel (hf.scale hr) P) (k : ℕ) {v : Kernel A.fields k}
    (hv : IsSmoothKernel v) : kernelField P (-1) (G.ghostTerm i) k v =
      linearInsertion ((fun u => (toClassicalTheory A.theory).differential (G.scaleOp K i r u) +
        G.scaleOp K i r ((toClassicalTheory A.theory).differential u)) + partialDeriv i) k v := by
  refine kernelField_ghostTerm_eq i (fun v hv => ?_) k hv
  have hu : ContDiff ℝ ∞ fun y c => v (fun _ => y) fun _ => c := contDiff_pi.2 fun c =>
    (contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hv) fun _ => c).comp
      (contDiff_pi.2 fun _ => contDiff_id)
  have e := G.scaleOp_differential i K r hu
  rw [kernelField_ghostTerm_regularised i hf hr hP hv]
  show -ballMean r (G.ghostOp i fun y c => v (fun _ => y) fun _ => c) =
    (A.bracket 1).toFieldOp (G.scaleOp K i r fun y c => v (fun _ => y) fun _ => c) +
      G.scaleOp K i r ((A.bracket 1).toFieldOp fun y c => v (fun _ => y) fun _ => c) +
        partialDeriv i fun y c => v (fun _ => y) fun _ => c
  rw [add_comm ((A.bracket 1).toFieldOp _), e]
  abel

/-- **The commutators of the derivations with the differential are the translations**, at the scale
of the derivation. -/
theorem scaleDifferential_scaleDerivation {P : Kernel A.fields 2}
    (hP : IsRegularisedKernel (hf.scale hr) P) {p : ℤ} {X : Series A.fields}
    (hX : ∀ l, IsClassicalObservable univ p (X l)) (l : ℕ) :
    scaleDifferential (toClassicalTheory A.theory).differential P (I.interaction (hf.scale hr))
        (fun l => G.scaleDerivation K i r (X l)) l +
      G.scaleDerivation K i r (scaleDifferential (toClassicalTheory A.theory).differential P
        (I.interaction (hf.scale hr)) X l) = derivJet i (X l) := by
  set Q : FieldOp A.fields := (toClassicalTheory A.theory).differential
  have hQ : IsFieldOperator 1 Q := (toClassicalTheory A.theory).isEllipticComplex.isFieldOperator
  have hQ' : IsOddFieldMap 1 Q := hQ.isOddFieldMap odd_one
  have hA := isOddAffineField_scaleOp G K i r
  have hD := isOddDerivation_scaleDerivation G K i r
  have hE : ∀ x y, A.fields.proj x = A.fields.proj y := fun _ _ => rfl
  have hd : IsFieldOperator 0 (partialDeriv i : FieldOp A.fields) :=
    isFieldOperator_partialDeriv (fun _ => rfl) i
  let N : FieldOp A.fields := fun u => Q (G.scaleOp K i r u) + G.scaleOp K i r (Q u)
  have hN : IsProperFieldMap N := (hQ'.isProperFieldMap.comp hA.isProperFieldMap).add
    (hA.isProperFieldMap.comp hQ'.isProperFieldMap)
  have hN0 : IsHomogeneousFieldMap 0 N := (hQ'.isHomogeneousFieldMap.comp hA.isHomogeneousFieldMap
    hA.isProperFieldMap).add (hA.isHomogeneousFieldMap.comp hQ'.isHomogeneousFieldMap
      hQ'.isProperFieldMap)
  have hNd := hN.add hd.isProperFieldMap
  have hNd0 := hN0.add hd.isHomogeneousFieldMap
  have hDX : ∀ j, IsClassicalObservable univ (p + -1) (G.scaleDerivation K i r (X j)) := fun j =>
    hD.mem p _ (hX j)
  have hP0 : ∀ x α, A.fields.wordDegree α ≠ 1 → P x α = 0 := fun x _ => hP.apply_of_wordDegree_ne x
  have hS : ∀ {f : ℤ} {Y : Series A.fields}, (∀ j, IsClassicalObservable univ f (Y j)) →
      IsClassicalObservable univ (f + 1)
        (scaleDifferential Q P (I.interaction (hf.scale hr)) Y l) :=
    fun hY => isClassicalObservable_of_coeff fun m => scaleDifferential_mem hQ hP.1 hP.isProper hP0
      (I.isInteraction _) (fun j => (hY j).coeff) l m
  have hL : IsClassicalObservable univ p
      (scaleDifferential Q P (I.interaction (hf.scale hr))
        (fun l => G.scaleDerivation K i r (X l)) l + G.scaleDerivation K i r
          (scaleDifferential Q P (I.interaction (hf.scale hr)) X l)) :=
    isClassicalObservable_of_coeff fun m => Submodule.add_mem _
      (by simpa using (hS hDX).coeff m) (by simpa using (hD.mem _ _ (hS hX)).coeff m)
  have hR := derivJet_mem hE i (hX l)
  have e1 : scaleDifferential Q P (I.interaction (hf.scale hr)) X l = observableDerivation Q (X l) +
      (-1 : ℝ) ^ p • flowOperator P (I.interaction (hf.scale hr)) X l := funext fun m =>
    scaleDifferential_eq hP.1 hP.isProper hP0 (I.isInteraction _) (fun j => (hX j).coeff) l m
  funext m
  refine (hL.isDistribution m).ext_testKernel (hR.isDistribution m)
    (hL.hasCompactSupportIn m).isCompact_distSupport
    (hR.hasCompactSupportIn m).isCompact_distSupport fun w hw => ?_
  have e2 := hD.map_flowOperator_of_isInteraction hP.1 hP.isProper hP0
    (hA.isInvariantContraction hP.1 hP0 (sum_applyAt_scaleOp_regularised h i hf hr hP r))
    (I.isInteraction _) (fun j => (hX j).coeff) (isValueOnInteraction_scale h hf hI i hr) l hw
  have e3 : opDerivationSmooth Q (G.scaleDerivation K i r (X l) m) w +
      G.scaleDerivation K i r (observableDerivation Q (X l)) m w =
        -(X l (1 + m) (insertField (Q fun _ a => -G.ghost i a) w) +
          ∑ j, X l m (applyAt 0 N j w)) := hA.observableDerivation_anticomm (hX l) hQ' hw.1
  have e4 := (isValueOnInteraction_scale h hf hI i hr).seriesCross_eq_coderivation hP.1 hP.isProper
    hP0 hP.projectKernel_eq hP.reindex_eq hD (I.isInteraction _)
    (fun l => Pi.single_eq_of_ne l.succ_ne_zero _) hX (N := linearInsertion (N + partialDeriv i))
    (fun k => hNd.isInsertion_linearInsertion hNd0 k) (fun k v hv => by
      rw [Pi.single_eq_same]
      exact kernelField_ghostTerm_commutator hf i hr hP k hv.1) l hw
  rw [add_neg_cancel, hNd.coderivation_linearInsertion hNd0 (hX l) hw.1] at e4
  have e5 := hd.isProperFieldMap.coderivation_linearInsertion hd.isHomogeneousFieldMap (hX l) hw.1
  rw [coderivation_partialDeriv i (hX l)] at e5
  rw [e1, map_add, map_smul, e5, Pi.add_apply, Pi.add_apply, scaleDifferential_eq hP.1 hP.isProper
    hP0 (I.isInteraction _) (fun j => (hDX j).coeff)]
  have e6 : ∀ j, X l m (applyAt 0 (N + partialDeriv i) j w) =
      X l m (applyAt 0 N j w) + X l m (applyAt 0 (partialDeriv i) j w) := fun j => by
    rw [← ((hX l).isDistribution m).map_add _ _ ((hN.isTestKernel_applyAt 0 j hw).isAdmissible _)
      ((hd.isProperFieldMap.isTestKernel_applyAt 0 j hw).isAdmissible _)]
    exact congrArg (X l m) (funext₂ fun x α => mul_add _ _ _)
  rw [show Q (fun _ a => -G.ghost i a) = 0 from differential_const _, insertField_zero,
    ((hX l).isDistribution _).map_zero, zero_add] at e3
  have e2' : G.scaleDerivation K i r (flowOperator P (I.interaction (hf.scale hr)) X l) m w = _ :=
    e2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e2', e4]
  simp only [e6, Finset.sum_add_distrib]
  have hs : (-1 : ℝ) ^ p * (-1) ^ (p * -1 + 0 * (p + -1 + 1)) = 1 := by
    rw [← zpow_add₀ (by norm_num), show p + (p * -1 + 0 * (p + -1 + 1)) = 0 by ring, zpow_zero]
  have hs' : (-1 : ℝ) ^ (p + -1) = -(-1) ^ p := by
    rw [zpow_add₀ (by norm_num), zpow_neg_one, inv_neg_one, mul_neg_one]
  rw [hs']
  linear_combination e3 + (∑ j, X l m (applyAt 0 N j w) +
    ∑ j, X l m (applyAt 0 (partialDeriv i) j w)) * hs

omit h hI in
/-- The linear parts of the vector fields commute with translations. -/
theorem isTranslationInvariantOp_scaleOp (r : ℝ) : IsTranslationInvariantOp (G.scaleOp K i r) := by
  intro x u hu y
  have e1 : G.ghostOp i (fun y => u (y + x)) = fun y => G.ghostOp i u (y + x) := funext fun y =>
    congrArg (fun v => -(G.ghostMatrix i *ᵥ v)) (congrArg
      (fun D : Rn (n + 1) →L[ℝ] Fin A.size → ℝ => D (EuclideanSpace.single 0 1))
      (fderiv_comp_add_right (f := u) x))
  have hg := G.contDiff_ghostOp i hu
  have e2 : ballPotential r (fun y => G.ghostOp i u (y + x)) =
      fun y => ballPotential r (G.ghostOp i u) (y + x) := by
    simpa using ballPotential_comp_smul_sub hg.continuous r (.inl rfl) (-x)
  have e3 := isTranslationInvariantOp_of_firstOrder (E := A.fields) (A := K.gaugeOp)
    (fun _ _ => rfl) x _ (contDiff_ballPotential hg r) y
  show G.matrix i *ᵥ u (y + x) + K.gaugeOp (ballPotential r (G.ghostOp i fun y => u (y + x))) y = _
  rw [e1, e2, e3]
  rfl

omit h hI in
/-- The derivations at a scale commute with translations. -/
theorem scaleDerivation_translateFunctional (r : ℝ) (x : Rn (n + 1)) (X : Jet A.fields) (m : ℕ) :
    G.scaleDerivation K i r (fun k => translateFunctional x (X k)) m =
      translateFunctional x (G.scaleDerivation K i r X m) := by
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [translateFunctional, scaleDerivation, affineDerivation_apply _ _ _ hw,
      affineDerivation_apply _ _ _ (hw.shiftKernel x),
      opDerivation_translateFunctional (isTranslationInvariantOp_scaleOp i r) x _ hw]
    rfl
  · have hw' : ¬IsSmoothKernel (shiftKernel x w) := fun h =>
      hw (shiftKernel_neg_self x w ▸ h.shiftKernel (-x))
    simp [scaleDerivation, affineDerivation, translateFunctional, onSmooth_of_not _ hw,
      onSmooth_of_not _ hw']

/-- **The translations act smoothly on the quantum observables** of a quantisation without loops
that does not change under translations, **and the action is trivialised up to homotopy** by
derivations that do not change under translations. -/
theorem exists_quantum_translationAction (hIx : ∀ x k, translateFunctional x
      (I.interaction (hf.scale one_pos) 0 k) = I.interaction (hf.scale one_pos) 0 k)
    {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (Rn (n + 1))}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries K.gaugeFixing}
    {mul : QuantumSeries K.gaugeFixing → QuantumSeries K.gaugeFixing → QuantumSeries K.gaugeFixing}
    {d : QuantumSeries K.gaugeFixing → QuantumSeries K.gaugeFixing}
    (hF : I.IsObservablesAlgebra F e mul d) :
    ∃ (τ : F.TranslationAction fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set (Rn (n + 1))) p,
        φ = fun a => ψ (e U p a)}) (H : τ.TrivialisingHomotopy),
      ∀ i x U V (hx : PrefactorizationAlgebra.translateOpens x U = V) p q (hpq : p + -1 = q)
        (a : (F.obj U).X p), (H.η i).app V hpq ((τ.translate hx).f p a) =
          (τ.translate hx).f q ((H.η i).app U hpq a) := by
  have hr (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := Nat.one_div_pos_of_nat
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hG := hf.isTranslationInvariant
  have hΦ := hf.translate_scale (hr 0)
  have hI' : I.IsTranslationInvariant hG := I.isTranslationInvariant_of_scale hG
    (hf.translate_scale one_pos) fun x j k w _ => by
      rcases eq_or_ne j 0 with rfl | hj
      · exact congrFun (hIx x k) w
      · rw [hI 1 one_pos j hj]
        rfl
  obtain ⟨τ, hτ, hτd⟩ := hI'.exists_translationAction hΦ hF
  obtain ⟨P, hP⟩ := exists_isRegularisedKernel (hf.scale (hr 0))
  have hT := hf.tendsToZero_scale hr h0
  have hD := fun i => isScaleDerivation h hf hI i hr h0
  obtain ⟨H, hH⟩ := Quantisation.exists_trivialisingHomotopy hF hT τ hτd hD
    (fun i j _ _ hX => scaleDerivation_anticomm h i j _ hX) hP
    fun i _ _ hX l => scaleDifferential_scaleDerivation h hf hI i (hr 0) hP hX l
  refine ⟨τ, H, fun i x U V hx p q hpq a => hF.ext_of_family_eq (hf.scale (hr 0)) ?_⟩
  funext l
  have e : ∀ O : QuantumSeries K.gaugeFixing,
      (QuantumSeries.translate hG x O).family (hf.scale (hr 0)) l =
        fun k => translateFunctional x (O.family (hf.scale (hr 0)) l k) := fun O => by
    funext k
    show translateFunctional x (O (l, k) (hG.translate (-x) (hf.scale (hr 0)))) = _
    rw [hΦ]
    rfl
  rw [hH, (hD i).family_derivation hF hT V hpq _ 0 l, hτ, hτ, e, e,
    (hD i).family_derivation hF hT U hpq a 0 l]
  exact funext fun m => scaleDerivation_translateFunctional i _ x _ m

end BVTheory.WeightedAlgebra.TranslationGhosts
