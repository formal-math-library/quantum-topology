/-
The kernels at the special scales of the theory of a weighted algebra and the inner translations.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Propagator
import Canon.Lemmas.FieldTheory.WeightedAlgebra.CounitDerivation
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GhostTerm

/-!
# The kernels of the special scales and the inner translations

The propagators between the special scales of the theory of a weighted algebra and the kernels of
its BV Laplacians are invariant under the linear parts of the vector fields that give the
translations at these scales.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.sum_applyAt_scaleOp_regularised`
* `BVTheory.WeightedAlgebra.TranslationGhosts.sum_applyAt_scaleOp_propagator`
* `BVTheory.WeightedAlgebra.TranslationGhosts.kernelField_ghostTerm_regularised`
* `BVTheory.WeightedAlgebra.TranslationGhosts.kernelField_ghostTerm_propagator`
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables
open MeasureTheory Set Metric

noncomputable section

namespace BVTheory

section Reflection

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : Rn n → V}

/-- Potentials commute with translations and reflections in points. -/
theorem ballPotential_comp_smul_sub (hu : Continuous u) (r : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p : Rn n) : ballPotential r (fun y => u (ε • (y - p))) =
      fun y => ballPotential r u (ε • (y - p)) := by
  funext y
  have hu' : Continuous fun y => u (ε • (y - p)) := by fun_prop
  rw [ballPotential_apply hu', ballPotential_apply hu]
  refine intervalIntegral.integral_congr fun s _ => congrArg ((r ^ 2 * s) • ·) ?_
  have e : ∀ z : Rn n, ε • (y + (r * s) • z - p) = ε • (y - p) + (r * s) • ε • z := fun z => by
    module
  simp only [e]
  obtain rfl | rfl := hε
  · simp only [one_smul]
  · have h := (Measure.measurePreserving_neg (volume : Measure (Rn n))).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding
      (fun z => ballBump n z • u ((-1 : ℝ) • (y - p) + (r * s) • z)) (closedBall 0 1)
    rw [show Neg.neg ⁻¹' closedBall (0 : Rn n) 1 = closedBall 0 1 by ext; simp] at h
    simpa only [ballBump_neg, neg_smul, one_smul] using h

/-- Partial derivatives of a map after a translation or reflection, with constant coefficients. -/
theorem partialDeriv_comp_smul_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (hu : ContDiff ℝ ∞ u) (ε : ℝ) (p : Rn n) (i : Fin n) :
    partialDeriv i (fun y => L (u (ε • (y - p)))) =
      fun y => ε • L (partialDeriv i u (ε • (y - p))) := by
  funext y
  have h := (L.hasFDerivAt.comp y (((hu.differentiable (by simp)) (ε • (y - p))).hasFDerivAt.comp y
    (((hasFDerivAt_id y).sub_const p).const_smul ε))).fderiv
  refine (congrArg (· (EuclideanSpace.single i 1)) h).trans ?_
  simp [partialDeriv]

end Reflection

namespace WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The rows of the inverse of the pairing give the coordinates, up to signs. -/
theorem pairingForm_coevaluation (x : Rn n) (a : Fin A.size) (w : Fin A.size → ℝ) :
    A.pairingForm (A.pairedFields.coevaluation x a) w = (-1) ^ (A.degree a - 1) * w a := by
  refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mul_apply_eq_vecMul, coevaluation_mul_pairing]
  exact Matrix.mulVec_diagonal _ _ _

/-- The sign of the degree on one side of the pairing and a linear map of degree minus one. -/
theorem parity_mul_pairing_mul {N : Matrix (Fin A.size) (Fin A.size) ℝ}
    (hN : ∀ a b, N a b ≠ 0 → A.degree a + 1 = A.degree b) :
    .diagonal A.parity * .of A.pairingConst * N =
      (-1 : ℝ) • (.of A.pairingConst * N * A.signMatrix) := by
  ext a b
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : A.degree a + A.degree c = 3
  · by_cases h1 : N c b = 0
    · simp [h1]
    · rw [parity, show A.degree a = A.degree b - 1 + 1 + 2 * (2 - A.degree b) by
        have := hN c b h1; omega, zpow_add₀ (by norm_num), (even_two_mul _).neg_one_zpow,
        zpow_add_one₀ (by norm_num)]
      ring
  · rw [show (Matrix.of A.pairingConst : Matrix _ _ ℝ) a c = 0 from
      mul_eq_zero_of_right _ (A.counit_mul_eq_zero h0)]
    ring

end WeightedAlgebra

namespace WeightedAlgebra.TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} {G : A.TranslationGhosts} {K : A.Contractions}
  (h : G.IsCompatible K) (i : Fin (n + 1))

variable (G K) in
/-- The linear part of the vector field at a scale on functions of a difference. -/
theorem scaleOp_smul (t : ℝ) {φ : Rn (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (p : Rn (n + 1)) (c : Fin A.size → ℝ) (y : Rn (n + 1)) :
    G.scaleOp K i t (fun y => φ (ε • (y - p)) • c) y =
      φ (ε • (y - p)) • (G.matrix i *ᵥ c) +
        ∑ l, partialDeriv l (ballPotential t (partialDeriv 0 φ)) (ε • (y - p)) •
          ((K.matrix l * G.ghostMatrix i) *ᵥ c) := by
  have h0 := contDiff_partialDeriv hφ (0 : Fin (n + 1))
  let L := ContinuousLinearMap.toSpanSingleton ℝ (-(ε • (G.ghostMatrix i *ᵥ c)))
  have e1 : G.ghostOp i (fun y => φ (ε • (y - p)) • c) =
      fun y => L (partialDeriv 0 φ (ε • (y - p))) := by
    funext y
    have := congrFun (partialDeriv_comp_smul_sub (.toSpanSingleton ℝ c) hφ ε p 0) y
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at this
    simp only [ghostOp, this, L, ContinuousLinearMap.toSpanSingleton_apply, Matrix.mulVec_smul]
    module
  have e2 : ballPotential t (fun y => L (partialDeriv 0 φ (ε • (y - p)))) =
      fun y => L (ballPotential t (partialDeriv 0 φ) (ε • (y - p))) := by
    rw [clm_ballPotential (by fun_prop), ballPotential_comp_smul_sub h0.continuous t hε p]
  have hp := contDiff_ballPotential h0 t
  have hs : ContDiff ℝ ∞ fun y => L (ballPotential t (partialDeriv 0 φ) (ε • (y - p))) := by
    fun_prop
  show G.matrix i *ᵥ (φ (ε • (y - p)) • c) + K.gaugeOp (ballPotential t (G.ghostOp i _)) y = _
  rw [e1, e2, K.gaugeOp_apply hs, Matrix.mulVec_smul, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [partialDeriv_comp_smul_sub L hp]
  simp only [L, ContinuousLinearMap.toSpanSingleton_apply, K.toCLM_apply, Matrix.mulVec_smul,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  obtain rfl | rfl := hε <;> module

include h in
/-- The derivations are skew for the pairing. -/
theorem IsCompatible.transpose_matrix_mul_pairing : (G.matrix i)ᵀ * .of A.pairingConst =
    .diagonal A.parity * .of A.pairingConst * G.matrix i := by
  ext b c
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ a, (G.matrix i)ᵀ b a * Matrix.of A.pairingConst a c =
      A.parity b * ∑ a, G.der i b a * ∑ e, A.mul a c e * A.counit e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.der i b a = 0
    · simp [matrix, ha]
    · simp only [matrix, Matrix.transpose_apply, Matrix.of_apply, pairingConst,
        WeightedAlgebra.parity, ← G.degree_der i b a ha, zpow_add_one₀ (show (-1 : ℝ) ≠ 0 by simp)]
      ring
  rw [h1, G.sum_der_mul_counit h.sum_der_counit]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [matrix, Matrix.of_apply, pairingConst]
  ring

include h in
/-- The contractions after the products with constants are skew for the pairing. -/
theorem IsCompatible.transpose_mul_ghostMatrix_mul_pairing (l : Fin (n + 1)) :
    (K.matrix l * G.ghostMatrix i)ᵀ * .of A.pairingConst =
      .diagonal A.parity * .of A.pairingConst * (K.matrix l * G.ghostMatrix i) := by
  have hg : (G.ghostMatrix i)ᵀ * .diagonal A.parity = .diagonal A.parity * (G.ghostMatrix i)ᵀ := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [ghostMatrix, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : G.ghost i e * A.mul e a b = 0
    · simp [he]
    · rw [WeightedAlgebra.parity, WeightedAlgebra.parity,
        ← A.degree_mul e a b (right_ne_zero_of_mul he), G.degree_ghost i e (left_ne_zero_of_mul he),
        zero_add, mul_comm]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, K.transpose_mul_pairing, ← h.ghostMatrix_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.mul_assoc (.diagonal _),
    transpose_ghostMatrix_mul_pairing]
  simp only [Matrix.mul_assoc]

include h in
/-- **The inverse of the pairing, times a function of the difference of the points, is invariant**
under the linear part of the vector field at a scale. -/
theorem sum_applyAt_scaleOp_coevaluation (t : ℝ) {φ : Rn (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∑ j, applyAt 1 (G.scaleOp K i t) j (fun x α => φ (x 0 - x 1) *
      A.pairedFields.coevaluation 0 (α 0) (α 1) : Kernel A.fields 2) = 0 := by
  let C : Matrix (Fin A.size) (Fin A.size) ℝ := A.pairedFields.coevaluation 0
  funext x α
  have hN : ∀ {N : Matrix (Fin A.size) (Fin A.size) ℝ},
      (∀ a b, N a b ≠ 0 → A.degree a + 1 = A.degree b) →
      Nᵀ * .of A.pairingConst = .diagonal A.parity * .of A.pairingConst * N →
        (-1) ^ (A.degree (α 0) - 1) * (N *ᵥ C (α 0)) (α 1) = -(N *ᵥ C.col (α 1)) (α 0) := by
    intro N h0 h1
    have h2 := congrFun (congrFun (A.signMatrix_mul_coevaluation
      (h1.trans (A.parity_mul_pairing_mul h0)) 0) (α 0)) (α 1)
    rw [Matrix.diagonal_mul, neg_one_smul, Matrix.mul_apply] at h2
    refine (congrArg ((-1) ^ (A.degree (α 0) - 1) * ·) ?_).trans h2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm, C]
  have e0 := congrFun (scaleOp_smul G K i t hφ (.inl rfl) (x 1) (C.col (α 1)) (x 0)) (α 0)
  have e1 := congrFun (scaleOp_smul G K i t hφ (.inr rfl) (x 0) (C (α 0)) (x 1)) (α 1)
  have hM := hN (N := G.matrix i) (fun a b hab => G.degree_der i b a fun h0 =>
    hab (neg_eq_zero.2 h0)) (h.transpose_matrix_mul_pairing i)
  have hκ := fun l => hN (N := K.matrix l * G.ghostMatrix i) (fun a b hab => by
    rw [Matrix.mul_apply] at hab
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ e, G.ghost i e * A.mul e b c ≠ 0 from right_ne_zero_of_mul hc)
    rw [K.degree_matrix l a c (left_ne_zero_of_mul hc),
      ← A.degree_mul e b c (right_ne_zero_of_mul he), G.degree_ghost i e (left_ne_zero_of_mul he),
      zero_add]) (h.transpose_mul_ghostMatrix_mul_pairing i l)
  simp only [one_smul, neg_smul, neg_sub, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at e0 e1
  rw [Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two, applyAt_zero_two, applyAt_one_two,
    _root_.one_mul]
  refine (congrArg₂ (fun a b => a + (-1) ^ (A.degree (α 0) - 1) * b) e0 e1).trans ?_
  have hs : (-1) ^ (A.degree (α 0) - 1) * ∑ l, partialDeriv l (ballPotential t (partialDeriv 0 φ))
      (x 0 - x 1) * ((K.matrix l * G.ghostMatrix i) *ᵥ C (α 0)) (α 1) =
        -∑ l, partialDeriv l (ballPotential t (partialDeriv 0 φ)) (x 0 - x 1) *
          ((K.matrix l * G.ghostMatrix i) *ᵥ C.col (α 1)) (α 0) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      linear_combination partialDeriv l (ballPotential t (partialDeriv 0 φ)) (x 0 - x 1) * hκ l
  show _ = (0 : ℝ)
  linear_combination φ (x 0 - x 1) * hM + hs

include h in
/-- The linear part of the vector field at a scale anticommutes with the gauge fixing operator. -/
theorem IsCompatible.scaleOp_gaugeOp {u : Rn (n + 1) → Fin A.size → ℝ} (hu : ContDiff ℝ ∞ u)
    (t : ℝ) : G.scaleOp K i t (K.gaugeOp u) = -K.gaugeOp (G.scaleOp K i t u) := by
  have hQ := K.isFieldOperator_gaugeOp.isProperFieldMap
  have hg := G.contDiff_ghostOp i hu
  have hp := contDiff_ballPotential hg t
  have h0 : K.gaugeOp (ballPotential t (G.ghostOp i (K.gaugeOp u))) = 0 := by
    rw [← h.gaugeOp_ghostOp i hu, Contractions.gaugeOp, ballPotential_firstOrder hg]
    exact K.gaugeOp_gaugeOp hp
  have e : K.gaugeOp (G.scaleOp K i t u) = K.gaugeOp (matrixOp (E := A.fields) (G.matrix i) u) := by
    refine (hQ.map_add _ _ (contMDiff_iff_contDiff.2 (contDiff_matrixOp hu _)) (hQ.contMDiff_apply
      (contMDiff_iff_contDiff.2 hp))).trans ?_
    exact (congrArg (_ + ·) (K.gaugeOp_gaugeOp hp)).trans (add_zero _)
  rw [e, ← h.matrixOp_gaugeOp i hu]
  exact (congrArg (matrixOp (E := A.fields) (G.matrix i) (K.gaugeOp u) + ·) h0).trans (add_zero _)

section Kernels

variable (hf : K.gaugeFixing.IsFlat) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {P : Kernel A.fields 2}

include h in
/-- **The kernels of the BV Laplacians are invariant.** -/
theorem sum_applyAt_scaleOp_regularised (hP : IsRegularisedKernel (hf.scale hr) P) (t : ℝ) :
    ∑ j, applyAt 1 (G.scaleOp K i t) j P = 0 := by
  rw [hP.unique (hf.isRegularisedKernel_scale hr)]
  exact sum_applyAt_scaleOp_coevaluation h i t (contDiff_ballMeanKernel r)

variable (K) in
/-- The propagator between two scales is the gauge fixing operator in the first place of a function
of the difference. -/
theorem propagator_eq (hP : IsPropagatorDifference (hf.scale hr) (hf.scale hs) P) :
    P = applyAt 1 K.gaugeOp 0 (fun x α => ballPotentialKernel r s (x 0 - x 1) *
      A.pairedFields.coevaluation 0 (α 0) (α 1) : Kernel A.fields 2) := by
  rw [hP.eq (hf.isPropagatorDifference_scale (L := fun i => -K.toCLM i) (fun _ _ => rfl) hr hs)]
  have hφ := contDiff_ballPotentialKernel (n := n + 1) hr hs
  funext x α
  let L := ContinuousLinearMap.toSpanSingleton ℝ fun c => A.pairedFields.coevaluation 0 c (α 1)
  have e : (fun y c => ballPotentialKernel r s (y - x 1) * A.pairedFields.coevaluation 0 c (α 1)) =
      fun y => L (ballPotentialKernel r s ((1 : ℝ) • (y - x 1))) := by
    funext y c
    simp [L]
  rw [applyAt_zero_two]
  refine Eq.trans ?_ (congrFun (congrFun (congrArg K.gaugeOp e.symm) (x 0)) (α 0))
  rw [K.gaugeOp_apply (by fun_prop), ← Finset.sum_neg_distrib, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDeriv_comp_smul_sub L hφ]
  simp [L]

include h in
/-- **The propagators between the scales are invariant.** -/
theorem sum_applyAt_scaleOp_propagator
    (hP : IsPropagatorDifference (hf.scale hr) (hf.scale hs) P) (t : ℝ) :
    ∑ j, applyAt 1 (G.scaleOp K i t) j P = 0 := by
  set k : Kernel A.fields 2 := fun x α => ballPotentialKernel r s (x 0 - x 1) *
    A.pairedFields.coevaluation 0 (α 0) (α 1) with hk
  have hks : IsSmoothKernel k := isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun α =>
    ((contDiff_ballPotentialKernel hr hs).comp
      ((contDiff_apply ℝ (Rn (n + 1)) 0).sub (contDiff_apply ℝ (Rn (n + 1)) 1))).mul contDiff_const)
  have hS := G.isOddFieldMap_scaleOp i K t
  have hQ := K.isFieldOperator_gaugeOp
  have h0 := sum_applyAt_scaleOp_coevaluation h i t
    (contDiff_ballPotentialKernel (n := n + 1) hr hs)
  have e : ∀ j, applyAt 1 (G.scaleOp K i t) j (applyAt 1 K.gaugeOp 0 k) =
      -applyAt 1 K.gaugeOp 0 (applyAt 1 (G.scaleOp K i t) j k) := Fin.forall_fin_two.2 ⟨by
    funext x α
    have hu : ContDiff ℝ ∞ fun y c => k ![y, x 1] ![c, α 1] :=
      contDiff_pi.2 fun c => ((contDiff_ballPotentialKernel hr hs).comp
        (contDiff_id.sub contDiff_const)).mul contDiff_const
    rw [applyAt_zero_two, Pi.neg_apply, Pi.neg_apply, applyAt_zero_two]
    simp only [applyAt_zero_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrFun (congrFun (h.scaleOp_gaugeOp i hu t) (x 0)) (α 0),
      hS.isProperFieldMap.applyAt_anticomm hS.isHomogeneousFieldMap hS.odd
        hQ.isProperFieldMap hQ.isHomogeneousFieldMap (by decide) (by decide) hks⟩
  have hz : applyAt 1 K.gaugeOp 0 (0 : Kernel A.fields 2) = 0 := by
    simpa using hQ.isProperFieldMap.applyAt_smul 1 0 0 hks
  rw [propagator_eq K hf hr hs hP, Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib,
    Fin.sum_univ_two, ← hQ.isProperFieldMap.applyAt_add 1 0
      (hS.isProperFieldMap.isSmoothKernel_applyAt 1 0 hks)
      (hS.isProperFieldMap.isSmoothKernel_applyAt 1 1 hks), ← Fin.sum_univ_two
      (fun j => applyAt 1 (G.scaleOp K i t) j k), h0, hz, neg_zero]

/-- The insertion that a proper kernel makes of the quadratic functional of a constant. -/
theorem kernelField_ghostTerm (hP : IsSmoothKernel P) (hPc : ∀ (j : Fin 2) (C : Set (Rn (n + 1))),
      IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {v : Kernel A.fields 1} (hv : IsSmoothKernel v) (z : Rn (n + 1)) (a : Fin A.size) :
    kernelField P (-1) (G.ghostTerm i) 1 v z a = -((-1) ^ (A.degree a - 1) *
      ∫ x, A.pairingForm (kernelRow P z a x)
        (G.ghostOp i (fun y c => v (fun _ => y) fun _ => c) x)) := by
  obtain ⟨C, hC, h⟩ := exists_compact_kernelRow hPc (isCompact_singleton (x := z))
  refine (congrArg _ (G.ghostTerm_insertField i (contMDiff_iff_contDiff.1
    (contMDiff_kernelRow hP z a)) (hC.of_isClosed_subset (isClosed_tsupport _) (h z rfl a))
    hv)).trans ?_
  rw [mul_neg, neg_one_mul, zpow_neg, ← inv_zpow, inv_neg_one]

/-- **The insertion that the kernel of a BV Laplacian makes of the quadratic functional of a
constant** is minus the mean of the bracket with it. -/
theorem kernelField_ghostTerm_regularised (hP : IsRegularisedKernel (hf.scale hr) P)
    {v : Kernel A.fields 1} (hv : IsSmoothKernel v) : kernelField P (-1) (G.ghostTerm i) 1 v =
      -linearInsertion (ballMean r ∘ G.ghostOp i : FieldOp A.fields) 1 v := by
  funext z a
  have hg := G.contDiff_ghostOp i (contMDiff_iff_contDiff.1 hv.contMDiff_const_slot)
  have hi : Integrable fun y => ballMeanKernel r (z - y) •
      G.ghostOp i (fun y c => v (fun _ => y) fun _ => c) y :=
    (((contDiff_ballMeanKernel r).continuous.comp (continuous_const.sub continuous_id)).smul
      hg.continuous).integrable_of_hasCompactSupport (.intro (isCompact_closedBall z r)
        fun y hy => smul_eq_zero_of_left (ballMeanKernel_eq_zero hr
          (by simpa [dist_eq_norm'] using hy)) _)
  rw [kernelField_ghostTerm i hP.1 hP.isProper hv, hP.unique (hf.isRegularisedKernel_scale hr)]
  have e : ∀ x w, A.pairingForm (kernelRow (fun x α => ballMeanKernel r (x 0 - x 1) *
      A.pairedFields.coevaluation 0 (α 0) (α 1) : Kernel A.fields 2) z a x) w =
        (-1) ^ (A.degree a - 1) * (ballMeanKernel r (z - x) • w) a := fun x w => by
    refine (congrArg (· w) (A.pairingForm.map_smul (ballMeanKernel r (z - x))
      (A.pairedFields.coevaluation 0 a))).trans ?_
    rw [smul_apply, pairingForm_coevaluation]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine congrArg Neg.neg (Eq.trans ?_
    (congrFun (ballMean_eq_integral hr (G.ghostOp i _) z).symm a))
  simp only [e]
  rw [integral_const_mul, ← _root_.mul_assoc, neg_one_zpow_mul_self, _root_.one_mul,
    eval_integral fun a => hi.eval a]

/-- **The insertion that the propagator between two scales makes of the quadratic functional of a
constant** is the difference of the linear parts of the vector fields at the scales. -/
theorem kernelField_ghostTerm_propagator
    (hP : IsPropagatorDifference (hf.scale hr) (hf.scale hs) P) {v : Kernel A.fields 1}
    (hv : IsSmoothKernel v) : kernelField P (-1) (G.ghostTerm i) 1 v =
      linearInsertion (G.scaleOp K i s) 1 v - linearInsertion (G.scaleOp K i r) 1 v := by
  funext z a
  have hg := G.contDiff_ghostOp i (contMDiff_iff_contDiff.1 hv.contMDiff_const_slot)
  set w := G.ghostOp i (fun y c => v (fun _ => y) fun _ => c)
  have hi : ∀ l, Integrable fun y => partialDeriv l (ballPotentialKernel r s) (z - y) • w y :=
    fun l => (((contDiff_partialDeriv (contDiff_ballPotentialKernel hr hs) l).continuous.comp
      (continuous_const.sub continuous_id)).smul hg.continuous).integrable_of_hasCompactSupport
        (((HasCompactSupport.intro (isCompact_closedBall 0 (max r s)) fun y hy =>
          ballPotentialKernel_eq_zero hr hs (by simpa using hy)).fderiv_apply ℝ
            (EuclideanSpace.single l 1)).comp_homeomorph (.subLeft z)).smul_right
  rw [kernelField_ghostTerm i hP.isContractionKernel.isSmoothKernel hP.isContractionKernel.isProper
    hv, hP.eq (hf.isPropagatorDifference_scale (L := fun i => -K.toCLM i) (fun _ _ => rfl) hr hs)]
  have e : ∀ x w, A.pairingForm (kernelRow (fun x α => ∑ l,
      partialDeriv l (ballPotentialKernel r s) (x 0 - x 1) *
        (-K.toCLM l) (fun b => A.pairedFields.coevaluation 0 b (α 1)) (α 0) : Kernel A.fields 2)
        z a x) w = (-1) ^ (A.degree a - 1) *
          ∑ l, K.toCLM l (partialDeriv l (ballPotentialKernel r s) (z - x) • w) a := fun x w => by
    have e0 : kernelRow (fun x α => ∑ l, partialDeriv l (ballPotentialKernel r s) (x 0 - x 1) *
        (-K.toCLM l) (fun b => A.pairedFields.coevaluation 0 b (α 1)) (α 0) : Kernel A.fields 2)
        z a x = -∑ l, ∑ d, (partialDeriv l (ballPotentialKernel r s) (z - x) * K.matrix l a d) •
          A.pairedFields.coevaluation 0 d := by
      funext c
      simp [kernelRow, K.toCLM_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, _root_.mul_assoc]
    rw [e0, map_neg, neg_apply]
    simp only [map_sum, map_smul, sum_apply, smul_apply, K.toCLM_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, ← Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ =>
      (congrArg (fun t => -(_ * t)) (A.pairingForm_coevaluation 0 d w)).trans ?_
    by_cases h0 : K.matrix l a d = 0
    · simp [h0]
    · rw [← K.degree_matrix l a d h0, add_sub_right_comm, zpow_add_one₀ (by norm_num)]
      ring
  have hL : ∀ l, ∫ x, K.toCLM l (partialDeriv l (ballPotentialKernel r s) (z - x) • w x) a =
      K.toCLM l (partialDeriv l (ballPotential s w) z - partialDeriv l (ballPotential r w) z) a :=
    fun l => by
      rw [partialDeriv_ballPotential_sub_eq_integral hr hs hg,
        ← (K.toCLM l).integral_comp_comm (hi l),
        eval_integral fun a => ((K.toCLM l).integrable_comp (hi l)).eval a]
  simp only [e]
  rw [integral_const_mul, ← _root_.mul_assoc, neg_one_zpow_mul_self, _root_.one_mul,
    integral_finsetSum _ fun l _ => ((K.toCLM l).integrable_comp (hi l)).eval a]
  simp only [hL]
  show _ = (G.matrix i *ᵥ _ + K.gaugeOp (ballPotential s w) z) a -
    (G.matrix i *ᵥ _ + K.gaugeOp (ballPotential r w) z) a
  rw [K.gaugeOp_apply (contDiff_ballPotential hg s), K.gaugeOp_apply (contDiff_ballPotential hg r)]
  simp only [map_sub, Pi.sub_apply, Finset.sum_sub_distrib, Pi.add_apply, Pi.neg_apply,
    Finset.sum_apply]
  ring

end Kernels

end WeightedAlgebra.TranslationGhosts

end BVTheory
