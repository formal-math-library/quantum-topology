/-
The free theory without differential on a point and its BV quantisation.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.FreeFieldPoint

/-!
# A free theory on a point

The doublet on a point with gauge fixing zero.  All propagators vanish, the BV Laplacian is that of the
pairing at every scale and the zero interactions are a quantisation.
-/

namespace BVTheory.FreePoint

open scoped Manifold ContDiff Matrix Topology
open MeasureTheory Finset Filter PointModel

noncomputable section

/-- The doublet, with action zero. -/
abbrev theory : ClassicalTheory 0 Pt := Models.doublet

/-- Its fields. -/
abbrev fields : PairedBundle 0 Pt := theory.toPairedBundle

theorem matOp_zero : matOp (deg := ![0, 1]) 0 = 0 := by
  funext u x
  simp [matOp]

theorem opDerivation_zero {k : ℕ} : opDerivation (0 : FieldOp fields.bundle)
    (0 : Functional fields.bundle k) = 0 := by
  funext w
  simp [opDerivation]

theorem crossContract_zero (K : Kernel fields.bundle 2) {k l : ℕ} :
    crossContract K (0 : Functional fields.bundle (1 + k))
      (0 : Functional fields.bundle (1 + l)) = 0 := by
  funext w
  simp [crossContract, tensor]

theorem seriesCross_zero (K : Kernel fields.bundle 2) :
    seriesCross K (0 : Series fields.bundle) 0 = 0 := by
  funext i m w
  simp [seriesCross, jetCross, castFunctional, crossContract_zero]

/-- The gauge fixing zero. -/
abbrev gauge : GaugeFixing theory where
  op := matOp 0
  isFieldOperator := isFieldOperator_matOp _ _ (fun _ _ h => absurd rfl h)
  op_op u _ := by simp [matOp_zero]
  pairing_op _ _ _ _ _ _ _ _ := by simp [pairingIntegral, matOp]
  isGeneralisedLaplacian := by
    convert Models.isGeneralisedLaplacian_matOp (deg := ![0, 1]) 0 fun _ _ h => absurd rfl h
    simp [matOp_zero]

/-- The transpose of zero is zero. -/
theorem transpose_zero (v : Pt → Fin 2 → ℝ) :
    transpose (E := fields.bundle) volume (matOp 0) v = 0 := by
  have hex : IsTranspose (E := fields.bundle) volume (matOp 0) (matOp 0) :=
    ⟨⟨0, isDiffOpOfOrder_matOp _ 0⟩, fun u v _ _ _ _ => by simp [matOp]⟩
  have h := Classical.epsilon_spec (p := IsTranspose (E := fields.bundle) volume (matOp 0))
    ⟨_, hex⟩
  have hc : ∀ f : Pt → Fin 2 → ℝ, HasCompactSupport f := fun f =>
    (Set.toFinite _).isCompact
  funext x a
  obtain rfl : x = 0 := Subsingleton.elim _ _
  have := h.2 (fun _ c => if c = a then 1 else 0) v (contMDiff_point _) (hc _) (contMDiff_point _)
    (hc _)
  rw [integral_point, integral_point] at this
  simpa [matOp, transpose] using this.symm

theorem applyAt_transpose_zero {k : ℕ} (i : Fin k) (t : Kernel fields.bundle k) :
    applyAt 1 (transpose (E := fields.bundle) volume (matOp 0)) i t = 0 := by
  funext x α
  simp [applyAt, transpose_zero]

/-- The coefficient array of a word. -/
def delta {k : ℕ} (α : Fin k → Fin 2) : Kernel fields.bundle k :=
  fun _ β => if β = α then 1 else 0

theorem kernelIntegral_apply (K t : Kernel fields.bundle 2) :
    kernelIntegral volume K t = ∑ α, K (origin 2) α * t (origin 2) α := by
  rw [kernelIntegral, integral_point, integral_point,
    Subsingleton.elim (![0, 0] : Fin 2 → Pt) (origin 2)]

theorem eq_of_kernelIntegral {K K' : Kernel fields.bundle 2}
    (h : ∀ t, IsTestKernel t → kernelIntegral volume K t = kernelIntegral volume K' t) :
    K = K' := by
  funext x α
  obtain rfl : x = origin 2 := Subsingleton.elim _ _
  simpa [kernelIntegral_apply, delta] using h (delta α) (isTestKernel _)

/-- The kernel of the inverse pairing. -/
def idKernel : Kernel fields.bundle 2 :=
  fun _ α => fields.coevaluation 0 (α 0) (α 1)

theorem diagonalIntegral_eq (t : Kernel fields.bundle 2) :
    diagonalIntegral volume fields.coevaluation t = kernelIntegral volume idKernel t := by
  rw [kernelIntegral_apply, diagonalIntegral, integral_point,
    Subsingleton.elim (![0, 0] : Fin 2 → Pt) (origin 2),
    ← Fintype.sum_prod_type' (fun a b => fields.coevaluation 0 a b * t (origin 2) ![a, b])]
  exact Fintype.sum_equiv (finTwoArrowEquiv _).symm _ _ fun p => by simp [idKernel]

theorem propagator_eq_zero (Φ : Parametrix gauge) (t : Kernel fields.bundle 2) :
    propagator Φ t = 0 := by
  have h0 : Φ.1 0 = 0 := by
    simpa using Φ.2.isDistribution.map_smul 0 0 (isAdmissible _ _)
  simp [propagator, applyAt_transpose_zero, h0]

/-- Every propagator difference is zero. -/
theorem propagatorDifference_eq_zero {Φ Ψ : Parametrix gauge} {P : Kernel fields.bundle 2}
    (h : IsPropagatorDifference Φ Ψ P) : P = 0 :=
  eq_of_kernelIntegral fun t ht => by
    rw [← h.2 t ht, propagator_eq_zero, propagator_eq_zero, kernelIntegral_apply]
    simp

/-- At every scale the regularised kernel is the inverse pairing. -/
theorem isRegularisedKernel_iff (Φ : Parametrix gauge) (K : Kernel fields.bundle 2) :
    IsRegularisedKernel Φ K ↔ K = idKernel := by
  refine ⟨fun h => eq_of_kernelIntegral fun t ht => ?_, ?_⟩
  · have := h.2 t ht
    simp only [propagator_eq_zero, Finset.sum_const_zero, sub_zero] at this
    rw [← this, ← diagonalIntegral_eq]
  · rintro rfl
    exact ⟨(isTestKernel _).1, fun t _ => by
      simp [propagator_eq_zero, ← diagonalIntegral_eq]⟩

/-- Zero is a parametrix. -/
theorem isParametrix_zero : IsParametrix gauge (0 : Functional fields.bundle 2) where
  isDistribution := theory.isDistribution_interaction 2
  isSymmetric _ _ _ := rfl
  isOfDegree _ _ _ := rfl
  hasProperSupport := hasProperSupport_ofCoeff _
  closed _ _ := by simp
  exists_smooth := ⟨-idKernel, (isTestKernel _).1, fun t _ => by
    rw [diagonalIntegral_eq, kernelIntegral_apply, kernelIntegral_apply]
    simp⟩

/-- The parametrix zero. -/
def zeroParametrix : Parametrix gauge := ⟨0, isParametrix_zero⟩

theorem distSupport_zero {k : ℕ} : distSupport (0 : Functional fields.bundle k) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, -, -, h⟩ := hx Set.univ isOpen_univ trivial
  exact h rfl

/-- The zero interactions quantise the theory. -/
abbrev quantisation : Quantisation gauge where
  interaction _ := 0
  isInteraction _ := ⟨fun _ k => theory.isDistribution_interaction k, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ => hasProperSupport_ofCoeff _, fun _ => rfl, fun _ _ => rfl⟩
  exists_firstDerivative _ _ k := ⟨0, fun _ _ => theory.isDistribution_interaction k,
    fun _ _ _ => contMDiff_const, fun _ _ => by simp⟩
  isRGFlow _ _ P hP := by
    refine ⟨fun _ => 0, rfl, rfl, fun _ => ⟨fun _ k => theory.isDistribution_interaction k,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => hasProperSupport_ofCoeff _,
      fun _ => rfl, fun _ _ => rfl⟩, fun i m _ w _ t => ?_⟩
    rw [propagatorDifference_eq_zero hP]
    rcases i with _ | i <;>
      simpa [hbarShift, contract, seriesCross_zero] using hasDerivAt_const t (0 : ℝ)
  master_equation _ K _ i m _ w _ := by
    rcases i with _ | i <;>
      simp [hbarShift, bvLaplacian, contract, regularisedBracket, seriesCross_zero, opDerivation]
  locality i k W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, fun _ _ => by
    simp [distSupport_zero]⟩
  tendsto_interaction _ _ _ k w _ := tendsto_const_nhds

end

end BVTheory.FreePoint
