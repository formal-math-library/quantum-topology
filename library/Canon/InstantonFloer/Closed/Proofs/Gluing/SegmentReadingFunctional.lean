/-
The pairing with a path of forms, as a functional of the paths of fields in an order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedGlue
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndPathPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceFields
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermParts

/-!
# The pairing with a path of forms in an order

Along moving frames the fields of a path of pairs carry the root of the density.  So the pairing
of its form part with a path of forms of compact support in time is a bounded functional of the
fields in any order: that of their values in order zero with the fields of the forms divided by
that root.

* `FarTopology.InstantonClosed.exists_formPairing`: the functional.
-/

open Set Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}

/-- **The pairing with a path of forms** of compact support in time, as a functional of the fields
in an order. -/
theorem exists_formPairing (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    {h : ℝ → Form M} (hhc : ∀ a, Continuous fun q : ℝ × M => h q.1 a q.2)
    (hh : ∀ t, IsConnection (h t)) {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0) (n : ℕ) :
    ∃ Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      ∀ (v : ℝ →ᵇ Completion (PairFields e)) (u : smoothPaths M),
        (∀ t, v t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (pathPairFields e F u t)) →
        Q v = ∫ t, l2Inner e ((u : PairPath M) t).2 (h t) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hcon : ∀ t, IsConnection fun a x => (rootDensity e (F t) x)⁻¹ • h t a x := fun t a =>
    ⟨((contMDiff_rootDensity e (F t)).inv₀ fun x => (rootDensity_pos e (F t) x).ne').smul
      (hh t a).1, fun x => by simp [(hh t a).2 x]⟩
  set w : ℝ → Completion (PairFields e) := fun t =>
    (formField e _ (hcon t) : Completion (PairFields e))
  have hroot : Continuous fun q : ℝ × M => rootDensity e (F q.1) q.2 :=
    (isSmoothFamily_rootDensity F hF).continuous
  have hwc : Continuous w := (Completion.continuous_coe _).comp (continuous_fields
    ((continuous_const (y := (0 : ℍ[ℝ]))).congr fun p => rfl)
    fun a => ((hroot.inv₀ fun p => (rootDensity_pos e (F p.1) p.2).ne').smul (hhc a)).congr
      fun p => by fin_cases a <;> rfl)
  obtain ⟨χ, hχc, hχ1, hχs⟩ : ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ t, |t| ≤ L → χ t = 1) ∧
      ∀ t, |L| + 1 < |t| → χ t = 0 :=
    ⟨fun t => max 0 (min 1 (|L| + 1 - |t|)), by fun_prop, fun t ht => by
      show max 0 (min 1 (|L| + 1 - |t|)) = 1
      rw [min_eq_left (by linarith [le_abs_self L]), max_eq_right zero_le_one],
      fun t ht => max_eq_left ((min_le_right _ _).trans (by linarith))⟩
  obtain ⟨Q₀, hQ₀, -⟩ := exists_windowPairing hχc hχs hwc
  refine ⟨Q₀.comp ((hT.inclusion ^ n).compLeftContinuousBounded ℝ), fun v u hv => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hQ₀]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.compLeftContinuousBounded_apply, hv, inclusion_pow_embed_self, w,
    Completion.inner_coe]
  rw [real_inner_comm, inner_formField]
  rcases le_or_gt |t| L with ht | ht
  · rw [hχ1 t ht, one_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [pathPairFields, LinearMap.coe_mk, AddHom.coe_mk, toPair_frameFields,
      toPair_smoothField]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ (rootDensity_pos e (F t) x).ne', one_mul, real_inner_comm]
  · simp [hhs t ht, l2Inner]

end FarTopology.InstantonClosed

end
