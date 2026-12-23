/-
The adjoint equation along rigid solutions near a spliced pair, uniformly in the length.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingTestAdjoint

/-!
# The adjoint equation near a spliced pair

Where the equations of the two solutions of a pair have one bounded solution for every bounded
right hand side, the composite equation along a rigid solution near the spliced path of a long
neck has one too, with one bound for all lengths.  The densities of the composite frames have
common bounds, so the adjoint equation then has solutions of bounded integral with one constant.

* `FarTopology.InstantonClosed.exists_hasTestAdjoint_composite`: the adjoint equation.
-/

open Set Filter Module Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) (d : OrientationData P π) (d' : OrientationData P' π')
  {a z : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'} {L L' : ℝ → Form M}
  {h k : M → ℍ[ℝ]}

/-- **The adjoint equation along rigid solutions near a spliced pair**, with one constant for all
long necks: hadj of `exists_radius_unique_composite`, where the equations of the two solutions
have one bounded solution for every bounded right hand side. -/
theorem exists_hasTestAdjoint_composite (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z)
    (hfirst : ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame
        H.smooth_frame (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
        (fun s => Real.smoothTransition s • π') t (hL.2.1.1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v)
    (hsecond : ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' K.frame
        (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
        (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t
        ((isEndPath_movedSolution H K d d' hL hL').1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e K.frame) B f v) :
    ∃ c, 0 ≤ c ∧ ∃ r > 0, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ r) →
          ∀ (hu : ∀ t, IsConnection (u t)) (K₂ : ℝ)
            (hDu : IsSliceData e F (concatGradient H K T) K₂), HasTestAdjoint hDu hu 0 c := by
  obtain ⟨c, hc, ρ, hρ, hterm⟩ := exists_radius_solvable_composite H K d d' hL hL' hfirst hsecond
  obtain ⟨w₀, w₁, hw₀, -, hw⟩ := exists_inv_det_transition_compositeFrame_mem_Icc H K
  refine ⟨√w₁ * c / √w₀, by positivity, ρ, hρ, ?_⟩
  filter_upwards [hterm, eventually_ge_atTop 1] with T hT hT1 F hl hr u hur hn hu K₂ hDu
  obtain ⟨g, hg, hu', -⟩ := hur
  obtain rfl : F = compositeFrame H K T := eq_compositeFrame H K hl hr
  have ha := rep_mem_criticalSet d a
  have hq := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z)
  have hF : ∀ i j, IsSmoothFamily fun t x => e.transition (compositeFrame H K T t) x i j :=
    isSmoothFamily_compositeFrame H K (fun _ hs => if_pos hs)
      (fun s hs => compositeFrame_of_nonneg H K hT1 hs) hT1
  have hFe : ∀ t, T + 1 ≤ |t| → compositeFrame H K T t = e := fun t ht =>
    compositeFrame_eq H K hl hr ht
  have hFr : ∀ t, T + 1 ≤ t → compositeFrame H K T t = e := fun t ht =>
    hFe t (ht.trans (le_abs_self t))
  have hFl : ∀ t, t ≤ -(T + 1) → compositeFrame H K T t = e := fun t ht =>
    hFe t (le_abs.2 (Or.inr (by linarith)))
  obtain ⟨hη₁, hη₂, hηπ, hη0⟩ := composite_coefficients H K hT1
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ := exists_movingPath_of_ends P P' _ hF _ _
    (by linarith : (0 : ℝ) ≤ T + 1) hFe hη₁ hη₂ (π := π) hηπ hη0 ha.1 hq.1 hu'.1
    hu'.2.1 hu'.2.2.2.1 hu'.2.2.2.2
  obtain ⟨hzero, hsolve⟩ := hT hT1 u hu'.1 hn B hB
  obtain ⟨K', B', hK', hadj⟩ := exists_movingPath_adjoint P P' _ hF _ _ hFe hu'.1 hB
  have hD := isMovingOperator_pathLinearization P P' _ hF _ _
    (fun t D hD => concatGradient_eq_twoGradient H K hT1 t hD) hu'.1
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hq.1
    (injective_hessianEnd_of_isNondegenerate hq.1
      (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg)
      (hnd _ hq (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg))) (endTerm_coe hq.1)
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial ha.1
    (injective_hessianEnd_of_isNondegenerate ha.1 (isIrreducible_rep d a)
      (hnd _ ha (isIrreducible_rep d a))) (endTerm_coe ha.1)
  have hgp' := isEndGap_movingHessian e e isConnection_trivial (hFr (T + 1) le_rfl) hgp
  have hgm' := isEndGap_movingHessian e e isConnection_trivial (hFl (-(T + 1)) le_rfl) hgm
  rw [movedTerm_self (endTerm_coe hq.1)] at hgp'
  rw [movedTerm_self (endTerm_coe ha.1)] at hgm'
  exact hasTestAdjoint_of_solvable hDu hD hM (by linarith : (0 : ℝ) ≤ T + 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl]) (fun t ht => by rw [hFr t ht, hFr _ le_rfl])
    hB hK' hadj hκ hp hm (adjoint_endTerm hq.1) (adjoint_endTerm ha.1) hgp' hgm' hzero hsolve
    hc hw₀ fun t x => hw T _ hl hr t x

end FarTopology.InstantonClosed

end
