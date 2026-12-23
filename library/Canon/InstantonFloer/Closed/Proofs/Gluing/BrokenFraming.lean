/-
Glued borders frame along families with fixed ends near a broken solution of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFixedFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns

/-!
# Framings near broken solutions

For admissible ends the Hessians at the critical points met by a broken solution of index one are
injective, so along families with fixed ends near its two pieces the glued border of framings of
the pieces frames the interpolating data.

## Main results

* `FarTopology.InstantonClosed.eventually_isPathFraming_brokenBefore`: broken before.
* `FarTopology.InstantonClosed.eventually_isPathFraming_brokenAfter`: broken after.
-/

open Set Filter Topology InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- The Hessian at a transform of an irreducible critical point of an admissible functional
is injective. -/
theorem injective_hessianEnd_gauge_rep {f : OrientedFrame o} {Q : PerturbationFamily f}
    {q : Q.Element} (hq : IsAdmissible Q q) (D : OrientationData Q q)
    (b : IrreducibleCriticalClass Q q) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    Function.Injective (hessianEnd Q q
      (gaugeTransform_mem_criticalSet Q q hg (rep_mem_criticalSet D b)).1) :=
  injective_hessianEnd_of_isNondegenerate _
    (isIrreducible_gaugeTransform (isIrreducible_rep D b) hg)
    (hq.2.1 _
      (gaugeTransform_mem_criticalSet Q q hg (rep_mem_criticalSet D b)))

variable (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')

include hπ hπ' in
/-- **The glued border frames near a solution broken before**, along families with the fixed late
end of the moved solution. -/
theorem eventually_isPathFraming_brokenBefore (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h k₁ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hk : (p.1.2.2, k₁) ∈ H.indexZeroSolutions d d' p.1.1 c)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun r => hessian P π (A r)) x₁)
    (hx₂ : IsPathFraming e (fun r => H.operatorAt r (gaugeTransform (H.frame r) h (p.1.2.2 r))) x₂)
    (q : ℝ → ℝ → Form M)
    (hq : ∀ᶠ T in atTop, IsEndPath e (d.rep a)
      (gaugeTransform e' h (gaugeTransform e' k₁ (d'.rep c))) (q T))
    (hn : IsNearPieces e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) q) :
    ∀ᶠ T : ℝ in atTop, IsPathFraming e (fun r => H.operatorAt r (q T r))
      (gluedBorder x₂ x₁ (T - 1 * T, -T - 1 * T)) := by
  have hγ₁ := gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' c)
  have hγ := gaugeTransform_mem_criticalSet P' π' hA.1 hγ₁
  refine eventually_isPathFraming_gluedBorder_before H (isConnection_rep d a)
    (gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d p.1.1)).1 hγ.1
    (injective_hessianEnd_of_isNondegenerate _ (isIrreducible_rep d a)
      (hπ.2.1 _ (rep_mem_criticalSet d a)))
    (injective_hessianEnd_gauge_rep hπ d p.1.1 hA.1)
    (injective_hessianEnd_of_isNondegenerate _
      (isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk.1)
        hA.1) (hπ'.2.1 _ hγ))
    (isEndPath_of_isFlowLine hA.2.1)
    (isEndPath_of_homotopy_isFlowLine (homotopy_isFlowLine_gaugeTransform H hA.1
      (isConnection_rep d p.1.1) hγ₁.1 hk.2.1))
    hx₁ hx₂ ?_ (.of_forall fun T => by ring) q hq hn
  exact (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add_atTop tendsto_id)).congr fun T => by
    simp [Function.comp]; ring

include hπ hπ' in
/-- **The glued border frames near a solution broken after**, along families with the fixed late
end of the moved trajectory. -/
theorem eventually_isPathFraming_brokenAfter (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun r => H.operatorAt r (p.1.2.1 r)) x₁)
    (hx₂ : IsPathFraming e (fun r => hessian P' π' (gaugeTransform e' k₀ (A r))) x₂)
    (q : ℝ → ℝ → Form M)
    (hq : ∀ᶠ T in atTop, IsEndPath e (d.rep a)
      (gaugeTransform e' k₀ (gaugeTransform e' h (d'.rep c))) (q T))
    (hn : IsNearPieces e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) q) :
    ∀ᶠ T : ℝ in atTop, IsPathFraming e (fun r => H.operatorAt r (q T r))
      (gluedBorder x₂ x₁ (T - -1 * T, -T - -1 * T)) := by
  have hhc := gaugeTransform_mem_criticalSet P' π' hA.1 (rep_mem_criticalSet d' c)
  have hb := gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' p.1.1)
  have hγ := gaugeTransform_mem_criticalSet P' π' hk.1 hhc
  refine eventually_isPathFraming_gluedBorder_after H (isConnection_rep d a) hb.1 hγ.1
    (injective_hessianEnd_of_isNondegenerate _ (isIrreducible_rep d a)
      (hπ.2.1 _ (rep_mem_criticalSet d a)))
    (injective_hessianEnd_gauge_rep hπ' d' p.1.1 hk.1)
    (injective_hessianEnd_of_isNondegenerate _
      (isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hA.1)
        hk.1) (hπ'.2.1 _ hγ))
    (isEndPath_of_homotopy_isFlowLine hk.2.1)
    ((isEndPath_of_isFlowLine (isFlowLine_gaugeTransform hk.1 (isConnection_rep d' p.1.1) hhc.1
      hA.2.1)).changeFrame hb.1 hγ.1)
    hx₁ hx₂ ?_ (.of_forall fun T => by ring) q hq hn
  exact (tendsto_id.atTop_add_atTop tendsto_id).congr fun T => by simp [id]

end FarTopology.InstantonClosed

end
