/-
The continuation map of regular data commutes with the differentials, from the oriented curves.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliHalfLines
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliPhaseUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliTangents
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationComm

/-!
# The half-lines along oriented curves and the chain map law

Curves along the positive tangents of the moduli spaces of index one fill neighbourhoods of their
points, and the phase of each direction along them grows as the sign of that direction says.  So
they give the readings and the half-lines at the broken solutions which make the continuation map
commute with the differentials.

## Main results

* `FarTopology.InstantonClosed.continuationMap_comm_of_curves_of_splices`: the chain map law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π') (hreg : H.IsRegular)
  (d : OrientationData P π) (d' : OrientationData P' π')
  (hS : HasSwitchTheory P π) (hS' : HasSwitchTheory P' π')
  (hspl : HasSplicedSwitchTheory P π P π P' π' (fun _ => hessian P π) H.operatorAt
    (fun _ => H.operatorAt) 1)
  (hspl' : HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
    (fun _ => H.operatorAt) (-1))
  (hcurves : ∀ a c (x : moduliSpace H d d' a c),
    ∃ (G : ℝ → moduliSpace H d d' a c) (k : PairPath M),
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧ IsPositiveKernelVector x k ∧
      (∀ (g : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ),
        Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
        (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
        (∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
          ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
            covDeriv (H.frame (κ * T + s)) (pathForm x.1 (κ * T + s)) ψ i y)
              (V T (κ * T + s)) = 0) →
        HasDerivAt (fun s => neckPhase g ρ κ V T (G s).1)
          (-κ * ∫ s, ρ s * l2Inner g (k (κ * T + s)).2 (V T (κ * T + s))) 0) ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k', IsPositiveKernelVector (G r) k' ∧ ∀ (t : ℝ) (h : Form M),
        IsConnection h → (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (fun i y => covDeriv (H.frame t) (pathForm (G r).1 t) ψ i y) h = 0) →
        HasDerivAt (fun s => l2Inner e (pathForm (G s).1 t) h) (l2Inner e (k' t).2 h) r)

include hM hπ hπ' hreg hS hS' hspl hspl' hcurves in
/-- **The continuation map of regular data commutes with the differentials**, given the switch
theories, the spliced ones, and curves along the positive tangents of the moduli spaces of index
one whose velocities near their middle are positive tangents. -/
theorem continuationMap_comm_of_curves_of_splices :
    H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d' := by
  refine continuationMap_comm_of_inputs hM hπ hπ' H hreg d d' hS hS' fun a c => ?_
  obtain ⟨f, f', h⟩ := exists_isFlowPotentialPair_of_isAdmissible H hM hreg hπ hπ'
  have hH := hasMovingSwitchTheory_homotopy H hπ hπ'
  have hindex : ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
          f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1 :=
    fun g hg w hw => (h.isIndexOneSolution_rep_iff d d' a c g hg w hw).1
  choose G k hc hi h0 hp hphase hcurve using hcurves a c
  refine exists_moduliHalfLines hM hπ hπ' hreg h hH (pos := IsPositiveKernelVector) (G := G)
    (fγ := fun x => pointFraming d' (moduliEnd x.1)) (fun x v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩)
    (fun x v hv => hv.2.2.2) (isSwitchable_pathForm hH) (fun x => ⟨k x, hp x, hphase x⟩)
    (fun _ => rfl) hS hS' hspl' hspl hc hi h0 ?_
    (fun x v v' hv hv' => hv.exists_pos_smul hH hM hπ hπ' hreg hv') hcurve
  intro x ε hε _
  refine image_Ioo_mem_nhds_moduliSpace hM hπ hπ' hreg hindex ?_ (hc x) (hi x) (h0 x) hε
  intro A hA
  choose g hg hline using hA
  exact exists_subseq_decay_of_index_one hπ hπ' H d d' h.invariant h.invariant' h.one_le
    h.one_le' h.nonneg a c hg (fun n => (hline n).1)
    fun n => (hindex _ (hg n) _ (hline n).1 (hline n)).le

end FarTopology.InstantonClosed

end
