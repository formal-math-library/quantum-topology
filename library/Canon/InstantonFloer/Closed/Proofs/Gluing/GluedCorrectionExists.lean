/-
The corrections of the half-lines at broken solutions exist.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedHalfLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedSolutionsAfter
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials

/-!
# The corrections at broken solutions

For regular data between admissible ends a trajectory of index one and a solution of index zero
through one connection give glued corrections along all large lengths, on either side.

## Main results

* `FarTopology.InstantonClosed.exists_isGluedCorrection_before`,
  `FarTopology.InstantonClosed.exists_isGluedCorrection_after`: the corrections.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)

include hM hπ hπ' hreg

/-- **The corrections at a solution broken before.** -/
theorem exists_isGluedCorrection_before (p : brokenBefore H d d' a c) (A : ℝ → Form M)
    (h : M → ℍ[ℝ]) (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) (k₁ : M → ℍ[ℝ])
    (hk : (p.1.2.2, k₁) ∈ H.indexZeroSolutions d d' p.1.1 c) :
    ∃ (δ T₁ : ℝ) (ρ : ℝ → ℝ) (v : ℝ → PairPath M),
      IsGluedCorrection H (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₁ ρ v := by
  obtain ⟨δ, T₁, R, v, ρ, hδ, -, -, hρ, hK, hv⟩ :=
    exists_gluedSolutions_of_index_before H d d' hM hπ hπ' hreg hA hk
  exact ⟨δ, T₁, ρ, v, hδ, hρ, hK, fun T hT => ⟨(hv T hT).1, (hv T hT).2.1⟩,
    fun T hT => (hv T hT).2.2.1, fun T hT => (hv T hT).2.2.2.2, R, fun T hT => (hv T hT).2.2.2.1⟩

/-- **The corrections at a solution broken after.** -/
theorem exists_isGluedCorrection_after {f f' : Form M → ℝ} (hpot : IsFlowPotentialPair H f f')
    (p : brokenAfter H d d' a c) (A : ℝ → Form M) (h : M → ℍ[ℝ])
    (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c) (k₀ : M → ℍ[ℝ])
    (hk : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) :
    ∃ (δ T₁ : ℝ) (ρ : ℝ → ℝ) (v : ℝ → PairPath M),
      IsGluedCorrection H (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₁ ρ v := by
  have hb := rep_mem_criticalSet d' p.1.1
  have hα := rep_mem_criticalSet d a
  have hhc := gaugeTransform_mem_criticalSet P' π' hA.1 (rep_mem_criticalSet d' c)
  have hη := gaugeTransform_mem_criticalSet P' π' hk.1 hb
  have hγ := gaugeTransform_mem_criticalSet P' π' hk.1 hhc
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d' p.1.1) hk.1
  have hγi := isIrreducible_gaugeTransform
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hA.1) hk.1
  have hflow := isFlowLine_gaugeTransform hk.1 hb.1 hhc.1 hA.2.1
  have hidx : HasIndexOne P' π' fun s => gaugeTransform e' k₀ (A s) := by
    refine (hpot.hasIndexOne_iff' _ hη hηi _ hγ hγi _ hflow).2 ?_
    rw [hpot.invariant' _ hk.1 _ hb.1, hpot.invariant' _ hk.1 _ hhc.1,
      perturbedChernSimons_gaugeTransform P' π' hb.1 hk.1,
      perturbedChernSimons_gaugeTransform P' π' hhc.1 hk.1]
    have h₁ := hpot.indexOneTrajectories_value' d' hA
    dsimp only at h₁
    linarith
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨B, hB, h0⟩ := exists_orderZeroInverse H hM ⟨hα, isIrreducible_rep d a⟩ ⟨hη, hηi⟩ hδ₀
    hδ₁ hreg hk.2.1 hk.2.2
  obtain ⟨δ, T₁, R, v, ρ, hδ, -, -, hρ, hK, hv⟩ :=
    exists_gluedSolutions_after H hk.2.1 hflow hα.1 hη.1 hγ.1
      (hπ'.2.2 _ hη _ hγ _ hflow) hidx
      (injective_hessianEnd_of_isNondegenerate hη.1 hηi (hπ'.2.1 _ hη))
      (injective_hessianEnd_of_isNondegenerate hγ.1 hγi (hπ'.2.1 _ hγ)) hB h0
  exact ⟨δ, T₁, ρ, v, hδ, hρ, hK, fun T hT => ⟨(hv T hT).1, (hv T hT).2.1⟩,
    fun T hT => (hv T hT).2.2.1, fun T hT => (hv T hT).2.2.2.2, R, fun T hT => (hv T hT).2.2.2.1⟩

end FarTopology.InstantonClosed

end
