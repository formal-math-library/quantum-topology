/-
Solutions of index zero of regular data have one sign.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPairs
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedClasses
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# Signs of solutions of index zero

For regular interpolating data between admissible perturbations with a moving switch theory every
solution of index zero has a pair of auxiliary borders and a switchable square, hence one sign.

## Main results

* `FarTopology.InstantonClosed.HasMovingSwitchTheory.existsUnique_isSolutionSign`: the sign.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A solution of interpolating data is a path with ends. -/
theorem isEndPath_of_homotopy_isFlowLine {H : Homotopy P π P' π'} {α β : Form M}
    {A : ℝ → Form M} (h : H.IsFlowLine α β A) : IsEndPath e α β A :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- **A solution of index zero of regular data has exactly one sign**, for admissible ends and a
moving switch theory. -/
theorem HasMovingSwitchTheory.existsUnique_isSolutionSign {H : Homotopy P π P' π'}
    (hS : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) (d : OrientationData P π)
    (d' : OrientationData P' π') {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {A : ℝ → Form M}
    (hA : A ∈ Prod.fst '' H.indexZeroSolutions d d' a b) :
    ∃! σ, H.IsSolutionSign d d' a b A σ := by
  obtain ⟨⟨A, g⟩, hA, rfl⟩ := hA
  have hnd := fun c hc (_ : IsIrreducible e c) => hπ.2.1 c hc
  have hnd' := fun c hc (_ : IsIrreducible e' c) => hπ'.2.1 c hc
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π hnd
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' hnd'
  have hα := isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a)
  have hβ := isEndFraming_pointFraming d'
    (gaugeTransform_mem_criticalSet P' π' hA.1 (mem_criticalSet_rep d' b))
    (isIrreducible_gaugeTransform (isIrreducible_rep d' b) hA.1)
  rw [pointFraming_rep] at hα
  rw [pointFraming_rep_gauge d' b hA.1] at hβ
  exact (hS.switchable () _ _ A _ _ hα hβ
    (isEndPath_of_homotopy_isFlowLine hA.2.1)).existsUnique_isSolutionSign hA
      (exists_isSolutionPair_of_mem_indexZeroSolutions H hM hδ hδ' hreg hnd hnd' d d' hA)

end FarTopology.InstantonClosed

end
