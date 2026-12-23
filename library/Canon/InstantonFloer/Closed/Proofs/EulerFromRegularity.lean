/-
The Euler characteristic theorem from regular data and homotopies of continuation maps.
-/
import Canon.InstantonFloer.Closed.Proofs.EulerCharacteristic
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoRawCurves
import Canon.InstantonFloer.Closed.Proofs.Grading.FromRegularity

/-!
# The Euler characteristic theorem from regular data and homotopies

The differentials of admissible data square to zero, and regular data with homotopies of the
composites of reversed continuation maps to the identity make the graded groups invariants of the
oriented manifold.  So these two facts give the Euler characteristic theorem.

* `FarTopology.InstantonClosed.eulerChar_of_regular_and_homotopic`: the theorem from these facts.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- **The Euler characteristic theorem from regular data and homotopies of continuation maps.** -/
theorem eulerChar_of_regular_and_homotopic
    (exists_regular : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M →
      ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element),
        IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
          ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
            ∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
              K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame)
    (continuation_homotopic : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M →
      ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element)
        (d : OrientationData P.toPerturbationFamily π)
        (d' : OrientationData P'.toPerturbationFamily π'),
        IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
          ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
          ∀ H' : Homotopy P'.toPerturbationFamily π' P.toPerturbationFamily π, H'.IsRegular →
            AreFramesJoined e' e H'.frame (fun t => H.frame (1 - t)) →
            ∃ k : (IrreducibleCriticalClass P.toPerturbationFamily π →₀ ℤ) →ₗ[ℤ]
                (IrreducibleCriticalClass P.toPerturbationFamily π →₀ ℤ),
              H'.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
                differential d ∘ₗ k + k ∘ₗ differential d) :
    ∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      Casson.IsCassonInvariant lam ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
        (∃ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
          criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
            IsAdmissible P.toPerturbationFamily π ∧
              Nonempty (OrientationData P.toPerturbationFamily π)) ∧
        ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
          (d : OrientationData P.toPerturbationFamily π), IsAdmissible P.toPerturbationFamily π →
          (∀ j : ZMod 8, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
            ∑ j : ZMod 8, (-1) ^ j.val * (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
              2 * lam M o hM ∧
            (Manifold3.IsBrieskornManifold ![2, 3, 5] M o →
              lam M o hM = -1 ∧ ∀ j : ZMod 8,
                ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
                  (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3)))) :=
  eulerChar_instantonHomology_of_inputs
    (fun M _ _ _ _ _ _ _ hM _ _ _ hπ d =>
      have : CompactSpace M := hM.2.2.1
      have : ConnectedSpace M := hM.2.2.2.2.1
      differential_comp_differential_of_admissibleData hM hπ d)
    fun M _ _ _ _ _ _ o hM N _ _ _ _ _ _ o' f hf =>
      (grading_of_regular_and_homotopic M o hM (exists_regular M o hM)
        (continuation_homotopic M o hM)).2.2.2.2 N o' f hf

end FarTopology.InstantonClosed

end
