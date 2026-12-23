/-
The Euler characteristic theorem of instanton homology from the clauses it rests on.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Casson.Basic
import Canon.InstantonFloer.Closed.Proofs.Casson.CutPath
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerModel
import Canon.InstantonFloer.Closed.Proofs.Casson.ModelExists
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.EndFraming
import Canon.InstantonFloer.Closed.Proofs.Generic.AdmissibleExists
import Canon.InstantonFloer.Closed.Proofs.Grading.Lowering
import Canon.InstantonFloer.Closed.Proofs.Poincare.Degrees
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.Proofs.Coframe
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold3.Brieskorn
import Canon.Other.Proofs.Manifold.Casson.Heegaard.Proofs

/-!
# The Euler characteristic of instanton homology from its inputs

Casson's invariant exists, frames, perturbation spaces and orientation data exist, small generic
layer times on a marked Heegaard splitting span, admissible perturbations are residual among the
small ones, generic differentials lower the grading by one, and the link of `z₀² + z₁³ + z₂⁵` has
two classes of degrees `0` and `4`.  Cones of cut complexes along critical families read the
parity of the degree of a class as the sign of its meeting in a Heegaard splitting.  So the Euler
characteristic theorem follows from: the differentials of admissible perturbations square to
zero, and their graded groups are invariants of the oriented manifold.

## Main results

* `FarTopology.InstantonClosed.eulerChar_instantonHomology_of_inputs`: the theorem.
-/

open scoped Manifold ContDiff
open Set Module Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Canon.CassonHeegaard FarTopology.InstantonClosed.Casson SU2Rep

/-- **The Euler characteristic theorem from its inputs**: square zero (`hsq`) and invariance of
the graded groups (`hinv`). -/
theorem eulerChar_instantonHomology_of_inputs
    (hsq : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M →
      ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
        IsAdmissible P.toPerturbationFamily π →
        ∀ d : OrientationData P.toPerturbationFamily π, differential d ∘ₗ differential d = 0)
    (hinv : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M →
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j)) :
    ∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      _root_.Casson.IsCassonInvariant lam ∧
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
                  (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3)))) := by
  obtain ⟨⟨f, hf, -⟩, -⟩ := Canon.cassonInvariant_heegaard_proved
  have hlam := _root_.Casson.isCassonInvariant_toOurs hf
  refine ⟨_, hlam, fun M _ _ _ _ _ _ o hM => ?_⟩
  have : CompactSpace M := hM.2.2.1
  have : ConnectedSpace M := hM.2.2.2.2.1
  have hgen : ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
      IsAdmissible P.toPerturbationFamily π →
        Nonempty (OrientationData P.toPerturbationFamily π) := fun e P π hπ =>
    Cylinder.nonempty_orientationData_of_nondegenerate fun A hA _ =>
      hπ.2.1 _ hA
  have hiso : ∀ (e e' : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j) :=
    hinv M (-o) hM M (-o) (Diffeomorph.refl (𝓡 3) M ∞)
      (Manifold.Orientation.preserves_diffeomorph_refl _)
  refine ⟨?_, fun e P π d hπ => ?_⟩
  · obtain ⟨e⟩ := GaugeAnalysis.HomologySphereFrame.nonempty_orientedFrame (-o) hM
    obtain ⟨P⟩ := nonempty_perturbationSpace e
    obtain ⟨π, hπ⟩ := exists_admissible hM P
    exact ⟨e, P, π, criticalSet_zero_eq_flat _, hπ, hgen e P π hπ⟩
  have hadm : ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
      IsAdmissible P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
          Nonempty (OrientationData P.toPerturbationFamily π) ∧
          ∀ d : OrientationData P.toPerturbationFamily π,
            (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
              differential d ∘ₗ differential d = 0 := fun e P π hπ =>
    ⟨finite_irreducibleCriticalClass_of_isGeneric _ _ hπ.2,
      hgen e P π hπ, fun d =>
        ⟨map_differential_degreePart_le_of_isGeneric hπ.2 d,
        hsq M (-o) hM e P π hπ d⟩⟩
  obtain ⟨hfin, hsum⟩ := eulerChar_of_collarModels hlam hM hadm hiso
    (exists_layerModel hM fun _ _ C hp hlU hlV _ => C.hasCriticalCones hp hlU hlV) e P π d hπ
  exact ⟨hfin, hsum, fun h => Poincare.floer_clause_of_inputs h hM P
    (hadm e P) (fun π₁ π₂ => hiso e e P π₁ P π₂) d hπ hsum⟩

end FarTopology.InstantonClosed

end
