/-
A closed oriented 3-manifold over any model and in any universe, carried to a model in `Type`.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Skein.Functoriality
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Transfer of closed 3-manifolds

A closed oriented 3-manifold over any model with corners is, by an orientation preserving
diffeomorphism, a manifold over `ℝ³` whose carrier is a subset of a Euclidean space.

## Main results

* `Skein.OtherBridge.exists_euclidean_model`: the model in `Type`.
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A compact manifold over `ℝ³` is diffeomorphic to one carried by a set of Euclidean space. -/
theorem exists_euclidean_carrier {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] :
    ∃ (N' : Type) (_ : TopologicalSpace N') (_ : T2Space N') (_ : CompactSpace N')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N') (_ : IsManifold (𝓡 3) ∞ N'),
      Nonempty (N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N') := by
  obtain ⟨n, f, -, hf, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := N)
  let e : range f ≃ₜ N := hf.isEmbedding.toHomeomorph.symm
  let cs := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  exact ⟨range f, inferInstance, inferInstance, e.symm.compactSpace, cs,
    e.isManifold_pullback (𝓡 3) ∞, ⟨(e.diffeomorphPullback (𝓡 3) ∞).symm⟩⟩

variable [FiniteDimensional ℝ E]

/-- A 3-manifold without boundary over any model is, by the identity map, one over `ℝ³`. -/
theorem exists_euclidean_charts (hE : finrank ℝ E = 3) [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] :
    ∃ (N' : Type) (_ : TopologicalSpace N') (_ : T2Space N') (_ : CompactSpace N')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N') (_ : IsManifold (𝓡 3) ∞ N'),
      Nonempty (M ≃ₘ^∞⟮I, 𝓡 3⟯ N') := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  let ψ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin 3)) :=
    (Manifold.interiorModel I).transHomeomorph L.toHomeomorph
  have hψ : ContMDiffOn I (𝓡 3) ∞ ψ ψ.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (Manifold.contMDiffOn_interiorModel I ∞)
  have hψ' : ContMDiffOn (𝓡 3) I ∞ ψ.symm ψ.target :=
    (Manifold.contMDiffOn_interiorModel_symm I ∞).comp L.symm.contDiff.contMDiff.contMDiffOn
      fun _ hy => hy
  have h : ∀ x : M, chartAt H x x ∈ ψ.source := fun x =>
    Manifold.chartAt_mem_source_interiorModel I M x
  have := Manifold.ModelChange.isManifold I (𝓡 3) hψ hψ' M h
  obtain ⟨N', _, _, _, _, _, ⟨e⟩⟩ :=
    exists_euclidean_carrier (N := Manifold.ModelChange ψ M h)
  exact ⟨N', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(Manifold.ModelChange.diffeomorph I (𝓡 3) hψ hψ' M h).trans e⟩⟩

/-- **Transfer to `Type`.**  A closed oriented 3-manifold over any model is diffeomorphic,
preserving orientation, to one over `ℝ³` in `Type`. -/
theorem exists_euclidean_model (hE : finrank ℝ E = 3) [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o' : Manifold.Orientation (𝓡 3) N) (Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ N), o.Preserves o' Φ := by
  obtain ⟨N, _, _, _, _, _, ⟨Φ⟩⟩ := exists_euclidean_charts (I := I) (M := M) hE
  have hsm : ContMDiff (𝓡 3) I 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  have hbij : ∀ x, Bijective (Canon.differential (𝓡 3) I Φ.symm x) := fun x =>
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let o₁ := o.toOther.comap (Φ.symm : N → M) hsm hbij
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Manifold.Orientation.ofOther o₁, Φ, ?_⟩
  have h : (Manifold.Orientation.ofOther o₁).Preserves o Φ.symm :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1
      (Canon.ManifoldOrientation.isOrientationPreserving_comap o.toOther _ hsm hbij)
  exact h.diffeomorph_symm

end Skein.OtherBridge
