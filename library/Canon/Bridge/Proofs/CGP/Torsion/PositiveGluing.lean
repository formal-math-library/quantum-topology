/-
Closed three-manifolds are surgeries along positive tubes.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# Surgery along positive tubes

* `Canon.ClosedOrientedManifold.exists_positive_gluing`: a closed connected oriented 3-manifold is
  surgery on a link with positive tubes.
-/

namespace Canon

open SolidTorus (coverManifoldOrientation)

/-- **A connected closed manifold is surgery along positive tubes.** -/
theorem ClosedOrientedManifold.exists_positive_gluing (X : ClosedOrientedManifold 3)
    [ConnectedSpace X.carrier] :
    ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → X.carrier) (σ : Fin F.numComponents → ℝ × ℂ → X.carrier),
      F.toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
      ∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p := by
  obtain ⟨N, hN, hXN⟩ := exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨f, hf⟩ := hXN.exists_diffeomorph
  obtain ⟨K, T, ψ, σ, g₀, -⟩ :=
    hN.exists_isSurgeryGluing_avoiding (m := 0) (c := Fin.elim0) fun j => j.elim0
  have g₁ := g₀.postcomp_diffeomorph f.symm hf.symm_diffeomorph
  let F : SpatialFramedLink := ⟨K, Link.normalField T 1, g₀.tubes.isFraming_normalField⟩
  have hτ : F.toLink.HasTubeFramings T fun i =>
      linkingNumber (g₀.tubes.areDisjointLoops_longitude i i).symm :=
    ⟨g₀.tubes, fun i => ⟨(g₀.tubes.areDisjointLoops_longitude i i).symm, rfl⟩⟩
  choose ε hε using fun i => g₀.tubes.exists_unit_eq_tubeSign i
  obtain ⟨τ, σ', -, g, hpos, -⟩ := g₁.exists_positiveGluing hτ hε
  exact ⟨F, τ, _, σ', g, hpos⟩

end Canon
