/-
Every connected closed oriented 3-manifold is surgery on a framed link of the 3-sphere.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# Surgery gluings with curves

A connected closed oriented 3-manifold is surgery on a framed link of the 3-sphere, and the new
cores and the point at infinity are covered by finitely many smooth curves.

## Main results

* `CGP.exists_surgeryGluing_curves`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon in
/-- **Every connected manifold is surgery on a link**, with the new cores and the point at
infinity covered by finitely many smooth curves. -/
theorem exists_surgeryGluing_curves (X₀ : Canon.ClosedOrientedManifold 3)
    [ConnectedSpace X₀.carrier] :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X₀.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier)
      (k : Fin L.numComponents ⊕ Unit → ℝ → X₀.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X₀.orientation τ ψ σ ∧ (∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) ∧
      IsClosed (⋃ j, range (k j)) ∧ (∀ i t, k (.inl i) t = σ i (t, 0)) ∧
      ∀ t, k (.inr ()) t = ψ SphereThree.northPole := by
  obtain ⟨N, hN, hMN⟩ := exists_isSurgeryEquivalent_orientedSphereThree X₀
  obtain ⟨φ₀, hφ₀⟩ := hMN.exists_diffeomorph
  obtain ⟨K, τ, ψ₀, σ₀, g₀, -⟩ :=
    hN.exists_isSurgeryGluing_avoiding (m := 0) (c := Fin.elim0) fun j => j.elim0
  have g₁ := g₀.postcomp_diffeomorph φ₀.symm hφ₀.symm_diffeomorph
  let L : SpatialFramedLink := ⟨K, Link.normalField τ 1, g₀.tubes.isFraming_normalField⟩
  have hτ : L.toLink.HasTubeFramings τ L.framingNumber := by
    have hf : K.HasTubeFramings τ fun i =>
        linkingNumber (g₀.tubes.areDisjointLoops_longitude i i).symm :=
      ⟨g₀.tubes, fun i => ⟨(g₀.tubes.areDisjointLoops_longitude i i).symm, rfl⟩⟩
    exact (funext hf.framingNumber_eq).symm ▸ hf
  let k : Fin L.numComponents ⊕ Unit → ℝ → X₀.carrier :=
    Sum.elim (fun i t => φ₀.symm (σ₀ i (t, 0))) fun _ _ => φ₀.symm (ψ₀ SphereThree.northPole)
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (i | -)
    · exact fun t => ContMDiffAt.comp (g := fun p => φ₀.symm (σ₀ i p)) t
        (g₁.solid_localDiffeomorph i (t, 0)).contMDiffAt
        ((contDiff_id.prodMk contDiff_const).contMDiff t)
    · exact contMDiff_const
  have hclosed : IsClosed (⋃ j, range (k j)) := by
    refine isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_
    rcases j with i | _
    · exact Periodic.compact_of_continuous (fun t => g₁.solid_periodic i t 0) one_ne_zero
        (hk (.inl i)).continuous
    · simp only [k, Sum.elim_inr, range_const]
      exact isCompact_singleton
  exact ⟨L, τ, _, _, k, hτ, g₁, hk, hclosed, fun _ _ => rfl, fun _ => rfl⟩

end CGP

end
