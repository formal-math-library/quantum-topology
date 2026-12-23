/-
Equivalent bordisms of surfaces as surgery along the empty link.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery

/-!
# Surgery along the empty link

A diffeomorphism of bordisms that preserves orientation and keeps the collars near the boundary is
surgery along the empty link.

## Main results

* `Export.isSurgeryAlong_diffeomorph`
* `Export.isSurgeryAlong_roundTrip`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Export

/-- An equivalence of bordisms is surgery along no tubes. -/
theorem isSurgeryAlong_diffeomorph {X Y : Canon.ClosedOrientedManifold 2}
    {A B : Canon.Bordism X Y}
    (Φ : A.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ B.carrier)
    (hΦ : Canon.IsOrientationPreserving A.orientation B.orientation Φ)
    (hin : ∀ x, Φ ∘ A.inCollar =ᶠ[𝓝 (x, 0)] B.inCollar)
    (hout : ∀ y, Φ ∘ A.outCollar =ᶠ[𝓝 (y, 0)] B.outCollar)
    (τ : Fin 0 → Circle × ℂ → A.carrier) (σ : Fin 0 → Circle × ℂ → B.carrier) :
    A.IsSurgeryAlong B τ σ Φ := by
  refine ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, inferInstance⟩, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, Φ.contMDiff.contMDiffOn, Φ.injective.injOn, ?_,
    fun p _ => hΦ p, fun i => i.elim0, fun p _ _ => (Φ.toHomeomorph.map_nhds_eq p).ge⟩,
    fun i => i.elim0, fun i => i.elim0, hin, hout⟩
  simp only [iUnion_of_empty, compl_empty, image_univ]
  exact Φ.surjective.range_eq

variable {S T : BordismB.ClosedOrientedManifold 2}

/-- A bordism of the other part of the library is surgery on no tubes to its copy through this library. -/
theorem isSurgeryAlong_roundTrip (W : Canon.Bordism S.toOther T.toOther)
    (τ : Fin 0 → Circle × ℂ → W.carrier)
    (σ : Fin 0 → Circle × ℂ → (BordismB.ofOther W).toOther.carrier) :
    W.IsSurgeryAlong (BordismB.ofOther W).toOther τ σ (BordismB.roundTrip W) :=
  isSurgeryAlong_diffeomorph _ (BordismB.isOrientationPreserving_roundTrip W)
    (fun _ => Eventually.of_forall fun q => BordismB.roundTrip_inCollar W q)
    (fun _ => Eventually.of_forall fun q => BordismB.roundTrip_outCollar W q) τ σ

end Export
