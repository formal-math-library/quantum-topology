/-
Duals of triangulated bordisms that are carried along diffeomorphisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TransportedBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedDual

/-!
# Duals of transported triangulations

A triangulated bordism with smoothed coordinates and its image under a diffeomorphism that respects
the collars have the same dual.

## Main result

* `DefectTQFT.SmoothedBordism.toHom_dual_transport`
-/

open OrientedStratified
open scoped Manifold ContDiff

namespace DefectTQFT.SmoothedBordism

universe u

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} (u : SmoothedBordism W s t)
  (hu : u.toBordismTriangulation.IsFull) (Φ : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
  (hin : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 < δ →
    Φ (W.inCollar p) = W'.inCollar p)
  (hout : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < δ →
    Φ (W.outCollar p) = W'.outCollar p)
  (σ : Equiv.Perm (Fin u.toTriangulation.numVertices)) (hσ₁ : StrictMono fun v => σ (u.inVertex v))
  (hσ₂ : StrictMono fun v => σ (u.outVertex v))

/-- A triangulated bordism and its image under a diffeomorphism that preserves the orientation have
the same dual, if the vertices of each simplex keep their order. -/
theorem toHom_dual_transport (hΦ : W.orientation.Preserves W'.orientation Φ)
    (hσ : ∀ c ∈ u.toTriangulation.faces, StrictMonoOn σ c) {L : Fin (m + 2) → Type u}
    {A : DualLabels L} {F : (adjacencyLevel.{u} (m + 1)).Maps L}
    (hA : A.HasDualModels F) :
    ((u.transport hu Φ hin hout σ hσ₁ hσ₂).dual hA).toHom = (u.dual hA).toHom := by
  obtain ⟨δ, hδ, h1⟩ := hin
  obtain ⟨δ', hδ', h2⟩ := hout
  refine (u.isTransverseFamily.toHom_dual_eq hA _ _
    (u.transport hu Φ _ _ σ hσ₁ hσ₂).isTransverseFamily Φ.toHomeomorph
    (fun x _ => ⟨Φ.isLocalDiffeomorph x, hΦ x, ?_⟩) (lt_min hδ hδ')
    (fun p hp => h1 p (hp.trans_le (min_le_left _ _)))
    fun p hp => h2 p (hp.trans_le (min_le_right _ _))).symm
  obtain ⟨c, hc, h3⟩ := u.exists_largest_subset x
  refine keepsLargest_of_equiv (e := σ) ((hσ c hc).mono h3) (.of_forall fun y v => ?_)
  change u.coord (Φ.symm (Φ y)) (σ.symm (σ v)) = _
  rw [Φ.symm_apply_apply, σ.symm_apply_apply]

end DefectTQFT.SmoothedBordism
