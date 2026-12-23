/-
Triangulated bordisms with smoothed coordinates, carried along diffeomorphisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothedTransport
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation

/-!
# Transported triangulations with smoothed coordinates

A triangulation with full ends and smoothed coordinates is carried along a diffeomorphism of
bordisms that respects the collars, and its vertices may be renumbered.

## Main definition

* `DefectTQFT.SmoothedBordism.transport`: the triangulation carried along.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}

/-- A triangulation with full ends and smoothed coordinates, carried along a diffeomorphism and
renumbered by `σ`. -/
def transport (u : SmoothedBordism W s t) (hu : u.toBordismTriangulation.IsFull)
    (Φ : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hin : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 < δ →
      Φ (W.inCollar p) = W'.inCollar p)
    (hout : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < δ →
      Φ (W.outCollar p) = W'.outCollar p)
    (σ : Equiv.Perm (Fin u.toTriangulation.numVertices))
    (hσ₁ : StrictMono fun v => σ (u.inVertex v)) (hσ₂ : StrictMono fun v => σ (u.outVertex v)) :
    SmoothedBordism W' s t where
  toBordismTriangulation := (hu.toFullEnds.transport Φ (EndIso.refl _ fun _ => rfl)
    (EndIso.refl _ fun _ => rfl) (fun x => hin.choose_spec.2 _ (by
      simpa [Manifold.halfLineMk] using hin.choose_spec.1)) (fun x => hout.choose_spec.2 _ (by
      simpa [Manifold.halfLineMk] using hout.choose_spec.1)) σ hσ₁ hσ₂).toBordismTriangulation
  coord x := u.coord (Φ.symm x) ∘ σ.symm
  isSmoothed := hu.toFullEnds.isSmoothed_transport (l := u.coord)
    ⟨u.isSmoothed.toIsSmoothed, u.isSmoothed.exists_inCollar, u.isSmoothed.exists_outCollar⟩ Φ _ _
    hin hout _ _ σ hσ₁ hσ₂

variable (u : SmoothedBordism W s t) (hu : u.toBordismTriangulation.IsFull)
  (Φ : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
  (hin : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 < δ →
    Φ (W.inCollar p) = W'.inCollar p)
  (hout : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < δ →
    Φ (W.outCollar p) = W'.outCollar p)
  (σ : Equiv.Perm (Fin u.toTriangulation.numVertices)) (hσ₁ : StrictMono fun v => σ (u.inVertex v))
  (hσ₂ : StrictMono fun v => σ (u.outVertex v))

/-- The transported triangulation has full ends. -/
theorem isFull_transport : (u.transport hu Φ hin hout σ hσ₁ hσ₂).toBordismTriangulation.IsFull :=
  FullEndsTriangulation.isFull_toBordismTriangulation _

/-- The simplices of the transported triangulation. -/
theorem mem_faces_transport {c : Finset (Fin u.toTriangulation.numVertices)} :
    c.image σ ∈ (u.transport hu Φ hin hout σ hσ₁ hσ₂).toTriangulation.faces ↔
      c ∈ u.toTriangulation.faces :=
  mem_reindex_faces u.toTriangulation σ

end DefectTQFT.SmoothedBordism

end
