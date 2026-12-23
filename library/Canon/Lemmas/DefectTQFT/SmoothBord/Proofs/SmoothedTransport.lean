import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTransport

/-!
# Smoothed coordinates of transported triangulations

A triangulation with full ends is carried along a diffeomorphism of bordisms and renumbered. So are
its smoothed coordinates, when the collars correspond near the ends.

## Main result

* `DefectTQFT.FullEndsTriangulation.isSmoothed_transport`
-/

open scoped Manifold ContDiff

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {X Y X' Y' : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {W' : BordismB X' Y'} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₁' : OrderedTriangulation X'} {τ₂' : OrderedTriangulation Y'} {ε : ℝ}
  {l₁ : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ}
  {l₂ : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ}

/-- Smoothed coordinates are transported with the triangulation. -/
theorem isSmoothed_transport {A : FullEndsTriangulation W τ₁.toTriangulation τ₂.toTriangulation}
    {l : W.carrier → Fin A.T.numVertices → ℝ} (hl : A.toBordismTriangulation.IsSmoothed ε l₁ l₂ l)
    (h : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier) {φ₁ : X'.carrier → X.carrier}
    {φ₂ : Y'.carrier → Y.carrier} (e₁ : EndIso τ₁'.toTriangulation τ₁.toTriangulation φ₁)
    (e₂ : EndIso τ₂'.toTriangulation τ₂.toTriangulation φ₂)
    (hin : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × X'.carrier, p.1.1 0 < δ →
      h (W.inCollar (p.1, φ₁ p.2)) = W'.inCollar p)
    (hout : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × Y'.carrier, p.1.1 0 < δ →
      h (W.outCollar (p.1, φ₂ p.2)) = W'.outCollar p)
    (hin' : ∀ x, h (W.inEnd (φ₁ x)) = W'.inEnd x) (hout' : ∀ x, h (W.outEnd (φ₂ x)) = W'.outEnd x)
    {n : ℕ} (σ : Fin A.T.numVertices ≃ Fin n) (hσ₁ : StrictMono fun v => σ (A.ι₀ (e₁.e v)))
    (hσ₂ : StrictMono fun v => σ (A.ι₁ (e₂.e v))) :
    (A.transport h e₁ e₂ hin' hout' σ hσ₁ hσ₂).toBordismTriangulation.IsSmoothed ε
      (fun x => l₁ (φ₁ x) ∘ e₁.e) (fun x => l₂ (φ₂ x) ∘ e₂.e) fun x => l (h.symm x) ∘ σ.symm := by
  refine hl.comap (t' := (A.transport h e₁ e₂ hin' hout' σ hσ₁ hσ₂).toBordismTriangulation)
    h.symm.contMDiff (σ := σ)
    (fun y v => congrArg (coordinates A.T (h.symm y)) (σ.symm_apply_apply v)) (fun v => rfl)
    (fun v => rfl) ?_ ?_
  · obtain ⟨δ, hδ, hin⟩ := hin
    exact ⟨δ, hδ, fun p hp => (congrArg h.symm (hin p hp)).symm.trans (h.symm_apply_apply _)⟩
  · obtain ⟨δ, hδ, hout⟩ := hout
    exact ⟨δ, hδ, fun p hp => (congrArg h.symm (hout p hp)).symm.trans (h.symm_apply_apply _)⟩

end DefectTQFT.FullEndsTriangulation
