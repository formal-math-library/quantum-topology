import Canon.DefectTQFT.Orbifold.Proofs.Family.Gluing
import Canon.DefectTQFT.Orbifold.Proofs.Family.Coherence

/-!
# Operations on triangulated bordisms with full ends

Triangulated bordisms with full ends glue along a common triangulated end to one with full ends
and with the signs of the parts.

## Main results

* `DefectTQFT.BordismTriangulation.exists_glue`
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.BordismTriangulation

variable {m : ℕ} {X Y Z : BordismB.ClosedOrientedManifold m} {W₁ : BordismB X Y}
  {W₂ : BordismB Y Z} {W : BordismB X Z} {j₁ : W₁.carrier → W.carrier}
  {j₂ : W₂.carrier → W.carrier} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₃ : OrderedTriangulation Z}

/-- Triangulated bordisms with full ends glue along their common end to a triangulation of a
gluing, with full ends and the signs of the pieces. -/
theorem exists_glue (hG : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
    (h₁ : t₁.IsFull) (h₂ : t₂.IsFull) :
    ∃ (t : BordismTriangulation W τ₁ τ₃)
      (g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
      (g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices),
      t.IsFull ∧
      TriangulationB.IsAmalgam t.toTriangulation j₁ j₂ t₁.outVertex t₂.inVertex g₁ g₂ ∧
      t.inVertex = g₁ ∘ t₁.inVertex ∧ t.outVertex = g₂ ∘ t₂.outVertex ∧
      (∀ (s : t₁.toTriangulation.Simplex (m + 1)) (s' : t.toTriangulation.Simplex (m + 1)),
        s'.1 = s.1.image g₁ → t.sign s' = t₁.sign s) ∧
      ∀ (s : t₂.toTriangulation.Simplex (m + 1)) (s' : t.toTriangulation.Simplex (m + 1)),
        s'.1 = s.1.image g₂ → t.sign s' = t₂.sign s := by
  obtain ⟨C, g₁, g₂, hA, hι₀, hι₁⟩ :=
    FullEndsTriangulation.exists_gluing hG h₁.toFullEnds h₂.toFullEnds
  exact ⟨C.toBordismTriangulation, g₁, g₂, C.isFull_toBordismTriangulation, hA, hι₀, hι₁,
    fun _ _ hs => FullEndsTriangulation.sign_left (A := h₁.toFullEnds) (B := h₂.toFullEnds) hG
      C.isOfClass hA t₁.isFundamentalCycle C.isFundamentalCycle_sign hs,
    fun _ _ hs => FullEndsTriangulation.sign_right (A := h₁.toFullEnds) (B := h₂.toFullEnds) hG
      C.isOfClass hA t₂.isFundamentalCycle C.isFundamentalCycle_sign hs⟩

variable {X' Y' : BordismB.ClosedOrientedManifold m} {W₁' : BordismB X' Y'}
  {τ₁' : OrderedTriangulation X'} {τ₂' : OrderedTriangulation Y'}

end DefectTQFT.BordismTriangulation

end
