/-
Triangulated bordisms along diffeomorphisms.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Triangulation.ClassMap
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# Triangulated bordisms along diffeomorphisms

An orientation preserving diffeomorphism that respects the collars at height zero carries a
triangulated bordism to a triangulated bordism.

* `DefectTQFT.BordismTriangulation.transport`: the bordism that is carried over.
-/

open Finset
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y}

/-- A triangulated bordism carried along an orientation preserving diffeomorphism that respects
the collars at height zero. -/
def BordismTriangulation.transport {W W' : BordismB X Y} (t : BordismTriangulation W τ₁ τ₂)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 = 0 →
      ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 = 0 →
      ψ (W.outCollar p) = W'.outCollar p) :
    BordismTriangulation W' τ₁ τ₂ where
  toTriangulation := t.toTriangulation.mapHomeomorph ψ.toHomeomorph
  isOfClass := ⟨le_rfl, fun s hs => by
    have := t.isOfClass.exists_extension_image
      (T' := t.toTriangulation.mapHomeomorph ψ.toHomeomorph) ψ.isLocalDiffeomorph (by simp)
      Function.injective_id (fun y y' hy =>
        congrArg ψ (congrArg t.toTriangulation.toHomeomorph (Subtype.ext (funext hy)))) hs
    simpa using this⟩
  sign := t.sign
  isFundamentalCycle := by
    have e : (t.toTriangulation.mapHomeomorph ψ.toHomeomorph).signedChain t.sign =
        AlgebraicTopology.singularChainPush (m + 1) ⟨ψ, ψ.continuous⟩
          (t.toTriangulation.signedChain t.sign) := by
      rw [TriangulationB.signedChain, TriangulationB.signedChain, map_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [AlgebraicTopology.singularChainPush_single]
      rfl
    rw [e]
    exact t.isFundamentalCycle.push_diffeomorph ψ hψ
  inVertex := t.inVertex
  outVertex := t.outVertex
  strictMono_inVertex := t.strictMono_inVertex
  strictMono_outVertex := t.strictMono_outVertex
  inVertex_mem := t.inVertex_mem
  outVertex_mem := t.outVertex_mem
  inVertex_apply y y' s hs hy :=
    (congrArg ψ (t.inVertex_apply y y' s hs hy)).trans (hin (s, _) hs)
  outVertex_apply y y' s hs hy :=
    (congrArg ψ (t.outVertex_apply y y' s hs hy)).trans (hout (s, _) hs)

end DefectTQFT

end
