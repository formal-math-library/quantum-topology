/-
Embedded ribbon graphs and drawn ribbon graphs in a bordism between decorated surfaces.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reads

/-!
# Ribbon graphs in a bordism, embedded or drawn

A ribbon graph in a bordism between two decorated surfaces can be given as an embedded one, by
smooth bands and coupons in the 3-manifold, or by a drawing in the cube and an embedding of a
neighbourhood of the drawing.  The two forms have the same graphs.

## Main results

* `CGP.CobordismGraph.exists_isFollowedBy`: every embedded graph is drawn, and every drawn graph is
  embedded.
-/

noncomputable section

open scoped Manifold ContDiff

namespace CGP.CobordismGraph

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}

/-- **Embedded ribbon graphs are the drawn ones.**  Up to a diffeomorphism of decorated cobordisms,
each ribbon graph embedded in a bordism between the two surfaces, with its free ends at the marked
points, is the graph of a drawing; and the graph of each drawing is an embedded one.  The bands lie
along the ribbons of the drawing on the side of the drawn normals, and the coupons are the drawn
ones. -/
theorem exists_isFollowedBy :
    (∀ W : Canon.DecoratedCobordism S.toOther S'.toOther,
      ∃ W' : Canon.DecoratedCobordism S.toOther S'.toOther, W.IsDiffeomorphic W' ∧
        ∃ (B : BordismB S.surface S'.surface) (T : @CobordismGraph r _ S S' B)
          (J : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W'.Carrier),
          T.IsFollowedBy W'.graph J) ∧
      ∀ M : DecoratedCobordism S S',
        ∃ J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ M.toOther.Carrier,
          M.graph.IsFollowedBy M.toOther.graph J := by
  refine ⟨fun W => ?_, fun M => ⟨_, M.isReading_toOther.toIsFollowedBy⟩⟩
  obtain ⟨W', M, J, h, hR⟩ := CGP.exists_isReading W
  exact ⟨W', h, M.toBordismB, M.graph, J, hR.toIsFollowedBy⟩

end CGP.CobordismGraph

end
