/-
The smooth product structure and the compression of a spine handlebody.
-/
import Canon.DGGPR.Proofs.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.SpineHandlebody
import Canon.Homfly.GraphBasis.Proofs.Spine.Compression
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface

/-!
# The complement of the spine of a handlebody

The homeomorphism in the definition of a spine handlebody gives a diffeomorphism, equal to the
inverse of the collar near the boundary, and so the handlebody compresses into every
neighbourhood of its spine.

## Main results

* `SkeinStructure.GraphBasis.IsSpine.exists_smoothProduct`.
* `SkeinStructure.GraphBasis.IsSpine.exists_compression`.
-/

open Set Function Manifold Topology CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}

/-- The boundary of a filling is the outgoing end. -/
theorem boundary_filling : (𝓡∂ 3).boundary M.toBordismB.carrier =
    M.toBordismB.outCollar '' {q | halfLineCoord q.1 = 0} := by
  refine M.toBordismB.boundary_eq.trans (union_eq_right.2 ?_)
  rintro _ ⟨q, -, rfl⟩
  exact isEmptyElim q.2

/-- **The smooth product.** The interior of a spine handlebody off the spine is diffeomorphic to
`(0, 1) × (Σ ∖ P)` by a map that is the inverse of the collar near the boundary. -/
theorem IsSpine.exists_smoothProduct (hM : M.graph.IsSpine) :
    ∃ (s : ℝ) (Φ : openCompl (M.graph.isClosed_support) ≃ₘ⟮𝓡∂ 3, 𝓘(ℝ).prod (𝓡 2)⟯
        openProduct (S.finite_marks.image MarkedPoint.pt).isClosed),
      0 < s ∧ s < 1 ∧
      (∀ q, halfLineCoord q.1 ≤ s → (M.toBordismB.outCollar q ∈ M.graph.support ↔
        q.2 ∈ MarkedPoint.pt '' S.marks)) ∧
      ∀ y x, y.1.1 ≤ s → x.1 = M.toBordismB.outCollar (halfLineMk y.1.1, y.1.2) → Φ x = y := by
  obtain ⟨ε, hε, hst⟩ := M.graph.exists_isStraightBelow_outCollar
  obtain ⟨h, h0⟩ := IsSpine.exists_homeomorph hM
  obtain ⟨s, Φ, hs0, hs1, hsε, hΦ⟩ := exists_diffeomorph_product
    (B := S.surface.carrier) (c := M.toBordismB.outCollar)
    M.toBordismB.isLocalDiffeomorph_outCollar M.toBordismB.injective_outCollar boundary_filling
    M.graph.isClosed_support (S.finite_marks.image MarkedPoint.pt).isClosed hε hst.1 h
    fun x p hx => h0 x p hx
  exact ⟨s, Φ, hs0, hs1, fun q hq => hst.1 q (hq.trans_lt hsε), hΦ⟩

/-- **Compression.** A set of a spine handlebody which near the boundary lies over the marked
points is carried into every neighbourhood of the spine by an orientation preserving
diffeomorphism which moves only a compact set of interior points off the spine. -/
theorem IsSpine.exists_compression (hM : M.graph.IsSpine)
    {U : Set M.toBordismB.carrier} (hU : IsOpen U) (hGU : M.graph.support ⊆ U)
    {L : Set M.toBordismB.carrier} {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ q, halfLineCoord q.1 < ε → M.toBordismB.outCollar q ∈ L →
      q.2 ∈ MarkedPoint.pt '' S.marks) :
    ∃ (ψ : M.toBordismB.carrier ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M.toBordismB.carrier)
      (K : Set M.toBordismB.carrier), IsCompact K ∧
      K ⊆ (𝓡∂ 3).interior M.toBordismB.carrier \ M.graph.support ∧ (∀ x ∉ K, ψ x = x) ∧
      M.toBordismB.orientation.Preserves M.toBordismB.orientation ψ ∧ ψ '' L ⊆ U := by
  obtain ⟨s, Φ, hs0, hs1, hband, hΦ⟩ := IsSpine.exists_smoothProduct hM
  exact exists_compression_of_diffeomorph M.toBordismB.orientation
    M.toBordismB.isLocalDiffeomorph_outCollar M.toBordismB.injective_outCollar boundary_filling
    M.graph.isClosed_support (S.finite_marks.image MarkedPoint.pt).isClosed hs0 hs1 hband Φ hΦ
    hU hGU hε hL

end SkeinStructure.GraphBasis

end
