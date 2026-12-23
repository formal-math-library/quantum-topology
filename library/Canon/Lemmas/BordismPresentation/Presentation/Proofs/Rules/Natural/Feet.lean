/-
Where a translation sends the components of the feet of a handle of index one.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Components
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation

/-!
# Translations and the components of feet

A translation of handles of index one sends feet in two components to points in the two
components of the feet of the other handle, so it carries handles which join two components to
handles which join two components.

## Main results

* `BordismPresentation.Surgery.Piece.IsTranslate.exists_feet_image`: the images of the feet.
-/

open scoped Manifold ContDiff
open Set CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation

variable {L M L' M' : ClosedOrientedManifold 2}

/-- Both feet of a handle are linked to the belt. -/
theorem Handle.IsBeltAt.linked {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    {γ : C(Circle, M.carrier)} (hW : IsBeltAt W d γ) {x : L ⟶ M} (hx : x = Hom.mk W) (i : Bool) :
    Surgery.Linked x (d i 0) (γ 1) := by
  obtain ⟨e, h, H, hγ⟩ := hW.exists_pieces
  refine ⟨W, hx, ?_⟩
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have h1 : h (endPoint i, ⟨0, by simp⟩) ∈ connectedComponent (W.outEnd (γ 1)) :=
    (isPreconnected_range H.continuous).subset_connectedComponent ⟨_, (hγ 1).symm⟩ ⟨_, rfl⟩
  rw [connectedComponent_eq h1, H.apply_end]
  exact H.cylinder.inEnd_mem_connectedComponent (d i 0, 1)

namespace Surgery.Piece.IsTranslate

variable {x : L ⟶ M} {x' : L' ⟶ M'} {γ : C(Circle, M.carrier)} {γ' : C(Circle, M'.carrier)}
  {hp : IsBelt x γ} {hq : IsBelt x' γ'}
  {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
  {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
  {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {W' : BordismB L' M'} {d' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier}

/-- **The images of feet in two components** lie in the components of the feet of the other
handle. -/
theorem exists_feet_image (hxW : x = Hom.mk W) (hW : IsBeltAt W d γ) (hxW' : x' = Hom.mk W')
    (hW' : IsBeltAt W' d' γ') (h : (Piece.one γ hp).IsTranslate f hf g hg (Piece.one γ' hq))
    (hd : d true 0 ∉ connectedComponent (d false 0)) :
    ∃ j, d' j 0 ∈ connectedComponent (f (d false 0)) ∧
      d' (!j) 0 ∈ connectedComponent (f (d true 0)) := by
  obtain ⟨e', h', H', -⟩ := hW'.exists_pieces
  have hne : f (d true 0) ∉ connectedComponent (f (d false 0)) := fun hh =>
    hd ((apply_mem_connectedComponent f.toHomeomorph).1 hh)
  have h₁ := ((hW.linked hxW false).translate h.comm).mem_rep hxW'
  have h₂ := ((hW.linked hxW true).translate h.comm).mem_rep hxW'
  rw [connectedComponent_eq h₁] at h₂
  obtain ⟨i, hi⟩ := H'.connectedComponent_inEnd h₂ hne
  obtain ⟨j, hj⟩ := H'.connectedComponent_inEnd (mem_connectedComponent_symm h₂)
    fun hm => hne (mem_connectedComponent_symm hm)
  refine ⟨i, hi, ?_⟩
  obtain rfl | rfl : j = i ∨ j = !i := by cases i <;> cases j <;> simp
  · exact absurd (connectedComponent_eq hi ▸ connectedComponent_eq hj ▸ mem_connectedComponent :
      f (d true 0) ∈ connectedComponent (f (d false 0))) hne
  · exact hj

/-- A handle with feet in two components is not translated to one with feet in one. -/
theorem false_of_feet_apart (hxW : x = Hom.mk W) (hW : IsBeltAt W d γ) (hxW' : x' = Hom.mk W')
    (hW' : IsBeltAt W' d' γ') (h : (Piece.one γ hp).IsTranslate f hf g hg (Piece.one γ' hq))
    (hd : d true 0 ∉ connectedComponent (d false 0))
    (hd' : ∀ i, d' (!i) 0 ∈ connectedComponent (d' i 0)) : False := by
  obtain ⟨j, hj, hj'⟩ := h.exists_feet_image hxW hW hxW' hW' hd
  refine hd ((apply_mem_connectedComponent f.toHomeomorph).1 ?_)
  show f (d true 0) ∈ connectedComponent (f (d false 0))
  rw [connectedComponent_eq hj, connectedComponent_eq (hd' j), ← connectedComponent_eq hj']
  exact mem_connectedComponent

end Surgery.Piece.IsTranslate

end BordismPresentation
