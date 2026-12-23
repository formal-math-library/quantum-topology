import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Slabs carrying the unit of an adjunction

A slab over three composable edges, a square onto the triangle on the vertices `0`, `1`, `3`,
carries a unit when it is covered by a square of the pinned space whose cell of triangles has
first side
invertible and whose last side, read on the composite of the last two edges, is the unit of an
adjunction between them after an invertible cell to an identity.  Maps of bisimplicial spaces keep
such slabs, as pseudofunctors keep adjunctions.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.IsUnitSlab`, with `IsUnitSlab.map`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The slab `U` onto the triangle of `z` on the vertices `0`, `1`, `3` carries the unit of an
adjunction between the last two edges of `z`, its first side being invertible. -/
def IsUnitSlab (U : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌) (z : levelPoint Y 3) : Prop :=
  ∃ (L : levelPoint (pinned Y) 3) (P : levelPoint (pinned Y) 2)
    (k : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (triangleOf (pinned Y) P 0 1 2)
      (triangleOf (pinned Y) L 0 1 3))
    (a b : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ a)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge)
    (i₂₃ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 2 3) g.edge)
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 1 2) (idArr a).edge)
    (adj : Bicategory.Adjunction f g),
    mapPoint (pinnedι Y) L = z ∧ (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
      HoPoint.arrow w = HoArrow.ofEdge k ∧ IsIso i₁₂ ∧ IsIso i₂₃ ∧ IsIso φ ∧
      IsIso ((isMarked_pinned hrows hcols).isPinned.face _
        (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) w) ∧
      (isMarked_pinned hrows hcols).isPinned.face _
          (IsPinned.levelMap_δ_zero P (by decide) (by decide))
          (IsPinned.levelMap_δ_zero L (by decide) (by decide)) w ≫
        bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃ =
        φ ≫ adj.unit

variable {hrows hcols}

/-- The image of a pinned simplex covers the image. -/
theorem mapPoint_pinnedMap (φ : Y ⟶ Y') {n : ℕ} (L : levelPoint (pinned Y) n) :
    mapPoint (pinnedι Y') (mapPoint (pinnedMap φ) L) = mapPoint φ (mapPoint (pinnedι Y) L) :=
  congrArg (fun k => ((k.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) L) (pinnedMap_comp_pinnedι φ)

/-- Maps of bisimplicial spaces keep slabs carrying units. -/
theorem IsUnitSlab.map {U : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 3}
    (hU : IsUnitSlab hrows hcols U z) (φ : Y ⟶ Y') (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
    (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)) :
    IsUnitSlab hrows' hcols' (((φ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U) (mapPoint φ z) := by
  obtain ⟨L, P, k, w, a, b, f, g, i₁₂, i₂₃, ψ, adj, rfl, rfl, hw, hi, hj, hψ, hA, hη⟩ := hU
  let h := isMarked_pinned hrows hcols
  let h' := isMarked_pinned hrows' hcols'
  let F : MarkMap h h' := pinnedMarkMap φ hrows hcols hrows' hcols'
  let w' := h.isPinned.mapCell h'.isPinned F.space
    (IsPinned.mapPoint_triangleOf F.space P 0 1 2) (IsPinned.mapPoint_triangleOf F.space L 0 1 3) w
  have := F.isIso_toArr i₁₂
  have := F.isIso_toArr i₂₃
  have := F.isIso_toArr ψ
  have face : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j i' j' : _} (h₁ : levelMap θ (triangleOf (pinned Y) P 0 1 2) =
      edgeOf (pinned Y) P i j) (h₂ : levelMap θ (triangleOf (pinned Y) L 0 1 3) =
      edgeOf (pinned Y) L i' j') (h₁' : levelMap θ (triangleOf (pinned Y') _ 0 1 2) =
      edgeOf (pinned Y') _ i j) (h₂' : levelMap θ (triangleOf (pinned Y') _ 0 1 3) =
      edgeOf (pinned Y') _ i' j'),
      h'.isPinned.face θ h₁' h₂' w' = imageCell h.isPinned h'.isPinned F.space
        (h.isPinned.face θ h₁ h₂ w) :=
    fun θ _ _ _ _ h₁ h₂ _ _ => (h.isPinned.mapCell_face h'.isPinned F.space _ _ _ _ _ _ _ w).symm
  refine ⟨mapPoint F.space L, mapPoint F.space P,
    (((F.space.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k), w', F.obj a, F.obj b, F.mapHom f,
        F.mapHom g,
    F.toArr i₁₂, F.toArr i₂₃, F.toArr ψ ≫ F.idCell a, F.pseudofunctor.mapAdjunction adj,
    mapPoint_pinnedMap φ L, ?_, ?_, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact congrArg (fun t => ((t.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)
      (pinnedMap_comp_pinnedι φ)
  · refine (h.isPinned.arrow_mapCell h'.isPinned F.space w).trans ?_
    rw [hw, HoArrow.map_ofEdge]
  · rw [face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3)]
    exact h.isPinned.isIso_mapCell h'.isPinned F.space _
  · rw [face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
      (IsPinned.levelMap_δ_zero L (by decide) (by decide))]
    have e : imageCell h.isPinned h'.isPinned F.space (h.isPinned.face _
        (IsPinned.levelMap_δ_zero P (by decide) (by decide))
        (IsPinned.levelMap_δ_zero L (by decide) (by decide)) w) ≫
          F.toArr (bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide)
            i₁₂ i₂₃) = F.toArr ψ ≫ F.cell (f := idArr a) (g := compArr f g) adj.unit :=
      (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans
        ((congrArg F.toArr hη).trans (F.toArr_comp ψ _))
    rw [← F.toArr_bracket, ← Category.assoc, e, Category.assoc, Category.assoc]
    refine congrArg (F.toArr ψ ≫ ·) ?_
    rw [Pseudofunctor.mapAdjunction]
    exact (IsIso.hom_inv_id_assoc (F.idCell a) _).symm

end CobordismLow.DimensionTwo.DualPart
