/-
Two lax triangles under one object, read in the homotopy bicategory.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory

/-!
# Staircases of lax triangles

A 2-simplex of the lax coslice at a mark consists of a tetrahedron on `a, x₀, x₁, x₂`, of a cell
from its face on `a, x₁, x₂` to a second triangle which keeps the last short side, and of a cell
out of the long side of that triangle. Its three sides are lax triangles under `a`, and the long
one is the pasting of the two short ones.

## Main results

* `FusionFieldTheory.CircleValue.bracket_comp_staircase`: the long side is the pasting.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h}
  {F₀ : a ⟶ b} {g : b ⟶ c} {g' : c ⟶ d} {F₁ : a ⟶ c} {F₂ : a ⟶ d}
  {ω : levelPoint W 3} {θ : levelPoint W 2}

/-- **The long side of a staircase is the pasting of the short ones.** The first lax triangle is
`α`, the second `β`; `w` is the cell of triangles between them and `v` the cell out of the long
side of the lower triangle. -/
theorem bracket_comp_staircase
    (c₀ : h.isPinned.Cell (edgeOf W ω 0 1) F₀.edge) (cg : h.isPinned.Cell (edgeOf W ω 1 2) g.edge)
    (cg' : h.isPinned.Cell (edgeOf W ω 2 3) g'.edge)
    (d₁ : h.isPinned.Cell (edgeOf W θ 0 1) F₁.edge)
    (dg' : h.isPinned.Cell (edgeOf W θ 1 2) g'.edge)
    (w₁ : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W θ 0 1))
    (w₂ : h.isPinned.Cell (edgeOf W ω 2 3) (edgeOf W θ 1 2)) (hw₂ : w₂ ≫ dg' = cg')
    (v : h.isPinned.Cell (edgeOf W θ 0 2) F₂.edge)
    (α : F₀ ≫ g ⟶ F₁) (hα : bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ cg ≫ α =
      w₁ ≫ d₁)
    (β : F₁ ≫ g' ⟶ F₂)
    (hβ : bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) d₁ dg' ≫ β = v) :
    bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀
        (bracket (i := 1) (j := 2) (k := 3) (f := g) (g := g') (by decide) (by decide) cg cg') ≫
        ((α_ F₀ g g').inv ≫ α ▷ g' ≫ β) =
      paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) w₁ w₂ ≫ v := by
  rw [← hβ, ← Category.assoc (paste _ _ _ _ _ _ _), paste_bracket, hw₂, ← hα,
    ← bracket_bracket_associator (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2)
      (by decide : (2 : Fin 4) ≤ 3)]
  change (_ ≫ (assocIso F₀ g g').hom) ≫ (assocIso F₀ g g').inv ≫ horCell α (𝟙 g'.point) ≫ β = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, bracket_horCell, Category.comp_id]

end FusionFieldTheory.CircleValue
