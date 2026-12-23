/-
The counit of a counit square in a frame of its long edge.
-/
import Canon.CobordismGeneral.Values.Proofs.Hom.CounitPins

/-!
# Counit squares in frames

Let a square carry a counit over a triangle and let invertible cells carry the short edges of
another pinned triangle to those of pins of this one. If the second short edge has a right
adjoint, the square moved back along the pasting of the two cells is, on names of the short edges,
the counit of an adjunction between them, whatever the pins of the square.

## Main results

* `FusionFieldTheory.Extension.exists_adjunction_of_framedCounit`: **the framed counit.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **The framed counit.** -/
theorem exists_adjunction_of_framedCounit
    (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2} (hU : IsCounitSquare hrows hcols U z)
    {L L' : levelPoint (pinned Y) 2} (hL' : mapPoint (pinnedι Y) L' = z)
    {Q : levelPoint (pinned Y) 1} {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι Y) k = U)
    (w₀ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1)
      (edgeOf (pinned Y) L' 0 1)) [IsIso w₀]
    (w₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2)
      (edgeOf (pinned Y) L' 1 2)) [IsIso w₁]
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L' 0 2)
      (edgeOf (pinned Y) Q 0 1)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {g : a ⟶ b} {f : b ⟶ a}
    {r' : a ⟶ b} (adj : f ⊣ r')
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge) [IsIso α]
    (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge) [IsIso β]
    (ψ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) Q 0 1) (idArr a).edge)
    [IsIso ψ] :
    ∃ adj' : f ⊣ g,
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) α β ≫
          adj'.counit =
        paste (isMarked_pinned hrows hcols).isPinned (i := 0) (j := 1) (k := 2) (i' := 0)
          (j' := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide) w₀ w₁ ≫ w ≫ ψ := by
  let B := bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) α β
  have : IsIso B := isIso_bracket _ _
  let P := paste (isMarked_pinned hrows hcols).isPinned (i := 0) (j := 1) (k := 2) (i' := 0)
    (j' := 1) (k' := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) w₀ w₁
  let ε : g ≫ f ⟶ 𝟙 a := (inv B ≫ P ≫ w ≫ ψ :)
  have hP : P ≫ bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (inv w₀ ≫ α) (inv w₁ ≫ β) = B :=
    (paste_bracket _ _ _ _).trans (by simp [B])
  have hε : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (inv w₀ ≫ α) (inv w₁ ≫ β) ≫ ε = w ≫ ψ := by
    have : IsIso P := isIso_paste _
    rw [← cancel_epi P, ← Category.assoc, hP]
    exact IsIso.hom_inv_id_assoc B _
  obtain ⟨θ, hθ : θ ▷ f ≫ adj.counit = ε⟩ := (bijective_whiskerRight_comp_counit adj g).2 ε
  have H := fun g' ↦ hU.bijective_whiskerRight_comp hY hL' hk hw (g := g) (f := f)
    (α := inv w₀ ≫ α) inferInstance (β := inv w₁ ≫ β) inferInstance (ψ := ψ) inferInstance
    (ε := ε) hε g'
  obtain ⟨χ, hχ : χ ▷ f ≫ ε = adj.counit⟩ := (H r').2 adj.counit
  have hA := bijective_whiskerRight_comp_counit adj
  have : IsIso θ := ⟨χ, (H g).1 (by simp [hθ, hχ]), (hA r').1 (by simp [hθ, hχ])⟩
  exact ⟨adj.ofIsoRight (asIso θ).symm, (congrArg (B ≫ ·) hθ).trans (IsIso.hom_inv_id_assoc B _)⟩

end FusionFieldTheory.Extension
