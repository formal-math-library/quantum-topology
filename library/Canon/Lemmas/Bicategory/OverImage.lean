/-
Images of squares over 1-cells under a transformation of composites.
-/
import Canon.Lemmas.Bicategory.OverTransformation

/-!
# Images of squares over 1-cells

Let `F`, `F'`, `G`, `H` be homomorphisms of bicategories with a transformation from `F ≫ G` to
`H ≫ F'`. A square over a 1-cell `p` along `F` has an image under `G`, and pasted with the square of
the transformation at `p` this is a square over `H p` along `F'`. The images of two squares compose
to that of their composite.

* `CategoryTheory.Pseudofunctor.compOver_pasteNat`: composites of pasted squares.
* `CategoryTheory.Pseudofunctor.overCell_image_comp`: the image of a composite.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E]
  {D' : Type u₃} [Bicategory.{w₃, v₃} D'] {E' : Type u₄} [Bicategory.{w₄, v₄} E'] {F : D ⥤ᵖ E}
  {F' : D' ⥤ᵖ E'} {G : E ⥤ᵖ E'} {H : D ⥤ᵖ D'}

/-- A composite of squares pasted along their legs is pasted from composites. -/
theorem compOver_pasteNat {a₀ a₁ b₀ b₁ c₀ c₁ : E'} {X Y Z : D'} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ F'.obj X} {y₁ : b₀ ⟶ b₁}
    {y₂ : b₁ ⟶ F'.obj Y} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ F'.obj Z} {p : X ⟶ Y} {q : Y ⟶ Z}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ F'.map p) (τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁)
    (τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ F'.map q) : F'.compOver (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂) =
      pasteNat (sqVPaste σ₁ τ₁) (F'.compOver σ₂ τ₂) := by
  rw [compOver, ← pasteNat_sqVPaste, compOver]
  ext
  simp [pasteNat]

/-- The image of a composite lies over the composite of the images. -/
theorem overCell_image_comp (η : F.comp G ⟶ H.comp F') {z w x : E} {X Y Z : D} {e : z ⟶ F.obj X}
    {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z} {u : z ⟶ w} {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) :
    F'.OverCell (pasteNat (G.mapSquare (F.compOver n m)) (η.naturality (p ≫ q)))
      (F'.compOver (pasteNat (G.mapSquare n) (η.naturality p))
        (pasteNat (G.mapSquare m) (η.naturality q))) (G.mapComp u v).hom (H.mapComp p q).hom := by
  have h : LegsComm (sqVPaste (G.mapSquare n) (G.mapSquare m)) (G.mapSquare (F.compOver n m))
      (G.mapComp u v).inv ((F.comp G).mapComp p q).inv := by
    have e := (G.mapSquare_sqVPaste n m).comp
      (G.mapSquare_legsComm (OverCell.compOver_legsComm (F := F) n m))
    rw [PrelaxFunctor.map₂_id, Category.comp_id] at e
    exact e
  exact (congrArg (fun N => _ ≫ Iso.hom N) (compOver_pasteNat _ _ _ _)).trans
    (LegsComm.pasteNat (h.inv (G.mapComp u v).symm ((F.comp G).mapComp p q).symm)
      (overCell_naturality_comp η p q))

end CategoryTheory.Pseudofunctor
