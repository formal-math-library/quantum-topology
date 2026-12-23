import Canon.Lemmas.Checks.FunctorSpace.Complete

/-!
# The n-uple simplicial space of diagrams is complete

The coherent maps out of any n-uple simplicial space into a complete n-fold Segal space form a
complete n-fold Segal space.

## Main results

* `Checks.FunctorSpace.isCompleteNFoldSegal_diagrams`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat

universe u

namespace Checks.FunctorSpace

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} n}

/-- **Diagrams of any shape in a complete n-fold Segal space form a complete n-fold Segal space.**
-/
theorem isCompleteNFoldSegal_diagrams (hY : IsCompleteNFoldSegal Y)
    (S : NUpleSimplicialSpace.{u} n) : IsCompleteNFoldSegal (coherentHom (𝟭 _) S Y) := by
  let p : Discrete PUnit.{1} × (Fin n → SimplexCategory)ᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ :=
    CategoryTheory.Prod.snd _ _
  let s : (Fin n → SimplexCategory)ᵒᵖ ⥤ Discrete PUnit.{1} × (Fin n → SimplexCategory)ᵒᵖ :=
    CategoryTheory.Prod.sectR ⟨⟨⟩⟩ _
  have hG : ∀ d, SSet.KanComplex ((p ⋙ Y).obj d) := fun d => hY.2.1 d.2.unop
  have h := isCompleteNFoldSegal_coherentHom p hG
    (fun i F => isCompleteSegalSpace_directionSpace hG i
      (fun _ l => isCompleteSegalSpace_slice hY i l) F) (p ⋙ S)
  let e : coherentHom p (p ⋙ S) (p ⋙ Y) ≅ coherentHom (𝟭 _) S Y := NatIso.ofComponents (fun k =>
    { hom := coherentNat.reindex s
        ((p ⋙ S) ⊗ (p ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) (p ⋙ Y)
      inv := coherentNat.reindex p (S ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) Y
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl
  exact h.of_iso e

end Checks.FunctorSpace
