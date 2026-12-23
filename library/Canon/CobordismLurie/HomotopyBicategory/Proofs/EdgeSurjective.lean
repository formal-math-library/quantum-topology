import Canon.CobordismLurie.HomotopyBicategory.Proofs.EdgeImage
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FirstHoCatPoint

/-!
# Every 1-morphism of a fold Segal space underlies one of its homotopy 2-category

Every point of the level of 1-morphisms underlies a 1-morphism of the homotopy 2-category: its
source and target are objects, and it is an arrow between them with constant paths.

## Main results

* `CobordismLurie.HomotopyBicategory.exists_edge_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace CobordismLurie.HomotopyBicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Every point of the level of 1-morphisms underlies a 1-morphism of the homotopy
2-category. -/
theorem exists_edge_eq (hX : IsNFoldSegal X) (x : ((X.cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ∃ (a b : HomotopyBicategory X hX) (f : a ⟶ b), edge f = x := by
  let e : (X.zeroSlice _⦋1⦌) _⦋0⦌ := (cellsPointIso X ⦋1⦌).hom.app (op ⦋0⦌) x
  obtain ⟨a, ha⟩ := (bijective_objZero X).2 (edgeSource X.zeroSlice e)
  obtain ⟨b, hb⟩ := (bijective_objZero X).2 (edgeTarget X.zeroSlice e)
  refine ⟨⟨a⟩, ⟨b⟩, homMk (hX := hX) (mapSpace.point X.zeroSlice e ha.symm hb.symm), ?_⟩
  refine (edge_eq_arrowPoint _).trans ((arrowPoint_point e ha.symm hb.symm).trans ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) x) (cellsPointIso X ⦋1⦌).hom_inv_id

end CobordismLurie.HomotopyBicategory
