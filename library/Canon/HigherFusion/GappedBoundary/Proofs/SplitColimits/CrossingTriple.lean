/-
The composable triple over the shortest crossing word of the appended witnesses.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AdjunctionPoints
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AppendedFaces
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipEvaluation

/-!
# The triple at the shortest crossing word

The two modules at two levels have over the word of one letter of each module, with the last
object repeated at the upper level, a cell with first index `3`. Its face `2` is the witness of
the word of the first adjunction, its face `0` that of the letter of the second and its face `1`
the value of the appended witnesses at the index `[0]`.

## Main definitions

* `HigherFusion.MonadModulesCell.crossingWord`: one letter of each module.
* `HigherFusion.SplitColimits.crossingCell`: the cell.

## Main results

* `HigherFusion.SplitColimits.crossingCell_δ_zero`, `crossingCell_δ_one`, `crossingCell_δ_two`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open SSet.stdSimplex (objEquiv)
open HigherFusion.BarResolution Canon Canon.MultiSimplicialSpace

namespace HigherFusion

namespace MonadModulesCell

/-- Cells with the same objects, lengths and values of maps agree. -/
theorem ext_of_values {a b : ℕ} {w w' : MonadModulesCell a b}
    (ho : ∀ i, w.obj i = w'.obj i) (hl : ∀ r i j h, w.len r i j h = w'.len r i j h)
    (hm : ∀ r s h i j h' (x : Fin (w.len r i j h')) (y : Fin (w'.len r i j h')),
      (x : ℕ) = y → (w.map r s h i j h' x : ℕ) = w'.map r s h i j h' y) : w = w' :=
  ext_of_val (funext ho) (funext fun r => funext fun i => funext fun j => funext (hl r i j)) hm

/-- One letter of the left module followed by one of the right module. -/
def crossingWord : MonadModulesCell 2 0 :=
  MonadModulesCell.mk
    (obj := ![0, 1, 2])
    (obj_monotone := by decide)
    (len := fun _ i j _ => (j : ℕ) - i)
    (map := fun _ _ _ _ _ _ => OrderHom.id)
    (len_add := fun _ i j k h h' => by
      have : (i : ℕ) ≤ j := h
      have : (j : ℕ) ≤ k := h'
      omega)
    (map_refl := fun _ _ _ _ _ => rfl)
    (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
    (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (first_pos := fun _ i j h hi hne => by
      revert h hi hne
      fin_cases i <;> fin_cases j <;> decide)
    (map_first := fun _ _ _ _ _ _ _ _ _ hx => hx)
    (last_pos := fun _ i j h hi hj => by
      revert h hi hj
      fin_cases i <;> fin_cases j <;> decide)
    (map_last := fun _ _ _ _ _ _ _ _ _ hx => hx)
    (two_le := fun _ i j h hi hj => by
      revert h hi hj
      fin_cases i <;> fin_cases j <;> decide)
    (len_idle := fun _ i j h hi e => by
      revert h hi e
      fin_cases i <;> fin_cases j <;> decide)

end MonadModulesCell

namespace SplitColimits

open AdjunctionCells (one two triCell)

variable {X : NUpleSimplicialSpace.{0} 3} (H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ X)

/-- The level `1` at the last of four vertices. -/
def crossingLevel : (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.σ 0 ≫ SimplexCategory.σ 0

/-- The crossing word with its last object repeated. -/
def crossingString :
    (moduleCells Set.univ).obj (op ((consFunctor 2).obj (⦋3⦌, zeroIndex 2))) :=
  ⟨MonadModulesCell.restrict (a := ⦋2⦌) (b := ⦋0⦌) (a' := ⦋3⦌) (b' := ⦋0⦌)
    (SimplexCategory.σ (2 : Fin 3)) (𝟙 _) MonadModulesCell.crossingWord, fun _ => trivial⟩

/-- The cell over the crossing word. -/
def crossingCell : ((X.curry _⦋3⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  (H.app (op ((consFunctor 2).obj (⦋3⦌, zeroIndex 2)))).app (op ⦋0⦌)
    (levelCell crossingLevel crossingString)

/-- The index map of a face. -/
abbrev faceIndex (i : Fin 4) :
    (consFunctor 2).obj (⦋2⦌, zeroIndex 2) ⟶ (consFunctor 2).obj (⦋3⦌, zeroIndex 2) :=
  (consFunctor 2).map ((SimplexCategory.δ i, 𝟙 (zeroIndex 2)) :
    ((⦋2⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋3⦌, zeroIndex 2))

/-- The faces of the cell, on the faces of its levels and of its word. -/
theorem crossingCell_δ (i : Fin 4) :
    ((X.curry.δ i).app (op (zeroIndex 2))).app (op ⦋0⦌) (crossingCell H) =
      (H.app (op ((consFunctor 2).obj (⦋2⦌, zeroIndex 2)))).app (op ⦋0⦌)
        (levelCell (SimplexCategory.δ i ≫ crossingLevel)
          ((moduleCells Set.univ).map (faceIndex i).op crossingString)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality (faceIndex i).op)
    (op ⦋0⦌)) (levelCell crossingLevel crossingString)).symm.trans ?_
  exact congrArg ((H.app (op ((consFunctor 2).obj (⦋2⦌, zeroIndex 2)))).app (op ⦋0⦌))
    (Prod.ext (map_levelPoint (faceIndex i) crossingLevel _) rfl)

/-- The face opposite the first vertex is the witness of the letter of the second adjunction. -/
theorem crossingCell_δ_zero {aP : adjunctionShape ⟶ X}
    (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP) :
    ((X.curry.δ (0 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) (crossingCell H) =
      imageCell aP (triCell 0 1 2 (by decide) (by decide)) := by
  let L : Fin 3 → SimplexCategory := (consFunctor 2).obj (⦋2⦌, zeroIndex 2)
  let w : (moduleCells Set.univ).obj (op L) :=
    (moduleCells Set.univ).map (faceIndex 0).op crossingString
  refine (crossingCell_δ H 0).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hr (op L)) (op ⦋0⦌))
    (levelCell (SimplexCategory.δ (0 : Fin 4) ≫ crossingLevel)
      (⟨w.1, by decide⟩ : (moduleCells {0}ᶜ).obj (op L)))).trans ?_
  exact congrArg ((aP.app (op L)).app (op ⦋0⦌))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

/-- The face opposite the third vertex is the witness of the word of the first adjunction. -/
theorem crossingCell_δ_two {aL : adjunctionShape ⟶ X}
    (hcut : levelSection LevelChoice.cut ≫ H =
      moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL) :
    ((X.curry.δ (2 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) (crossingCell H) =
      imageCell aL (triCell 1 2 4 (by decide) (by decide)) := by
  let L : Fin 3 → SimplexCategory := (consFunctor 2).obj (⦋2⦌, zeroIndex 2)
  let w : (moduleCells Set.univ).obj (op L) :=
    (moduleCells Set.univ).map (faceIndex 2).op crossingString
  have hθ : SimplexCategory.δ (2 : Fin 4) ≫ crossingLevel = moduleCut w := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  refine (crossingCell_δ H 2).trans ?_
  refine (congrArg (fun θ => (H.app (op L)).app (op ⦋0⦌) (levelCell θ w)) hθ).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hcut (op L))
    (op ⦋0⦌)) w).trans ?_
  exact congrArg ((aL.app (op L)).app (op ⦋0⦌))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

/-- The index `[0]` of the bar diagrams. -/
abbrev barZero : BarIndex :=
  ((0 : ℕ) : BarIndex)

/-- The value of a diagram at the index `[0]`. -/
abbrev zeroChain : ((chainShape BarIndex).obj (op (zeroIndex 2))) _⦋0⦌ :=
  ((pointChain barZero).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit

/-- The face opposite the second vertex is the appended witness at the index `[0]`. -/
theorem crossingCell_δ_one :
    ((X.curry.δ (1 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) (crossingCell H) =
      ((appendWitness H).app (op (zeroIndex 2))).app (op ⦋0⦌) zeroChain := by
  refine (crossingCell_δ H 1).trans (congrArg
    ((H.app (op ((consFunctor 2).obj (⦋2⦌, zeroIndex 2)))).app (op ⦋0⦌)) ?_)
  refine Prod.ext ?_ ?_
  · exact congrArg (fun θ => levelPoint (K := (consFunctor 2).obj (⦋2⦌, zeroIndex 2)) θ)
      (by decide : SimplexCategory.δ (1 : Fin 4) ≫ crossingLevel = witnessLevel)
  · exact Subtype.ext (MonadModulesCell.ext_of_values (by decide) (by decide) (by decide))

end SplitColimits

end HigherFusion
