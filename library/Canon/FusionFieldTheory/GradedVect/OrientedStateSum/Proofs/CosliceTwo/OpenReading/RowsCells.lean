/-
Paths of rows over longer lines among the cells of a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubPinnedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubHomotopy

/-!
# Paths of rows among the cells

The levels with no steps in the second direction are those cells, so a homotopy of edges of a hub
with ends on the leg of units gives, above a line which is a face of a longer line, a path of
simplices of the cells between the rows of its ends whose face is the edge of that homotopy, read
among the pinned cells.

## Main results

* `FusionFieldTheory.CosliceTwo.cellsZero_placeInv`, `levelReading_placeInv`: levels and cells.
* `FusionFieldTheory.CosliceTwo.exists_cellsRowPath`: **the paths.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Codiagonal (pairHom IsBelow)
open FusionFieldTheory.Dualizable (placeInv)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The pinned cells among the levels are all of them. -/
theorem cellsZero_placeInv (X : NUpleSimplicialSpace.{0} 2) (s : SimplexCategory) :
    X.map (cellsZero s).op ≫
        (X.curry.obj (op s)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
          (placeInv X (op s)).app (op ⦋0⦌) = 𝟙 _ := by
  refine ((congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans (X.map_comp _ _).symm).trans
    (Eq.trans (congrArg X.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))) (X.map_id _))
  fin_cases i
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- A reading at the levels, read back among the pinned cells, is the reading. -/
theorem levelReading_placeInv {X : NUpleSimplicialSpace.{0} 2}
    {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (φ : stepSpace C ⟶ X.cells 1)
    (s : SimplexCategory) :
    levelReading φ s ≫
        (X.curry.obj (op s)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
          (placeInv X (op s)).app (op ⦋0⦌) = (φ.app (op s)).app (op ⦋0⦌) :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (cellsZero_placeInv X s)).trans (Category.comp_id _))

variable {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp}
  {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- **Paths of rows among the cells.** See the module's doc. -/
theorem exists_cellsRowPath {P W : SSet.{0}} {i : P ⟶ W}
    {x : P ⟶ (relHom uP).obj (op (lineLevel ⦋1⦌))}
    {H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u)}
    {R R' : lineDiagram uP ⟶ values (hubPairs u)} (hH₀ : ∀ n, SSet.ι₀ ≫ H.app n = R.app n)
    (hH₁ : ∀ n, SSet.ι₁ ≫ H.app n = R'.app n) {G : W ⊗ Δ[1] ⟶ hubLegEdges u}
    (hG : i ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ = x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueEdge u)
    {n : SimplexCategory} (d : ⦋1⦌ ⟶ n) (f : ⦋0⦌ ⟶ n)
    (hf : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ d = f) (hfn : IsBelow f (𝟙 n))
    {S : SSet.{0}} (z : S ⟶ (lineDiagram uP).obj (op n)) (p : S ⟶ P)
    (hz : z ≫ (lineDiagram uP).map d.op = p ≫ x) :
    ∃ γ : S ⊗ Δ[1] ⟶ (((relHom u).cells 1).obj (op n)).obj (op ⦋0⦌),
      SSet.ι₀ ≫ γ = (rectangleValues (z ≫ R.app (op n))).map f (𝟙 n) hfn ≫
        ((hubReading (𝟙 (hubPairs u))).app (op n)).app (op ⦋0⦌) ∧
      SSet.ι₁ ≫ γ = (rectangleValues (z ≫ R'.app (op n))).map f (𝟙 n) hfn ≫
        ((hubReading (𝟙 (hubPairs u))).app (op n)).app (op ⦋0⦌) ∧
      γ ≫ (((relHom u).cells 1).map d.op).app (op ⦋0⦌) =
        (p ≫ i) ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ ≫
          ((relHom u).curry.obj (op ⦋1⦌)).map
              (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
            (placeInv (relHom u) (op ⦋1⦌)).app (op ⦋0⦌) := by
  obtain ⟨γ, h₀, h₁, h₂⟩ := exists_rowValuesPath u hH₀ hH₁ hG d f hf hfn z p hz
  refine ⟨γ ≫ ((hubReading (𝟙 (hubPairs u))).app (op n)).app (op ⦋0⦌), ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₀)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)
  · have hn : (stepSpace (hubPairs u)).map d.op ≫
        (hubReading (𝟙 (hubPairs u))).app (op ⦋1⦌) =
        (hubReading (𝟙 (hubPairs u))).app (op n) ≫ ((relHom u).cells 1).map d.op :=
      (hubReading (𝟙 (hubPairs u))).naturality d.op
    refine (Category.assoc _ _ _).trans
      ((congrArg (γ ≫ ·) (NatTrans.congr_app hn (op ⦋0⦌)).symm).trans ?_)
    have e : hubCell u ⦋1⦌ = levelReading (hubReading (𝟙 (hubPairs u))) ⦋1⦌ :=
      ((levelReading_hubReading (𝟙 (hubPairs u)) ⦋1⦌).trans (Category.id_comp _)).symm
    have h₃ := congrArg (· ≫ ((relHom u).curry.obj (op ⦋1⦌)).map
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
        (placeInv (relHom u) (op ⦋1⦌)).app (op ⦋0⦌)) h₂
    simp only [Category.assoc] at h₃
    refine Eq.trans ?_ h₃
    refine congrArg (γ ≫ ·) (congrArg ((hubPairs u).map (pairHom (𝟙 ⦋0⦌) d).op ≫ ·) ?_)
    rw [e]
    exact (levelReading_placeInv (hubReading (𝟙 (hubPairs u))) ⦋1⦌).symm

end FusionFieldTheory.CosliceTwo
