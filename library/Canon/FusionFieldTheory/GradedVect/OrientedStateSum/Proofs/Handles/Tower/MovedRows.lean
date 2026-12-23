/-
Rows of a step met by images of rows along paths of simplices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FamilyImages
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedImages
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.RepinnedRows

/-!
# Rows of a step met by moved images

A path between two simplices moves the pins of the first to pins of the second, and when these
have the arrows of given pins at every vertex, the two pinned rows are joined by invertible
cells.  So when the images of two pinned rows reach, along paths of simplices, the two sides of
the row of a step, and pins of the cell of the step restrict at both sides to the moved ones, the
step has rows with these pins, joined to the two images.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily.exists_ofMovedPins`: **rows with pins
  of the moved arrows are joined.**
* `FusionFieldTheory.Handles.Tower.StepRows.exists_movedRows`: **the rows of a step joined to
  images.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (isMarked_cells objMark placeInv)

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {N : SimplexCategoryᵒᵖ}

/-- An end of an edge of simplices as an operator. -/
abbrev endMap (i : Fin 2) : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌ :=
  (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op

/-- The pins of an end of an edge of simplices. -/
def VertexPaths.endPins {y : ((Y.obj N).obj (op ⦋1⦌)) _⦋0⦌} (P : VertexPaths y) (i : Fin 2) :
    VertexPaths (((Y.obj N).map (endMap i)).app (op ⦋0⦌) y) where
  mark := P.mark
  path v := P.path v ≫ (Y _⦋0⦌).map (endMap i)
  path_start v := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (P.path_start v)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).naturality (endMap i)) (op ⦋0⦌)) y).symm
  path_end v := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (P.path_end v)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    exact (congrArg (fun t => t.app (op ⦋0⦌) (P.mark v)) ((Y _⦋0⦌).map_comp _ (endMap i))).symm

/-- An end of a pinned edge of simplices is pinned by the pins of the end. -/
theorem pinPoint_endPins {y : ((Y.obj N).obj (op ⦋1⦌)) _⦋0⦌} (P : VertexPaths y) (i : Fin 2) :
    (((pinned Y).obj N).map (endMap i)).app (op ⦋0⦌) (pinPoint P) = pinPoint (P.endPins i) :=
  rowMap_pinPoint (endMap i) P (P.endPins i) rfl rfl fun _ => rfl

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {N : ℕ}

/-- The image of the faces of a simplex is the faces of its image. -/
theorem image_ofPoint (φ : W ⟶ W') (x : levelPoint W N) :
    (ofPoint x).image φ = ofPoint (mapPoint φ x) := by
  unfold image ofPoint
  congr 1
  funext M e
  exact (levelMap_mapPoint φ _ x).symm

namespace CellFamily

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] {h : IsMarked (pinnedMark Y)} {z z' : levelPoint Y N}

/-- **Rows with pins of the moved arrows are joined** by invertible cells. -/
theorem exists_ofMovedPins (γ : Δ[1] ⟶ (Y _⦋N⦌).obj (op ⦋0⦌))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const z) (h₁ : intervalVertex 1 ≫ γ = SSet.const z')
    (Q : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z)
    (Q' : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z') (hm : Q.mark = Q'.mark)
    (hp : ∀ v, pathArrow ((movePins γ h₀ h₁ Q).path v) = pathArrow (Q'.path v)) :
    ∃ m : CellFamily h (ofPoint (N := N) (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) Q))
        (ofPoint (N := N) (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) Q')),
      ∀ {p q : Fin (N + 1)} (hpq : p ≤ q), IsIso (m.at_ hpq) := by
  obtain ⟨g, -, g₀, g₁, -⟩ := exists_pinsPath (movePins γ h₀ h₁ Q) Q' hm hp
  refine ⟨(ofMove γ h₀ h₁ Q).comp (ofPath g g₀ g₁), fun hpq => ?_⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_at_ofMove γ h₀ h₁ Q hpq)
    (isIso_at_ofPath g g₀ g₁ hpq)

end CellFamily

end FusionFieldTheory.CosliceTwo.SimplexFamily

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a b : hoCat (legsHom l l)} {f : a ⟶ b}
  [SSet.KanComplex (((X.cells 1) _⦋0⦌).obj (op ⦋0⦌))]

/-- The underlying cell of the row of a step. -/
abbrev stepCell (R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌) :
    (((X.cells 1) _⦋3⦌).obj (op ⦋1⦌)) _⦋0⦌ :=
  ((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R

/-- An end of the underlying cell of the row of a step. -/
abbrev stepEnd (R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌) (i : Fin 2) :
    levelPoint (X.cells 1) 3 :=
  (((X.cells 1) _⦋3⦌).map (endMap i)).app (op ⦋0⦌) (stepCell R)

/-- **The rows of a step joined to images of rows.** When the images of two rows of pins reach
the two ends of the cell of a step along paths of simplices, and pins of the cell, which are its
own at the outer vertices, restrict at both ends to the arrows of the moved pins, the step has
rows with these pins, whose two sides are joined to the images by invertible cells. -/
theorem StepRows.exists_movedRows (r : StepRows hX hu R f)
    {W : SimplicialObject (SimplicialObject SSet.{0})} (φ : W ⟶ X.cells 1)
    {z : Fin 2 → levelPoint W 3}
    (P : ∀ i, VertexPaths (Y := W) (N := op ⦋3⦌) (a := op ⦋0⦌) (z i))
    (γ : Fin 2 → (Δ[1] ⟶ ((X.cells 1) _⦋3⦌).obj (op ⦋0⦌)))
    (h₀ : ∀ i, intervalVertex 0 ≫ γ i = SSet.const (mapPoint φ (z i)))
    (h₁ : ∀ i, intervalVertex 1 ≫ γ i = SSet.const (stepEnd R i))
    (Q₀ : ∀ i, VertexPaths (N := op ⦋3⦌) (a := op ⦋0⦌) (mapPoint φ (z i)))
    (hm : ∀ i v, mapPoint φ ((P i).mark v) = (Q₀ i).mark v)
    (hφ : ∀ i v, (P i).path v ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) = (Q₀ i).path v)
    (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌) (stepCell R))
    (hQ₀ : Q.mark (0 : Fin 4) = r.Q.mark (0 : Fin 4) ∧
      Q.path (0 : Fin 4) = r.Q.path (0 : Fin 4))
    (hQ₃ : Q.mark (3 : Fin 4) = r.Q.mark (3 : Fin 4) ∧
      Q.path (3 : Fin 4) = r.Q.path (3 : Fin 4))
    (hQm : ∀ i, (Q₀ i).mark = Q.mark)
    (hQp : ∀ i v, pathArrow ((movePins (γ i) (h₀ i) (h₁ i) (Q₀ i)).path v) =
      pathArrow ((Q.endPins i).path v)) :
    ∃ r' : StepRows hX hu R f, r'.Q = Q ∧ ∀ i : Fin 2,
      ∃ m : CellFamily (isMarked_cells hX)
          ((ofPoint (HigherCat.Bridge.pinPoint (P i))).image (pinnedMap φ))
          (ofPoint ((((pinned (X.cells 1)) _⦋3⦌).map (endMap i)).app (op ⦋0⦌)
            (HigherCat.Bridge.pinPoint r'.Q))),
        ∀ {p q : Fin 4} (hpq : p ≤ q), IsIso (m.at_ hpq) := by
  obtain ⟨r', rfl⟩ := r.exists_repin Q hQ₀ hQ₃
  refine ⟨r', rfl, fun i => ?_⟩
  obtain ⟨m, hiso⟩ := CellFamily.exists_ofMovedPins (h := isMarked_cells hX) (γ i) (h₀ i) (h₁ i)
    (Q₀ i) (r'.Q.endPins i) (hQm i) (hQp i)
  have e : mapPoint (pinnedMap φ) (HigherCat.Bridge.pinPoint (P i)) =
      HigherCat.Bridge.pinPoint (Q₀ i) :=
    pinnedMap_pinPoint φ (P i) (Q₀ i) rfl (hm i) (hφ i)
  have e' : (((pinned (X.cells 1)) _⦋3⦌).map (endMap i)).app (op ⦋0⦌)
      (HigherCat.Bridge.pinPoint r'.Q) = HigherCat.Bridge.pinPoint (r'.Q.endPins i) :=
    pinPoint_endPins r'.Q i
  rw [image_ofPoint, e, e']
  exact ⟨m, hiso⟩

end FusionFieldTheory.Handles.Tower
