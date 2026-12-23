import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ColumnFibration
import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.TangleGeneral.Values.Proofs.Exchange.Split

/-!
# Two members split at one triple of letters

The two members of an exchange are split at the same three letters: back, forth and back again.
So the pairs at which they are split are those of one triple of words, and the pins of the ends
of their columns extend, and the exchange principle over the trisimplicial space of the cells
gives a unit in the corner.  What remains of the inputs are the values of the members.

## Main results

* `CobordismGeneral.Exchange.isUnitCorner_of_splitTriples`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (fixIndex IsCounitSquare)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Exchange

/-- Reading in the last two directions, read back over the edge, is forgetting the paths. -/
theorem forgetEdge_comp_inv {Z : Local.Diagram 3} (a b : Objects (diagramTriple Z)) :
    forgetEdge a b ≫ (sliceIso Z).inv = chainForget (edgeShape a b) := by
  rw [forgetEdge, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {Z : Local.Diagram 3} (hF : Canon.IsInjectivelyFibrant Z)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (hZ₂ : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z)))
  (hA : ∀ e, IsAdjointable ((diagramTriple Z).obj (op ⦋1⦌)) e)

/-- The fibres over chains of objects of a diagram in three directions. -/
abbrev tripleFibres (Z : Local.Diagram 3) :=
  chainFibre (diagramTriple Z)

include hZ in
/-- The fibres over chains of objects of a complete diagram are Segal in both directions. -/
theorem isSegalFamily_triple : IsSegalFamily (tripleFibres Z) :=
  isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)

/-- The pairs at three of the objects of a word system. -/
abbrev markPair {β : Type} (mark : β → Objects (diagramTriple Z)) (a b c : β) :=
  pairShape (isTripleSegal_diagramTriple hZ) (mark a) (mark b) (mark c)

/-- The triples at four of the objects of a word system. -/
abbrev markTriple {β : Type} (mark : β → Objects (diagramTriple Z)) (a b c d : β) :=
  tripleShape (isTripleSegal_diagramTriple hZ) (mark a) (mark b) (mark c) (mark d)

variable {mark : Bool → Objects (diagramTriple Z)}
  (D : WordSystem (isSegalFamily_triple hZ) (fun a b => edgeShape (mark a) (mark b))
    (fun a b c => markPair hZ mark a b c)
    (fun a b c d => markTriple hZ mark a b c d))
  {x y : Bool} (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)

/-- Three letters back, forth and back, as a triple of words. -/
abbrev letterTriple :=
  D.triple hh hf hh (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2) (rfl : 2 + 1 = 3) (rfl : 1 + 2 = 3)

include hF hA in
/-- **Two members split at one triple put a unit in a corner.** -/
theorem isUnitCorner_of_splitTriples
    {R : RawRows (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))}
    {R' : RawRows (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))}
    {S : SplitAfter R (markTriple hZ mark y x y x).outerLeft 1
      (letterTriple hZ D hf hh).triple}
    {S' : SplitAfter R' (markTriple hZ mark y x y x).outerRight 0
      (letterTriple hZ D hf hh).triple}
    (T : SplitBefore S (markTriple hZ mark y x y x).outerRight
      (D.pair hh (IsAlternating.zero x) rfl))
    (T' : SplitBefore S' (markTriple hZ mark y x y x).outerLeft
      (D.pair (IsAlternating.zero y) hh rfl))
    (Γ : SSet.Edge R.whole R'.whole)
    (Γ₃ : SSet.Edge (columnAt 1 S.after) (columnAt 1 S'.after))
    (hΓ : imageAt ((tripleFibres Z).map ((markTriple hZ mark y x y x).outerLeft ≫
      (markPair hZ mark y y x).compMap)) Γ₃.edge = columnAt 1 Γ.edge)
    -- the rows before the handles
    {a₀ : levelPoint ((tripleFibres Z).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore : SSet.π₀.mk
        (edgeSource _ (imageAt ((tripleFibres Z).map (markPair hZ mark y x x).fstMap) T.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀))
    (hu : ∀ (u : D.empty x ⟶ D.loop hf hh)
        (c : levelPoint (pinned ((tripleFibres Z).obj (markPair hZ mark x y x).shape)) 0),
      mapPoint (pinnedι _) u.edge = edgeSource _
          (imageAt ((tripleFibres Z).map (markPair hZ mark y x x).sndMap) T.square) →
      mapPoint (pinnedι _) c =
          mapPoint ((tripleFibres Z).map (markTriple hZ mark y x y x).right)
            (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S.column 0)) →
      markOf (pinnedMark _) c = (D.pair hf hh (rfl : 1 + 1 = 2)).pair.mark →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge =
          mapPoint (pinnedMap ((tripleFibres Z).map (markPair hZ mark x y x).compMap)) c →
      ∃ v₀, Nonempty (D.Zigzags hf hh u v₀))
    {a₀' : levelPoint ((tripleFibres Z).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore' : SSet.π₀.mk
        (edgeSource _ (imageAt ((tripleFibres Z).map (markPair hZ mark y y x).sndMap) T'.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀'))
    (hu' : ∀ (u' : D.empty y ⟶ D.loop hh hf)
        (c : levelPoint (pinned ((tripleFibres Z).obj (markPair hZ mark y x y).shape)) 0),
      mapPoint (pinnedι _) u'.edge = edgeSource _
          (imageAt ((tripleFibres Z).map (markPair hZ mark y y x).fstMap) T'.square) →
      mapPoint (pinnedι _) c =
          mapPoint ((tripleFibres Z).map (markTriple hZ mark y x y x).left)
            (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S'.column 0)) →
      markOf (pinnedMark _) c = (D.pair hh hf (rfl : 1 + 1 = 2)).pair.mark →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u'.edge =
          mapPoint (pinnedMap ((tripleFibres Z).map (markPair hZ mark y x y).compMap)) c →
      ∃ v₀, Nonempty (D.Zigzags hh hf u' v₀))
    -- the factors beside the handles
    {o : levelPoint ((tripleFibres Z).obj (edgeShape (mark y) (mark x))) 1}
    (ho : SSet.π₀.mk (imageAt ((tripleFibres Z).map (markPair hZ mark y y x).sndMap) R.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o))
    {o' : levelPoint ((tripleFibres Z).obj (edgeShape (mark y) (mark x))) 1}
    (ho' : SSet.π₀.mk (imageAt ((tripleFibres Z).map (markPair hZ mark y x x).fstMap) R'.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o'))
    -- the triangle on the source of the first handle and its curve
    (Δ₁ : HandleTriangle (markPair hZ mark y y x) (markPair hZ mark y y x).sndMap
      (D.pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).pair 0 R.handle
      (faceAt (between (m := 3) 0 1) R.member))
    (hcounit : IsCounitSquare (isSegalSpace_cells_row hZ₂ (1 : ℕ))
      (isSegalSpace_cells_column hZ₂ (1 : ℕ))
      (imageAt (forgetEdge (mark y) (mark y))
        (imageAt ((tripleFibres Z).map (markPair hZ mark y y x).fstMap) R.handle))
      (mapPoint (forgetEdge (mark y) (mark y))
        (mapPoint ((tripleFibres Z).map (markPair hZ mark y y x).fstMap) Δ₁.triangle)))
    -- the triangle on the target of the second handle and its curve
    (Δ₂ : HandleTriangle (markPair hZ mark y x x) (markPair hZ mark y x x).fstMap
      (D.pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).pair 1 R'.handle
      (faceAt (between (m := 3) 0 1) R'.member))
    {yc : (mapSpace (Local.part Local.pairCorner).toDiagram (fixIndex (.mk 1) 2 ⋙ Z)) _⦋0⦌}
    (hbox : imageAt (forgetEdge (mark x) (mark x))
      (imageAt ((tripleFibres Z).map (markPair hZ mark y x x).sndMap) R'.handle) = cornerBox yc)
    (htop : mapPoint (forgetEdge (mark x) (mark x))
      (mapPoint ((tripleFibres Z).map (markPair hZ mark y x x).sndMap) Δ₂.triangle) =
      cornerTop yc) :
    IsUnitCorner yc hZ₂ := by
  have hW := isTripleSegal_diagramTriple hZ
  have hrlp : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (((diagramTriple Z).obj (op ⦋1⦌) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) := fun j =>
    ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff (Arrow.isoMk
      (((sliceIso Z).app (op ⦋0⦌)).app _) (((sliceIso Z).app (op ⦋0⦌)).app _)
      (((sliceIso Z).hom.app (op ⦋0⦌)).naturality _).symm)).2
      (rlp_map_column (Values.isInjectivelyFibrant_fixIndex hF (.mk 1)) hZ₂ _
        (Function.injective_of_subsingleton (α := Fin 1) _))
  have hU := TangleGeneral.Values.isUnitSquare_of_splitTriples hW
    (isCompleteSegalSpace_diagramTriple hZ) hrlp hA D hf hh T T' Γ Γ₃ hΓ hbefore hu hbefore' hu'
    ho ho' Δ₁ ?_ Δ₂ (rlp_chainFibre_diagramTriple hF hZ _)
  · have h := hU.map (sliceIso Z).hom (isSegalSpace_cells_row hZ₂ (1 : ℕ))
      (isSegalSpace_cells_column hZ₂ (1 : ℕ))
    rw [IsUnitCorner, ← hbox, ← htop]
    exact h
  · have h := hcounit.map (sliceIso Z).inv (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
    convert h using 1
    · exact (congrArg (fun g => imageAt g _) (forgetEdge_comp_inv (mark y) (mark y))).symm
    · exact (congrArg (fun g => mapPoint g _) (forgetEdge_comp_inv (mark y) (mark y))).symm

end CobordismGeneral.Exchange
