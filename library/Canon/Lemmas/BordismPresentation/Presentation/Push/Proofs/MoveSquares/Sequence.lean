/-
A move followed by a move, and the move which does nothing.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Behind

/-!
# Sequences of moves

A move followed by one from its pairs is a move, and so is the identity, so that squares of moves
may have several moves or none on a side.  A square compares a sequence with
its moves, so that its pushes stay theirs under further pairs and colours.

## Main definitions

* `Push.TailMove.seq`, `Push.TailMove.idle`.
* `Push.TailMove.seqSquare`: a sequence against its moves.

## Main results

* `Push.TailMove.pushAt_idle`: doing nothing pushes as the identity.
* `Push.TailMove.isPush_seqSquare`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r s : ℕ}

/-- A move followed by one from its pairs. -/
def TailMove.seq (T : TailMove D q r) (V : TailMove D r s) (h : V.source = T.target) :
    TailMove D q s where
  map := T.map.comp V.map
  cups := (α_ _ _ _).symm ≪≫ whiskerRightIso T.cups _ ≪≫ V.cups
  source := T.source
  target := V.target
  hom := T.hom ≫ T.map.hom ◁ V.homAt h rfl ≫ (α_ _ _ _).inv
  inv := (α_ _ _ _).hom ≫ T.map.hom ◁ V.invAt h rfl ≫ T.inv

variable (D) in
/-- The move which does nothing. -/
def TailMove.idle (q : ℕ) (ps : List (Fin q × Fin q)) : TailMove D q q where
  map := Forest.ColourMap.id q
  cups := ρ_ _
  source := ps
  target := ps
  hom := (λ_ _).inv
  inv := (λ_ _).hom

/-- The push of doing nothing is the identity. -/
theorem TailMove.pushAt_idle (ps : List (Fin q × Fin q)) :
    (TailMove.idle D q ps).pushAt.{w, v, u₁, u} rfl rfl = 𝟙 _ := by
  simp only [TailMove.pushAt, TailMove.homAt_rfl]
  change Forest.addAll D.unit q ◁ (λ_ _).inv ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ _ = _
  simp
  rfl

/-- A sequence and nothing are the moves of the sequence. -/
def TailMove.seqSquare (T : TailMove D q r) (V : TailMove D r s) (h : V.source = T.target) :
    MoveSquare T (T.seq V h) V (TailMove.idle D s V.target) where
  source := rfl
  right := h
  down := rfl
  target := rfl
  iso := (ρ_ _).symm
  colours _ := rfl
  respects c := (Forest.respects_rightUnitor ((T.map.comp V.map).carries c)).symm
  cups := by
    ext
    simp [TailMove.seq, TailMove.idle, Forest.ColourMap.comp, Forest.ColourMap.id]

/-- A sequence pushes as its moves do. -/
theorem TailMove.isPush_seqSquare (T : TailMove D q r) (V : TailMove D r s)
    (h : V.source = T.target) : (T.seqSquare V h).IsPush := by
  simp only [MoveSquare.IsPush, TailMove.seqSquare]
  have e : (T.seq V h).homAt rfl rfl = T.hom ≫ T.map.hom ◁ V.homAt h rfl ≫ (α_ _ _ _).inv :=
    TailMove.homAt_rfl _
  have e' : (TailMove.idle D s V.target).homAt rfl rfl = (λ_ _).inv := TailMove.homAt_rfl _
  refine Eq.trans ?_ (congrArg₂ (fun x y => x ≫ (T.seq V h).map.hom ◁ y) e e').symm
  change T.hom ≫ T.map.hom ◁ V.homAt h rfl ≫ (α_ _ _ _).inv ≫ (ρ_ _).inv ▷ _ ≫
      (α_ (T.map.hom ≫ V.map.hom) (𝟙 _) _).hom =
    (T.hom ≫ T.map.hom ◁ V.homAt h rfl ≫ (α_ _ _ _).inv) ≫
      (T.map.hom ≫ V.map.hom) ◁ (λ_ (tail D V.target)).inv
  simp only [Category.assoc]
  bicategory

end BordismPresentation.Push
