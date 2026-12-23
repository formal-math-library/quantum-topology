/-
Moves of colours pulled back past the effect of a layer.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# Moves past effects

A map of colours passes the effect of a layer: behind an added colour it keeps that colour and it
carries an added pair to the pair of the images.  A move passes an effect likewise, with a further
colour or a further pair.

## Main definitions

* `Push.MovedEffect`, `Push.Effect.moved`: an effect carried along a map of colours.
* `Push.TailMove.moved`: a move past an effect.

## Main results

* `Push.isTailMove_moved`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An effect carried along a map of colours: the effect on the new colours, the map of the colours
after the effects and their square. -/
structure MovedEffect {q r p : ℕ} (F : ColourMap D q r) (e : Effect q p) where
  /-- The number of colours after the effect. -/
  count : ℕ
  /-- The effect. -/
  effect : Effect r count
  /-- The map of the colours after the effects. -/
  map : ColourMap D p count
  /-- It keeps the added colours. -/
  cups : Forest.addAll D.unit p ≫ map.hom ≅ Forest.addAll D.unit count
  /-- The square of the effects. -/
  square : e.hom D ≫ F.hom ≅ map.hom ≫ effect.hom D

/-- An effect carried along a map of colours. -/
def Effect.moved {q r : ℕ} (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r) :
    {p : ℕ} → (e : Effect q p) → MovedEffect D F e
  | _, .keep => ⟨r, .keep, F, h, λ_ _ ≪≫ (ρ_ _).symm⟩
  | _, .colour => ⟨r + 1, .colour, F.behind, Forest.addBehind D.unit h,
      (Forest.capHeadNat D.counit F.hom).symm⟩
  | _, .pair a b => ⟨r, .pair (F.toFun a) (F.toFun b), F, h, (F.pairNat a b).symm⟩

variable {D} {q r p : ℕ}

/-- A move past an effect. -/
def TailMove.moved (T : TailMove D q r) (e : Effect q p) :
    TailMove D p (e.moved D T.map T.cups).count where
  map := (e.moved D T.map T.cups).map
  cups := (e.moved D T.map T.cups).cups
  source := e.pairs T.source
  target := (e.moved D T.map T.cups).effect.pairs T.target
  hom := (e.dropIso D T.source).inv ≫ e.hom D ◁ T.hom ≫ (α_ _ _ _).inv ≫
    (e.moved D T.map T.cups).square.hom ▷ tail D T.target ≫ (α_ _ _ _).hom ≫
      (e.moved D T.map T.cups).map.hom ◁
        ((e.moved D T.map T.cups).effect.dropIso D T.target).hom
  inv := (e.moved D T.map T.cups).map.hom ◁
      ((e.moved D T.map T.cups).effect.dropIso D T.target).inv ≫ (α_ _ _ _).inv ≫
    (e.moved D T.map T.cups).square.inv ▷ tail D T.target ≫ (α_ _ _ _).hom ≫
      e.hom D ◁ T.inv ≫ (e.dropIso D T.source).hom

/-- A move past no effect is itself. -/
theorem moved_keep (T : TailMove D q r) : T.moved (.keep : Effect q q) = T := by
  obtain ⟨map, cups, source, target, hom, inv⟩ := T
  simp only [TailMove.moved, Effect.moved, Effect.pairs, Effect.dropIso, Effect.hom]
  congr 1 <;> simp

/-- A move past an added colour keeps it. -/
theorem moved_colour (T : TailMove D q r) :
    T.moved (.colour : Effect q (q + 1)) = T.behind := by
  obtain ⟨map, cups, source, target, hom, inv⟩ := T
  simp only [TailMove.moved, TailMove.behind, Effect.moved, Effect.pairs, Effect.dropIso,
    Effect.hom, tailBehind]
  congr 1 <;>
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc, Bicategory.whiskerLeft_comp]
    rfl

/-- A move past an added pair keeps it. -/
theorem moved_pair (T : TailMove D q r) (a b : Fin q) : T.moved (.pair a b) = T.cons a b := by
  obtain ⟨map, cups, source, target, hom, inv⟩ := T
  simp only [TailMove.moved, TailMove.cons, Effect.moved, Effect.pairs, Effect.dropIso,
    Effect.hom]
  congr 1

/-- Moves past effects are moves. -/
theorem isTailMove_moved {T : TailMove D q r} (hT : IsTailMove D T) :
    (e : Effect q p) → IsTailMove D (T.moved e)
  | .keep => (moved_keep T).symm ▸ hT
  | .colour => (moved_colour T).symm ▸ hT.behind
  | .pair a b => (moved_pair T a b).symm ▸ hT.cons a b

end BordismPresentation.Push
