import Canon.HigherFusion.Ribbon.Proofs.TurnSquare
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSteps

/-!
# Turns along a step

At a picture of the cell of one point the turn is read from the two ends of the full turn; at the
ends of a step it commutes with the morphism that the step shows, so endomorphisms that the turns
read commute with it.

## Main results

* `HigherFusion.map_turnHom_of_steps`: the turn from the ends of the full turn.
* `HigherFusion.comm_of_slant`: it commutes with the morphism of a step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion

/-- Differences of equal morphisms are equal. -/
theorem inv_comp_heq {C : Type*} [Category C] {a b a' b' : C} {f₀ f₁ : a ⟶ b}
    {g₀ g₁ : a' ⟶ b'} [IsIso f₀] [IsIso g₀] (ha : a = a') (hb : b = b') (h₀ : HEq f₀ g₀)
    (h₁ : HEq f₁ g₁) : HEq (inv f₀ ≫ f₁) (inv g₀ ≫ g₁) := by
  subst ha hb h₀ h₁
  rfl

/-- A square carried along isomorphisms that carry its sides. -/
theorem comm_of_conjugated {C : Type*} [Category C] {u u' c c' b b' : C} (hu : u = c)
    (hu' : u' = c') {S : u ⟶ u'} {T : u ⟶ u} {T' : u' ⟶ u'} {A : c ⟶ c} {A' : c' ⟶ c'}
    (hT : HEq T A) (hT' : HEq T' A') {B : b ⟶ b} {B' : b' ⟶ b'} (P : u ≅ b) (Q : u' ≅ b')
    (hP : ∀ e : c ≅ b, A ≫ e.hom = e.hom ≫ B) (hQ : ∀ e : c' ≅ b', A' ≫ e.hom = e.hom ≫ B')
    {f : b ⟶ b'} (hS : S ≫ Q.hom = P.hom ≫ f) (h : T ≫ S = S ≫ T') : B ≫ f = f ≫ B' := by
  subst hu hu' hT hT'
  rw [← cancel_epi P.hom, ← reassoc_of% hP P, ← hS, reassoc_of% h, hQ Q, reassoc_of% hS]

/-- A step carried along two squares. -/
theorem comm_of_stacked {C : Type*} [Category C] {u u' p p' q q' b b' : C} {j₀ : u ⟶ p}
    (j₁ : p' ≅ u') {s : p ⟶ p'} {m₀ : p ⟶ q} {m₁ : p' ⟶ q'} {s' : q ⟶ q'} {e₀ : q ⟶ b}
    {e₁ : q' ⟶ b'} {f : b ⟶ b'} (hn : s ≫ m₁ = m₀ ≫ s') (he : s' ≫ e₁ = e₀ ≫ f) :
    (j₀ ≫ s ≫ j₁.hom) ≫ j₁.inv ≫ m₁ ≫ e₁ = (j₀ ≫ m₀ ≫ e₀) ≫ f := by
  simp [reassoc_of% hn, he]

section Sections

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (cellGroupoids E))

/-- The turn at a picture of the cell of one point, by the two ends of the full turn. -/
theorem map_turnHom_of_steps (g : PictureCell.mk (squareCell 0) ⟶ X) {y₀ y₁ : E}
    {f₀ f₁ : y₀ ⟶ y₁} [IsIso f₀]
    (hx : (squareValue E).obj (((cellGroupoids E).map (turnEnd 0)).toFunctor.obj
      (φ.obj (ULift.up (fullTurnPicture ≫ g).op))) = y₀)
    (hy : (squareValue E).obj (φ.obj (ULift.up g.op : (pictureSet X).obj (op (squareBox 0)))) = y₁)
    (h₀ : HEq ((squareValue E).map (φ.step (turnEnd 0) (map_turnEnd g 0))) f₀)
    (h₁ : HEq ((squareValue E).map (φ.step (turnEnd 1) (map_turnEnd g 1))) f₁) :
    HEq ((squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox
        (ULift.up g.op) (0 : Fin 1))) (inv f₀ ≫ f₁) := by
  refine (heq_of_eq ((squareValue_map_turnHom φ g).trans (((squareValue E).map_comp _ _).trans
    (congrArg (· ≫ _) (Functor.map_inv _ _))))).trans ?_
  exact inv_comp_heq hx hy h₀ h₁

/-- The turn at an element that is a picture, by the two ends of the full turn. -/
theorem map_turnHom_of_steps_eq (g : PictureCell.mk (squareCell 0) ⟶ X) {y₀ y₁ : E}
    {f₀ f₁ : y₀ ⟶ y₁} [IsIso f₀] (q : (pictureSet X).obj (op (squareBox 0)))
    (hq : q.down = g.op)
    (hx : (squareValue E).obj (((cellGroupoids E).map (turnEnd 0)).toFunctor.obj
      (φ.obj (ULift.up (fullTurnPicture ≫ g).op))) = y₀)
    (hy : (squareValue E).obj (φ.obj (ULift.up g.op : (pictureSet X).obj (op (squareBox 0)))) = y₁)
    (h₀ : HEq ((squareValue E).map (φ.step (turnEnd 0) (map_turnEnd g 0))) f₀)
    (h₁ : HEq ((squareValue E).map (φ.step (turnEnd 1) (map_turnEnd g 1))) f₁) :
    HEq ((squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox
        q (0 : Fin 1))) (inv f₀ ≫ f₁) := by
  cases q
  cases hq
  refine (congr_arg_heq (fun q : (pictureSet X).obj (op (squareBox 0)) => (squareValue E).map
    (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox q (0 : Fin 1))) ?_).trans
    (map_turnHom_of_steps φ g hx hy h₀ h₁)
  rfl

/-- An end of an element on the step is the composite picture. -/
theorem map_slantEnd_up (k : BoxCell.toPicture.obj slantBox ⟶ X) (v : Fin 2) :
    (pictureSet X).map (slantEnd v).op (ULift.up k.op) =
      ULift.up (BoxCell.toPicture.map (slantEnd v) ≫ k).op :=
  rfl

/-- The turns at the ends of the step commute with every morphism that the step shows. -/
theorem comm_of_slant (h : (pictureSet X).obj (op slantBox)) {c₀ c₁ : E} {A₀ : c₀ ⟶ c₀}
    {A₁ : c₁ ⟶ c₁}
    (h₀ : (squareValue E).obj (φ.obj ((pictureSet X).map (slantEnd 0).op h)) = c₀)
    (h₁ : (squareValue E).obj (φ.obj ((pictureSet X).map (slantEnd 1).op h)) = c₁)
    (hA₀ : HEq ((squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ
      hasOneGap_squareBox ((pictureSet X).map (slantEnd 0).op h) (0 : Fin 1))) A₀)
    (hA₁ : HEq ((squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ
      hasOneGap_squareBox ((pictureSet X).map (slantEnd 1).op h) (0 : Fin 1))) A₁)
    {z : (cellGroupoids E).obj (op slantBox)} (i : φ.obj h ≅ z) {b b' : E}
    (e₀ : (gridDiagram.value (k := BoxCell.toIndex.op.obj (op slantBox)) (0 : Fin 2)
      (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj z ≅ b)
    (e₁ : (gridDiagram.value (k := BoxCell.toIndex.op.obj (op slantBox)) (1 : Fin 2)
      (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj z ≅ b') {f : b ⟶ b'}
    (he : gridDiagram.step z (0 : Fin 1) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) ≫
      e₁.hom = e₀.hom ≫ f) {B : b ⟶ b} {B' : b' ⟶ b'}
    (hB : ∀ u : c₀ ≅ b, A₀ ≫ u.hom = u.hom ≫ B)
    (hB' : ∀ u : c₁ ≅ b', A₁ ≫ u.hom = u.hom ≫ B') : B ≫ f = f ≫ B' := by
  let w := fun v => gridDiagram.value (E := E) (k := BoxCell.toIndex.op.obj (op slantBox)) v
    (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))
  let R := fun v : Fin 2 => ((squareValue E).mapIso (φ.iso (slantEnd v).op h)).symm
  refine comm_of_conjugated h₀ h₁ hA₀ hA₁
    (R 0 ≪≫ (w 0).mapIso i ≪≫ e₀) (R 1 ≪≫ (w 1).mapIso i ≪≫ e₁) hB hB' ?_
    (turnHom_comp_stepBetween φ h)
  exact comm_of_stacked ((squareValue E).mapIso (φ.iso (slantEnd 1).op h))
    (gridDiagram.step_naturality i.hom (0 : Fin 1) (Fin.zero_le (1 : Fin 2))
      (Fin.zero_le (1 : Fin 2))) he

end Sections

end HigherFusion

end
