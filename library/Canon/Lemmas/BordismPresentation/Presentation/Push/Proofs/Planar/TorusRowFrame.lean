/-
The frame of a torus reads it in front of letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearLeft
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowFrame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SkipFormula
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TorusFrameLoop

/-!
# A torus read in front of letters

The tubes, the circles and the loop of a torus are, in the frame of a torus, the intervals of its
pair and the letter and the loop of the pair.

## Main results

* `Push.torusFrame_loop_twist`: the twist of the circle in the frame of a torus.
* `Push.isTorusFrame_torusFrame`: the frame of a torus reads it in front of letters.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ} (h : D.RigidityLaw)
  (hr : D.IsRibbon) {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA)
  (hM : Forest.Respects (Forest.merge D.mul D.assoc (q + 1) 0)
    ((Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).shift.comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    ((Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)))
  (L : List PUnit.{u + 1})
  (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L))
include hr hb hM ha

/-- **The twist of the circle is the loop of the pair.** -/
theorem torusFrame_loop_twist :
    torusFrame D q h L b = loopBehind D q b (PUnit.unit :: L) :=
  torusFrame_loop h hr L ha (loop_mem_carriedRight hr hb (isLinearLeft_dehnTwistIIInv hr))
    (Forest.respects_slotLoop D.assoc D.braid (D.unit ≫ D.comul) hM _)

/-- **The frame of a torus reads it in front of letters.** -/
theorem isTorusFrame_torusFrame
    (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hl : HasPlanarColourLaws D (q + 1))
    (habs : IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
      (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L)))
    (hx : ∀ x, (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L))
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
        (((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift
              (p := Forest.act D.mul (q + 1) 0)).pull
          ((mergeMove D (PUnit.unit :: L)).pull x)) =
      ((mergeMove D (q := q) L).lift (p := Forest.act D.mul (q + 1) 0)).pull
        ((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull x)) :
    IsTorusFrame D q b L (torusFrame D q h L) where
  right := torusFrame_rightTube h L
  left := torusFrame_leftTube_skip h L (hasFlipAbsorbed hl)
    (pull_flip_skip hr hh hl L ha habs hx)
  source := torusFrame_source_twist h L
  target := torusFrame_target_twist h hl (hasFlipAbsorbed hl) L
  loop := torusFrame_loop_twist h hr hb hM L ha

end BordismPresentation.Push
