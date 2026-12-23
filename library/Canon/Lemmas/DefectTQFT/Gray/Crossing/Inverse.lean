import Canon.Lemmas.DefectTQFT.Gray.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.IdBall

/-!
# The inverse crossing

The product balls of the two orders of the factors are lane balls with the shares of these orders,
so a lane ball with the shares of the crossing read downwards is inverse to the crossing.

## Main results

* `DefectTQFT.Presentation.IsLaneBall.crossing_inverse`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

namespace Presentation

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The product ball of the front factor before the back one is a lane ball. -/
theorem isLaneBall_idBall_frontFirst (X : StepSequence G f f') (Y : StepSequence G g g') :
    P.IsLaneBall X Y (P.idBall ((X.box (.nil (f := g))).comp
        (StepSequence.box (.nil (f := f')) Y))).toHom
      (crossingShare X Y false) (crossingShare X Y false) := by
  have H := (P.isLaneBall_idBall_whiskerRight hglyph X g).hcomp hglyph
    (P.isLaneBall_idBall_whiskerLeft hglyph f' Y)
  rw [StepSequence.nil_comp Y] at H
  refine Eq.subst (motive := fun s => P.IsLaneBall X Y s (crossingShare X Y false)
    (crossingShare X Y false)) (P.hcomp_idBall hglyph _ _) ?_
  have lX := StepSequence.length_gens_box_nil X g
  refine H.congr (fun l hl t => ?_) fun l hl t => ?_
  all_goals
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp only [crossingShare, laneLength, one_ne_zero, if_true, if_false, Bool.false_eq_true,
        StepSequence.gens, List.length_nil, stepShare_zero, lX, sub_zero, zero_add, add_zero]

include hglyph in
/-- The product ball of the back factor before the front one is a lane ball. -/
theorem isLaneBall_idBall_backFirst (X : StepSequence G f f') (Y : StepSequence G g g') :
    P.IsLaneBall X Y (P.idBall ((StepSequence.box (.nil (f := f)) Y).comp
        (X.box (.nil (f := g'))))).toHom
      (crossingShare X Y true) (crossingShare X Y true) := by
  have H := (P.isLaneBall_idBall_whiskerLeft hglyph f Y).hcomp hglyph
    (P.isLaneBall_idBall_whiskerRight hglyph X g')
  rw [StepSequence.nil_comp X] at H
  refine Eq.subst (motive := fun s => P.IsLaneBall X Y s (crossingShare X Y true)
    (crossingShare X Y true)) (P.hcomp_idBall hglyph _ _) ?_
  have lY := StepSequence.length_gens_nil_box f Y
  refine H.congr (fun l hl t => ?_) fun l hl t => ?_
  all_goals
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp only [crossingShare, laneLength, one_ne_zero, if_true, if_false,
        StepSequence.gens, List.length_nil, stepShare_zero, lY, sub_zero, zero_add, add_zero]

variable {P} {X : StepSequence G f f'} {Y : StepSequence G g g'}

include hglyph in
/-- A lane ball with the shares of the crossing read downwards is inverse to the crossing. -/
theorem IsLaneBall.crossing_inverse
    {t : 𝟙_ (DefectObj D) ⟶ P.sphere
      ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))
      ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))}
    (ht : P.IsLaneBall X Y t (crossingShare X Y true) (crossingShare X Y false)) :
    (λ_ _).inv ≫ ((P.crossing X Y).toHom ⊗ₘ t) ≫ (P.vcomp _ _ _).toHom =
        (P.idBall ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))).toHom ∧
      (λ_ _).inv ≫ (t ⊗ₘ (P.crossing X Y).toHom) ≫ (P.vcomp _ _ _).toHom =
        (P.idBall ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))).toHom :=
  ⟨IsLaneBall.eq (IsLaneBall.vcomp hglyph (P.isLaneBall_crossing hglyph X Y) ht)
      (P.isLaneBall_idBall_frontFirst hglyph X Y),
    IsLaneBall.eq (IsLaneBall.vcomp hglyph ht (P.isLaneBall_crossing hglyph X Y))
      (P.isLaneBall_idBall_backFirst hglyph X Y)⟩

end Presentation

end DefectTQFT

end
