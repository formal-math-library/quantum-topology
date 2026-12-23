import Canon.Lemmas.DefectTQFT.Gray.Crossing.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Columns
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Stack
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws
import Canon.Lemmas.DefectTQFT.Gray.ZorroDrawing

/-!
# Laws of the crossing

The crossing with an empty sequence is an identity, and the crossing of a composite is the
vertical composite of two horizontal composites of crossings with identities: all these balls are
lane balls with the same shares.

## Main results

* `DefectTQFT.Presentation.crossing_nil_left`, `DefectTQFT.Presentation.crossing_nil_right`,
  `DefectTQFT.Presentation.crossing_comp_left`, `DefectTQFT.Presentation.crossing_comp_right`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' f'' : SurfaceWord A.data a b} {g g' g'' : SurfaceWord A.data b c}

theorem StepSequence.length_gens_box_nil (X : StepSequence G f f') (g : SurfaceWord A.data b c) :
    (X.box (.nil (f := g))).gens.length = X.gens.length :=
  StepSequence.length_gens_whiskerRight g X

theorem StepSequence.length_gens_nil_box (f : SurfaceWord A.data a b) (Y : StepSequence G g g') :
    (StepSequence.box (.nil (f := f)) Y).gens.length = Y.gens.length :=
  (congrArg (fun Z : StepSequence G (f.comp g) (f.comp g') => Z.gens.length)
    (StepSequence.nil_box f Y)).trans (StepSequence.length_gens_whiskerLeft f Y)

namespace Presentation

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The crossing with an empty front sequence is an identity. -/
theorem crossing_nil_left (f : SurfaceWord A.data a b) (Y : StepSequence G g g')
    (e : P.sphere ((StepSequence.box (.nil (f := f)) (.nil (f := g))).comp
        (StepSequence.box (.nil (f := f)) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp
          (StepSequence.box (.nil (f := f)) (.nil (f := g')))) =
      P.sphere (StepSequence.box (.nil (f := f)) Y) (StepSequence.box (.nil (f := f)) Y)) :
    (P.crossing (.nil (f := f)) Y).toHom ≫ eqToHom e =
      (P.idBall (StepSequence.box (.nil (f := f)) Y)).toHom := by
  refine IsLaneBall.eq
    ((P.isLaneBall_crossing hglyph (.nil (f := f)) Y).cast
      (StepSequence.nil_comp (StepSequence.box (.nil (f := f)) Y)) rfl e)
    ((P.isLaneBall_idBall_whiskerLeft hglyph f Y).congr (fun l hl t => ?_) fun l hl t => ?_)
  all_goals
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp [crossingShare, laneLength, StepSequence.gens, stepShare_zero]

include hglyph in
/-- The crossing with an empty back sequence is an identity. -/
theorem crossing_nil_right (X : StepSequence G f f') (g : SurfaceWord A.data b c)
    (e : P.sphere ((X.box (.nil (f := g))).comp
        (StepSequence.box (.nil (f := f')) (.nil (f := g))))
        ((StepSequence.box (.nil (f := f)) (.nil (f := g))).comp (X.box (.nil (f := g)))) =
      P.sphere (X.box (.nil (f := g))) (X.box (.nil (f := g)))) :
    (P.crossing X (.nil (f := g))).toHom ≫ eqToHom e =
      (P.idBall (X.box (.nil (f := g)))).toHom := by
  refine IsLaneBall.eq
    ((P.isLaneBall_crossing hglyph X (.nil (f := g))).cast rfl
      (StepSequence.nil_comp (X.box (.nil (f := g)))) e)
    ((P.isLaneBall_idBall_whiskerRight hglyph X g).congr (fun l hl t => ?_) fun l hl t => ?_)
  all_goals
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp [crossingShare, laneLength, StepSequence.gens, stepShare_zero]

include hglyph in
/-- The crossing of a composite front sequence. -/
theorem crossing_comp_left (X : StepSequence G f f') (X' : StepSequence G f' f'')
    (Y : StepSequence G g g')
    (e : P.sphere (((X.comp X').box (.nil (f := g))).comp (StepSequence.box (.nil (f := f'')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp ((X.comp X').box (.nil (f := g')))) =
      P.sphere
        ((X.box (.nil (f := g))).comp
          ((X'.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f'')) Y)))
        (((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))).comp
          (X'.box (.nil (f := g')))))
    (e' : P.sphere
        (((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y)).comp
          (X'.box (.nil (f := g'))))
        (((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))).comp
          (X'.box (.nil (f := g')))) =
      P.sphere
        ((X.box (.nil (f := g))).comp
          ((StepSequence.box (.nil (f := f')) Y).comp (X'.box (.nil (f := g')))))
        (((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))).comp
          (X'.box (.nil (f := g'))))) :
    (P.crossing (X.comp X') Y).toHom ≫ eqToHom e =
      (λ_ _).inv ≫
        (((λ_ _).inv ≫ ((P.idBall (X.box (.nil (f := g)))).toHom ⊗ₘ (P.crossing X' Y).toHom) ≫
            (P.hcomp _ _ _ _).toHom) ⊗ₘ
          ((λ_ _).inv ≫ ((P.crossing X Y).toHom ⊗ₘ (P.idBall (X'.box (.nil (f := g')))).toHom) ≫
            (P.hcomp _ _ _ _).toHom ≫ eqToHom e')) ≫
        (P.vcomp _ _ _).toHom := by
  have H₁ := (P.isLaneBall_idBall_whiskerRight hglyph X g).hcomp hglyph
    (P.isLaneBall_crossing hglyph X' Y)
  rw [StepSequence.nil_comp Y] at H₁
  have H₂ := ((P.isLaneBall_crossing hglyph X Y).hcomp hglyph
    (P.isLaneBall_idBall_whiskerRight hglyph X' g')).cast (StepSequence.comp_assoc _ _ _) rfl e'
  simp only [Category.assoc] at H₂
  have lX := fun (k : SurfaceWord A.data b c) => StepSequence.length_gens_box_nil X k
  have lY := fun (k : SurfaceWord A.data a b) => StepSequence.length_gens_nil_box k Y
  refine IsLaneBall.eq
    (((P.isLaneBall_crossing hglyph (X.comp X') Y).cast
      ((congrArg (fun Z => StepSequence.comp Z (StepSequence.box (.nil (f := f'')) Y))
        (StepSequence.box_comp_nil X X' g)).trans (StepSequence.comp_assoc _ _ _))
      ((congrArg (StepSequence.comp (StepSequence.box (.nil (f := f)) Y))
        (StepSequence.box_comp_nil X X' g')).trans (StepSequence.comp_assoc _ _ _).symm) e).congr
      (fun l hl t => ?_) fun l hl t => ?_)
    (IsLaneBall.vcomp hglyph (H₁.congr (fun _ _ _ => rfl) fun l hl t => ?_)
      (H₂.congr (fun _ _ _ => rfl) fun _ _ _ => rfl))
  all_goals
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp only [crossingShare, laneLength, StepSequence.length_gens_comp, lX, lY, one_ne_zero,
        if_true, if_false, Bool.false_eq_true, StepSequence.gens, List.length_nil, stepShare_zero,
        stepShare_add, sub_zero, zero_add, add_zero, Nat.cast_add, sub_add_eq_sub_sub,
        sub_right_comm _ (Y.gens.length : ℝ)]

include hglyph in
/-- The crossing of a composite back sequence. -/
theorem crossing_comp_right (X : StepSequence G f f') (Y : StepSequence G g g')
    (Y' : StepSequence G g' g'')
    (e : P.sphere ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) (Y.comp Y')))
        ((StepSequence.box (.nil (f := f)) (Y.comp Y')).comp (X.box (.nil (f := g'')))) =
      P.sphere
        (((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y)).comp
          (StepSequence.box (.nil (f := f')) Y'))
        ((StepSequence.box (.nil (f := f)) Y).comp
          ((StepSequence.box (.nil (f := f)) Y').comp (X.box (.nil (f := g''))))))
    (e' : P.sphere
        ((StepSequence.box (.nil (f := f)) Y).comp
          ((X.box (.nil (f := g'))).comp (StepSequence.box (.nil (f := f')) Y')))
        ((StepSequence.box (.nil (f := f)) Y).comp
          ((StepSequence.box (.nil (f := f)) Y').comp (X.box (.nil (f := g''))))) =
      P.sphere
        (((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))).comp
          (StepSequence.box (.nil (f := f')) Y'))
        ((StepSequence.box (.nil (f := f)) Y).comp
          ((StepSequence.box (.nil (f := f)) Y').comp (X.box (.nil (f := g'')))))) :
    (P.crossing X (Y.comp Y')).toHom ≫ eqToHom e =
      (λ_ _).inv ≫
        (((λ_ _).inv ≫ ((P.crossing X Y).toHom ⊗ₘ
            (P.idBall (StepSequence.box (.nil (f := f')) Y')).toHom) ≫
            (P.hcomp _ _ _ _).toHom) ⊗ₘ
          ((λ_ _).inv ≫ ((P.idBall (StepSequence.box (.nil (f := f)) Y)).toHom ⊗ₘ
            (P.crossing X Y').toHom) ≫ (P.hcomp _ _ _ _).toHom ≫ eqToHom e')) ≫
        (P.vcomp _ _ _).toHom := by
  have H₁ := (P.isLaneBall_crossing hglyph X Y).hcomp hglyph
    (P.isLaneBall_idBall_whiskerLeft hglyph f' Y')
  have H₂ := ((P.isLaneBall_idBall_whiskerLeft hglyph f Y).hcomp hglyph
    (P.isLaneBall_crossing hglyph X Y')).cast (StepSequence.comp_assoc _ _ _).symm rfl e'
  rw [StepSequence.nil_comp X] at H₂
  simp only [Category.assoc] at H₂
  have lX := fun (k : SurfaceWord A.data b c) => StepSequence.length_gens_box_nil X k
  have lY := fun (k : SurfaceWord A.data a b) => StepSequence.length_gens_nil_box k Y
  refine IsLaneBall.eq
    (((P.isLaneBall_crossing hglyph X (Y.comp Y')).cast
      ((congrArg (StepSequence.comp (X.box (.nil (f := g))))
        (StepSequence.box_nil_comp f' Y Y')).trans (StepSequence.comp_assoc _ _ _).symm)
      ((congrArg (fun Z => StepSequence.comp Z (X.box (.nil (f := g''))))
        (StepSequence.box_nil_comp f Y Y')).trans (StepSequence.comp_assoc _ _ _)) e).congr
      (fun l hl t => ?_) fun l hl t => ?_)
    (IsLaneBall.vcomp hglyph (H₁.congr (fun _ _ _ => rfl) fun l hl t => ?_)
      (H₂.congr (fun _ _ _ => rfl) fun _ _ _ => rfl))
  all_goals
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp only [crossingShare, laneLength, StepSequence.length_gens_comp, lX, lY, one_ne_zero,
        if_true, if_false, Bool.false_eq_true, StepSequence.gens, List.length_nil, stepShare_zero,
        stepShare_add, sub_zero, zero_add, add_zero, Nat.cast_add, sub_add_eq_sub_sub,
        sub_right_comm _ (Y.gens.length : ℝ)]

end Presentation

end DefectTQFT

end
