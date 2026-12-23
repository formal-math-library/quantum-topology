/-
The crossing with surfaces in front of the front sequence.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.BoxLeft
import Canon.Lemmas.DefectTQFT.Gray.Crossing.LeftStrip

/-!
# Crossings behind surfaces

A product strip on the left of a crossing is the crossing of the whiskered front sequence with the
back one: both are lane balls with the same shares.

## Main results

* `DefectTQFT.Presentation.crossing_box_middle`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {g g' : SurfaceWord A.data b c} {h h' : SurfaceWord A.data c d}

/-- The crossing with surfaces in front of the front sequence is the crossing followed by a
product strip on the left. -/
theorem Presentation.crossing_box_middle (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)
    (f : SurfaceWord A.data a b) (Y : StepSequence G g g') (W : StepSequence G h h')
    (e : P.sphere (((StepSequence.box (.nil (f := f)) Y).box (.nil (f := h))).comp
          (StepSequence.box (.nil (f := f.comp g')) W))
        ((StepSequence.box (.nil (f := f.comp g)) W).comp
          ((StepSequence.box (.nil (f := f)) Y).box (.nil (f := h')))) =
      P.sphere (StepSequence.box (.nil (f := f))
          ((Y.box (.nil (f := h))).comp (StepSequence.box (.nil (f := g')) W)))
        (StepSequence.box (.nil (f := f))
          ((StepSequence.box (.nil (f := g)) W).comp (Y.box (.nil (f := h')))))) :
    (P.crossing (StepSequence.box (.nil (f := f)) Y) W).toHom ≫ eqToHom e =
      (P.crossing Y W).toHom ≫ (λ_ _).inv ≫
        ((P.idBall (.nil : StepSequence G f f)).toHom ▷ _) ≫
        (P.box (.nil (f := f)) (.nil (f := f)) _ _).toHom := by
  have ea : ∀ (u : SurfaceWord A.data b c) (v : SurfaceWord A.data c d),
      (f.comp u).comp v = f.comp (u.comp v) := fun u v => SurfaceWord.comp_assoc f u v
  have hY : ∀ v : SurfaceWord A.data c d,
      HEq ((StepSequence.box (.nil (f := f)) Y).box (.nil (f := v)))
        (StepSequence.box (.nil (f := f)) (Y.box (.nil (f := v)))) := fun v =>
    StepSequence.box_assoc (.nil (f := f)) Y (.nil (f := v))
  have hW : ∀ u : SurfaceWord A.data b c,
      HEq (StepSequence.box (.nil (f := f.comp u)) W)
        (StepSequence.box (.nil (f := f)) (StepSequence.box (.nil (f := u)) W)) := fun u =>
    StepSequence.box_assoc (.nil (f := f)) (.nil (f := u)) W
  have lY := StepSequence.length_gens_nil_box f Y
  refine IsLaneBall.eq
    (((P.isLaneBall_crossing hglyph (StepSequence.box (.nil (f := f)) Y) W).cast_words (ea _ _)
      (ea _ _)
      ((StepSequence.comp_heq (ea _ _) (ea _ _) (ea _ _) (hY _) (hW _)).trans
        (heq_of_eq (StepSequence.box_nil_comp f _ _).symm))
      ((StepSequence.comp_heq (ea _ _) (ea _ _) (ea _ _) (hW _) (hY _)).trans
        (heq_of_eq (StepSequence.box_nil_comp f _ _).symm)) e).congr
      (fun l _ t => ?_) fun l _ t => ?_)
    ((P.isLaneBall_crossing hglyph Y W).leftStrip hglyph f)
  all_goals simp only [crossingShare, lY]

end DefectTQFT

end
