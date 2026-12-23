/-
The crossing with surfaces behind the back sequence.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.BoxLeft
import Canon.Lemmas.DefectTQFT.Gray.Crossing.RightStrip

/-!
# Crossings in front of surfaces

A product strip on the right of a crossing is the crossing of the front sequence with the
whiskered back sequence: both are lane balls with the same shares.

## Main results

* `DefectTQFT.Presentation.crossing_box_right`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The crossing with surfaces behind the back sequence is the crossing followed by a product
strip on the right. -/
theorem Presentation.crossing_box_right (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)
    (X : StepSequence G f f') (Y : StepSequence G g g') (h : SurfaceWord A.data c d)
    (e : P.sphere (((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y)).box
          (.nil (f := h)))
        (((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))).box
          (.nil (f := h))) =
      P.sphere ((X.box (.nil (f := g.comp h))).comp
          (StepSequence.box (.nil (f := f')) (Y.box (.nil (f := h)))))
        ((StepSequence.box (.nil (f := f)) (Y.box (.nil (f := h)))).comp
          (X.box (.nil (f := g'.comp h))))) :
    (P.crossing X Y).toHom ≫ (ρ_ _).inv ≫
        (_ ◁ (P.idBall (.nil : StepSequence G h h)).toHom) ≫
        (P.box _ _ (.nil (f := h)) (.nil (f := h))).toHom ≫ eqToHom e =
      (P.crossing X (Y.box (.nil (f := h)))).toHom := by
  have ea : ∀ (u : SurfaceWord A.data a b) (v : SurfaceWord A.data b c),
      (u.comp v).comp h = u.comp (v.comp h) := fun u v => SurfaceWord.comp_assoc u v h
  have hX : ∀ v : SurfaceWord A.data b c, HEq ((X.box (.nil (f := v))).box (.nil (f := h)))
      (X.box (.nil (f := v.comp h))) := fun v =>
    StepSequence.box_assoc X (.nil (f := v)) (.nil (f := h))
  have hY : ∀ u : SurfaceWord A.data a b,
      HEq ((StepSequence.box (.nil (f := u)) Y).box (.nil (f := h)))
        (StepSequence.box (.nil (f := u)) (Y.box (.nil (f := h)))) := fun u =>
    StepSequence.box_assoc (.nil (f := u)) Y (.nil (f := h))
  have lY := StepSequence.length_gens_box_nil Y h
  refine IsLaneBall.eq ?_ (P.isLaneBall_crossing hglyph X (Y.box (.nil (f := h))))
  have hs := (((P.isLaneBall_crossing hglyph X Y).rightStrip hglyph h).cast_words (ea _ _)
    (ea _ _)
    ((heq_of_eq (StepSequence.box_comp_nil _ _ h)).trans
      (StepSequence.comp_heq (ea _ _) (ea _ _) (ea _ _) (hX _) (hY _)))
    ((heq_of_eq (StepSequence.box_comp_nil _ _ h)).trans
      (StepSequence.comp_heq (ea _ _) (ea _ _) (ea _ _) (hY _) (hX _))) e).congr
    (p' := crossingShare X (Y.box (.nil (f := h))) false)
    (q' := crossingShare X (Y.box (.nil (f := h))) true)
    (fun l _ t => by simp only [crossingShare, lY]) fun l _ t => by simp only [crossingShare, lY]
  simpa only [Category.assoc] using hs

end DefectTQFT

end
