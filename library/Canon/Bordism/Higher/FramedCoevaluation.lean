/-
The coevaluation of a framed square in the framed bordism 2-category.
-/
import Canon.Lemmas.Bordism.Higher.FramedStrip

/-!
# The coevaluation of a square with a framing

An object of the 2-dimensional framed bordisms of Calaque and Scheimbauer is, up to homotopy, a
square with a framing `F`, and its dual is the same square with the opposite framing.  This file
gives the coevaluation between them, the folded strip whose framing turns through a half turn
against the sense of the evaluation.  For the standard framing it is the strip `coev(-1)` of
`Canon.Bordism.Higher.FoldedStrip`.

## Main definitions

* `HigherBord.PBordFrGamma.coevaluationAt F`: the coevaluation at the framed square, a cell of
  multi-index `(1, 0)`.
-/

open CategoryTheory Opposite Simplicial

open scoped Real

noncomputable section

namespace HigherBord

/-- The coevaluation of the object `M` given by the open square with a framing `F`, a continuous
family of invertible matrices over it: a 1-morphism from the empty manifold to `M ⊔ M^∨`, a
vertex of the level `(1, 0)` of the space of 2-framed bordisms, with the intervals
`[0, 1/4] ≤ [3/4, 1]` in the first direction and `[0, 1]` in the second.

Its manifold is the cup-shaped strip `x = 1 - 2 h (1 - h)` over the square, folded once at
`h = 1/2`; over the first interval it is empty and over the last one it has two sheets.  Its
framing at a point over `(x, y)` is `F (x, y) R(π - π u) (-w dh, dy)`, with `R` the
counterclockwise rotation, `w = max |2 - 4 h| 1` and `u` increasing from `0` to `1` as `h` goes
down from `3/4` to `1/4`.  Thus over the last interval the upper sheet is `M^∨`, framed by
`F (dx, -dy)`, the lower one is `M`, framed by `F (dx, dy)`, and from the one to the other the
framing turns through a half turn, against the sense of the evaluation.

See more: calaque-scheimbauer-infinity-n-cobordisms p.71
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.71
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: the opposite framing is F after a reflection, F(dx, -dy). The sense is counterclockwise for the image of (tangent, normal) before F, the strip run from the dual to M: there ev turns by +π from M to the dual, coev by -π. A cell of the spaces completed to Bord_2^fr, as in the source. -/
def PBordFrGamma.coevaluationAt (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) :
    (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌ :=
  ⟨(stripIntervals, fun _ =>
      (StrSimplex.levelSurface stripIntervals (foldQuadric 2 0 1 0)
        (isCutSurface_strip (Or.inl rfl))
        (fun p => framedStripForm F (stripCoord p) (π - π * stripTurn (1 - p.1.1 0))
          (-stripSpeed (p.1.1 0)))
        (fun _ _ hu hL => framedStripForm_eq_zero F (neg_ne_zero.2 (stripSpeed_pos _).ne') hu hL)
        (continuous_framedStripForm F (θ := fun h => π - π * stripTurn (1 - h))
          (w := fun h => -stripSpeed h)
          (continuous_const.sub (continuous_const.mul
            (continuous_stripTurn.comp (continuous_const.sub continuous_id))))
          continuous_stripSpeed.neg)).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end HigherBord
