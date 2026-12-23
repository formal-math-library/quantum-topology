/-
The folded strips of the framed bordism 2-category, with the cap and the saddle between them.
-/
import Canon.Lemmas.Bordism.Higher.FoldedSurface

/-!
# Folded strips, the cap and the saddle

In the 2-dimensional framed bordisms of Calaque and Scheimbauer a point `x` is a framed square.
Here it is embedded in `ℝ × (0, 1)^2`, with coordinates `(h, x, y)`, as a graph over the square
with a framing homotopic to `(dx, dy)`; its dual `x^∨` is such a graph with a framing homotopic
to `(dx, -dy)`.  This file gives the folded strips that join the two, for every winding of the
framing, and the two surfaces that exhibit `ev(1)` as left adjoint to `coev(1)`: the cap with the
framing of the flat disc and the saddle.

All four are cut out by a quadric in `H = h - 1/2`, `X = x - 1/2`, `Y = y - 1/2`, and their
linear data are in `Canon.Lemmas.Bordism.Higher.FoldedSurface`.  They are cells of the spaces
that are completed to the bordism category, see `HigherBord.IsFramedBordismCategory`.

## Main definitions

* `HigherBord.PBordFrGamma.dualityStrips`: the pair of `α ↦ ev(α)` and `β ↦ coev(β)`, cells of
  multi-index `(1, 0)`; the helpers `evaluationStrip` and `coevaluationStrip` are its components.
* `HigherBord.PBordFrGamma.dualityCounit`: the flat cap, a cell of multi-index `(1, 1)`.
* `HigherBord.PBordFrGamma.dualityUnit`: the saddle, a cell of multi-index `(1, 1)`.
-/

open CategoryTheory Opposite Simplicial

open scoped Real

noncomputable section

namespace HigherBord

/-- The evaluation `ev(α)` for an integer `α`, a 1-morphism from the disjoint union of a framed
point and its dual to the empty manifold: a vertex of the level `(1, 0)` of the space of
2-framed bordisms, with the intervals `[0, 1/4] ≤ [3/4, 1]` in the direction `x` of the
1-morphisms and `[0, 1]` in the direction `y`.

Its manifold is the strip `x = 2 h (1 - h)` over the open square, folded once, at `h = 1/2`,
where `x = 1/2`.  So over the last interval it is empty and over the first one it consists of two
sheets.  Its framing is the map `R(α π u) (w dh, dy)`, with `R(θ)` the counterclockwise rotation
of the plane, `w = max |2 - 4 h| 1`, and `u` increasing from `0` to `1` as `h` goes from `1/4` to
`3/4`.  Thus the coordinate along the strip and the coordinate across it turn by `α π`
relative to the framing as the strip is run through from the lower sheet, framed by `(dx, dy)`
over the first interval, to the upper one, framed by `(dx, -dy)` there when `α` is odd. -/
def PBordFrGamma.evaluationStrip (α : ℤ) :
    (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌ :=
  ⟨(stripIntervals, fun _ =>
      (StrSimplex.levelSurface stripIntervals (foldQuadric (-2) 0 1 0)
        (isCutSurface_strip (Or.inr rfl))
        (fun p => stripForm (α * π * stripTurn (p.1.1 0)) (stripSpeed (p.1.1 0)))
        (fun _ _ hu hL => stripForm_eq_zero (stripSpeed_pos _).ne' hu hL)
        (continuous_stripForm (θ := fun h => α * π * stripTurn h) (w := stripSpeed)
          (continuous_const.mul continuous_stripTurn) continuous_stripSpeed)).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The coevaluation `coev(β)` for an integer `β`, a 1-morphism from the empty manifold to the
disjoint union of a framed point and its dual: a vertex of the level `(1, 0)` of the space of
2-framed bordisms, with the same intervals as the evaluation.

Its manifold is the strip `x = 1 - 2 h (1 - h)` over the open square, folded once, at `h = 1/2`.
So over the first interval it is empty and over the last one it has two sheets.  Its framing is
the map `R(π + β π u) (-w dh, dy)`, with `R` and `w` as for the evaluation and `u` increasing
from `0` to `1` as `h` goes down from `3/4` to `1/4`.  Thus the coordinates along and across the
strip turn by `β π`, in the sense used for the evaluation, as the strip is run through from the
upper sheet, framed by `(dx, -dy)` over the last interval, to the lower one, framed by `(dx, dy)`
there when `β` is odd. -/
def PBordFrGamma.coevaluationStrip (β : ℤ) :
    (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌ :=
  ⟨(stripIntervals, fun _ =>
      (StrSimplex.levelSurface stripIntervals (foldQuadric 2 0 1 0)
        (isCutSurface_strip (Or.inl rfl))
        (fun p => stripForm (π + β * π * stripTurn (1 - p.1.1 0)) (-stripSpeed (p.1.1 0)))
        (fun _ _ hu hL => stripForm_eq_zero (neg_ne_zero.2 (stripSpeed_pos _).ne') hu hL)
        (continuous_stripForm (θ := fun h => π + β * π * stripTurn (1 - h))
          (w := fun h => -stripSpeed h)
          (continuous_const.add (continuous_const.mul
            (continuous_stripTurn.comp (continuous_const.sub continuous_id))))
          continuous_stripSpeed.neg)).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The two families of strips of the framed bordisms, as the pair of `α ↦ ev(α)` and
`β ↦ coev(β)`: the evaluation and the coevaluation of a framed point and its dual, folded strips
along which the framing turns by `α π`, respectively `β π`, in one sense.

See more: calaque-scheimbauer-infinity-n-cobordisms p.71
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.71
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: x has (dx, dy), x^∨ (dx, -dy). Sense: counterclockwise for the image of (tangent, normal) under the framing, ev run from x to x^∨, coev from x^∨ to x, so ev(1), coev(1) bound the flat disc. Odd α, β are the source's; for even ones the last end is framed (-dx, dy), resp. (-dx, -dy). Cells before completion. -/
def PBordFrGamma.dualityStrips :
    (ℤ → (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌) ×
      (ℤ → (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌) :=
  (PBordFrGamma.evaluationStrip, PBordFrGamma.coevaluationStrip)

/-- The counit of the adjunction between `ev(1)` and its right adjoint `coev(1)`, a 2-morphism
from their composite, a framed circle, to the identity of the empty manifold: a vertex of the
level `(1, 1)` of the space of 2-framed bordisms, with the intervals `[0, 1/4] ≤ [3/4, 1]` in both
directions, `y` being the direction of the 2-morphisms.

Its manifold is the open cap `y = 1/2 - 2 ((h - 1/2)^2 + 9 (x - 1/2)^2)` over the square.  It is
empty over the last interval in `y` and over both intervals in `x`; its slices over the first
interval in `y` are ovals with one fold to the right, where they are the evaluation, and one to
the left, where they are the coevaluation.  The projection to the plane of `x` and `h` maps it
onto an open elliptic disc, and its framing is the pullback `(dx, dh)` of the standard framing
of this flat disc.

See more: calaque-scheimbauer-infinity-n-cobordisms p.71
See more: calaque-scheimbauer-infinity-n-cobordisms p.71
Convention: a cell before completion, its source and target being the faces over the first and last interval in y, equal to ev(1) ∘ coev(1) and to the empty bordism up to homotopy of embeddings and framings. -/
def PBordFrGamma.dualityCounit :
    (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌ :=
  ⟨(squareIntervals, fun _ =>
      (StrSimplex.levelSurface squareIntervals (foldQuadric (-2) (-18) 0 1) isCutSurface_cap
        (fun _ => flatForm)
        (fun _ _ hu hL => flatForm_eq_zero hu hL) continuous_flatForm).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The unit of the adjunction between `ev(1)` and its right adjoint `coev(1)` at the object `x`
given by the square with a framing `F`, a continuous family of invertible matrices over it: a
2-morphism from the identity of `x ⊔ x^∨` to the evaluation followed by `coev(1)`, a vertex of
the level `(1, 1)` of the space of 2-framed bordisms, with the intervals of the counit.

Its manifold is the saddle `y = 1/2 + 16 ((x - 1/2)^2 - (h - 1/2)^2)` over the square.  Over the
first interval in `y` it is a pair of sheets over the whole range of `x`, over the last one it is
a pair of folds, the left one open towards the first interval in `x` and the right one towards
the last.  The projection to the plane of `x` and `h` embeds it.  For the standard framing
`F = 1` its framing is the pullback `(dx, dh)` of the translation-invariant framing of that
plane, the one that a flat torus inherits from it: compared with the tangent of a closed curve
that winds once in the plane it makes one full turn.  So the left fold, run through from the lower
sheet to the upper one, and the right fold, run through from the upper sheet to the lower one,
both turn counterclockwise by `π`: they are `ev(1)` and `coev(1)`.  In general the framing is
followed by the matrix of `F` at the point `(x, y)` of the square, so that the lower sheet is `x`
and the upper one `x^∨`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.71
See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.71
Convention: the torus framing turning by 2π along both loops is read relative to the tangents of the loops, as the angles of ev (run from x to x^∨) and coev (run from x^∨ to x) are: on the saddle it is the flat one. x^∨ has the framing F composed with a reflection. A cell before completion; source and target are the faces over the first and last interval in y, up to homotopy. -/
def PBordFrGamma.dualityUnit (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) :
    (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌ :=
  ⟨(squareIntervals, fun _ =>
      (StrSimplex.levelSurface squareIntervals (foldQuadric (-16) 16 0 1) isCutSurface_saddle
        (fun p => framedFlatForm F (squareCoord p))
        (fun _ _ hu hL => framedFlatForm_eq_zero F hu hL)
        (continuous_framedFlatForm F)).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end HigherBord
