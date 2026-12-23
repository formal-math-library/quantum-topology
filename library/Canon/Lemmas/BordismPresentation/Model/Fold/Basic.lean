/-
Folds of products of a surface with the segment.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Folds

For a bordism `S` from `M` to `N` and a bordism `S'` from `N` to `M` with a map of points
`r : S → S'`, a *fold* is a bordism from the cylinder over `M` to the gluing of `S` and `S'`
which is a quotient of `[0, 1] × S`: the two ends `{0} × S` and `{1} × S` become the two halves
of the target, the segments over the outgoing end of `S` are collapsed, and the segment over a
point of the incoming end runs down one side, along the source and up the other side.  A *cofold*
is the same with the roles of the two ends and of source and target exchanged, a bordism from the
gluing of `S'` and `S` to the cylinder over `N`.  They are the unit and the counit of the
adjunction of a surface with its reverse.

## Main definitions

* `BordismPresentation.Fold.IsFoldMap r W q`: `q` presents `W` as a fold.
* `BordismPresentation.Fold.IsCofoldMap r W q`: `q` presents `W` as a cofold.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Fold

/-- The point `0` of the segment. -/
abbrev left : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- The point `1` of the segment. -/
abbrev right : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- The first quarter of the segment, run backwards: `u ↦ (1 - u) / 4`. -/
def downArm (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 - (u : ℝ)) / 4, by constructor <;> linarith [u.2.1, u.2.2]⟩

/-- The middle half of the segment: `u ↦ 1 / 4 + u / 2`. -/
def bottomArm (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 / 4 + (u : ℝ) / 2, by constructor <;> linarith [u.2.1, u.2.2]⟩

/-- The last quarter of the segment: `u ↦ (3 + u) / 4`. -/
def upArm (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(3 + (u : ℝ)) / 4, by constructor <;> linarith [u.2.1, u.2.2]⟩

/-- The first quarter of the segment: `u ↦ u / 4`. -/
def lowArm (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(u : ℝ) / 4, by constructor <;> linarith [u.2.1, u.2.2]⟩

/-- The last quarter of the segment, run backwards: `u ↦ 1 - u / 4`. -/
def highArm (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - (u : ℝ) / 4, by constructor <;> linarith [u.2.1, u.2.2]⟩

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}

/-- The map `q` presents `W` as a *fold* of `S` and `S'`, whose points are matched by `r`: a
continuous surjection from `[0, 1] × S`, injective but for the segments over the outgoing end,
which it collapses, carrying `{0} × S` and `{1} × S` to the halves of the target and the quarters
of the segments over the incoming end to the incoming side, the source and the outgoing side. -/
structure IsFoldMap (r : S.carrier → S'.carrier)
    (W : TwoBordism (BordismB.cylinder M) (glue S S'))
    (q : Icc (0 : ℝ) 1 × S.carrier → W.carrier) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  eq_iff : ∀ a b, q a = q b ↔
    a = b ∨ ∃ y, a.2 = S.outCollar (halfLineMk 0, y) ∧ b.2 = S.outCollar (halfLineMk 0, y)
  target_left : ∀ p, q (left, p) = W.targetCollar (halfLineMk 0, glueL S S' p)
  target_right : ∀ p, q (right, p) = W.targetCollar (halfLineMk 0, glueR S S' (r p))
  inSide : ∀ u x, q (downArm u, S.inCollar (halfLineMk 0, x)) =
    W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))
  source : ∀ u x, q (bottomArm u, S.inCollar (halfLineMk 0, x)) =
    W.sourceCollar (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))
  outSide : ∀ u x, q (upArm u, S.inCollar (halfLineMk 0, x)) =
    W.outCollar (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))

/-- The map `q` presents `W` as a *cofold* of `S'` and `S`, whose points are matched by `r`: a
continuous surjection from `[0, 1] × S`, injective but for the segments over the incoming end,
which it collapses, carrying `{0} × S` and `{1} × S` to the halves of the source and the quarters
of the segments over the outgoing end to the incoming side, the target and the outgoing side. -/
structure IsCofoldMap (r : S.carrier → S'.carrier)
    (W : TwoBordism (glue S' S) (BordismB.cylinder N))
    (q : Icc (0 : ℝ) 1 × S.carrier → W.carrier) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  eq_iff : ∀ a b, q a = q b ↔
    a = b ∨ ∃ x, a.2 = S.inCollar (halfLineMk 0, x) ∧ b.2 = S.inCollar (halfLineMk 0, x)
  source_left : ∀ p, q (left, p) = W.sourceCollar (halfLineMk 0, glueL S' S (r p))
  source_right : ∀ p, q (right, p) = W.sourceCollar (halfLineMk 0, glueR S' S p)
  inSide : ∀ u y, q (lowArm u, S.outCollar (halfLineMk 0, y)) =
    W.inCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))
  target : ∀ u y, q (bottomArm u, S.outCollar (halfLineMk 0, y)) =
    W.targetCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))
  outSide : ∀ u y, q (highArm u, S.outCollar (halfLineMk 0, y)) =
    W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))

end BordismPresentation.Fold
