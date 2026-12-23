/-
The cube `[-1,1]³` with the standard pairs of end points of bottom-top tangles, after
Cheptea–Habiro–Massuyeau, A functorial LMO invariant for Lagrangian cobordisms, §2.3.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Complex.Basic

/-!
# The standard cube and its end points

The cube is `[-1,1]³`; its boundary is the model surface of genus `0`.  The first axis is drawn to
the right, the third upwards and the second away from the viewer.  On each horizontal face `n`
pairs of points `(pᵢ, qᵢ)` stand on the line of middle depth, `pᵢ` to the left of `qᵢ`, equally
spaced: they are the centres of the feet of the handles of `F_n`.  Around each there is a
parametrised disc in which a tube around a tangle ends; the foot is its unit disc.

## Main definitions

* `FiniteTypeFoundations.standardCube`: the cube.
* `FiniteTypeFoundations.facePoint`: the point with given coordinates of the top or bottom face.
* `FiniteTypeFoundations.pairPoint`: the first coordinates of the standard pairs.
* `FiniteTypeFoundations.endPoint`: the disc coordinates around the ends of the `g` top and `f`
  bottom components.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

/-- The cube `[-1,1]³`. -/
def standardCube : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1}

theorem squarePoint_mem (x y : ℝ) :
    !₂[(projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ), (projIcc (-1 : ℝ) 1 (by norm_num) y : ℝ), 0] ∈
      standardSurface 0 := by
  refine ⟨?_, ?_, by simp, Or.inl ⟨by simp, fun i => i.elim0⟩⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    exact abs_le.2 (mem_Icc.1 (Subtype.coe_prop _))

/-- The point `(x, y)` of the square `F_0`, for `x, y` in `[-1,1]`; outside this range the
coordinates are clamped to it. -/
def squarePoint (x y : ℝ) : standardSurface 0 :=
  ⟨_, squarePoint_mem x y⟩

theorem continuous_squarePoint : Continuous fun p : ℝ × ℝ => squarePoint p.1 p.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  · exact continuous_const

/-- The point `(x, y)` of the top (`true`) or bottom (`false`) face of the cube. -/
def facePoint (top : Bool) (x y : ℝ) : modelSurface 0 0 :=
  if top then modelTop 0 0 (squarePoint x y) else modelBottom 0 0 (squarePoint x y)

theorem continuous_facePoint (top : Bool) :
    Continuous fun p : ℝ × ℝ => facePoint top p.1 p.2 := by
  cases top
  · exact (modelBottom 0 0).continuous.comp continuous_squarePoint
  · exact (modelTop 0 0).continuous.comp continuous_squarePoint

/-- The height of the top (`true`) or the bottom (`false`) face. -/
def faceHeight (top : Bool) : ℝ :=
  if top then 1 else -1

/-- The first coordinate of the point `pᵢ` (`right = false`) or `qᵢ` (`right = true`) among `n`
pairs: after the stretch `x ↦ (n + 1) (x + 1) / 2` they lie at `i + 1 ∓ 1/4`. -/
def pairPoint (n : ℕ) (i : Fin n) (right : Bool) : ℝ :=
  2 * (((i : ℕ) : ℝ) + 1 + if right then 1 / 4 else -(1 / 4)) / ((n : ℝ) + 1) - 1

/-- The components of a tangle with `g` top and `f` bottom components: top ones on the left. -/
abbrev ArcIndex (g f : ℕ) : Type :=
  Fin g ⊕ Fin f

/-- Whether a component is a top one. -/
def ArcIndex.isTop {g f : ℕ} : ArcIndex g f → Bool
  | .inl _ => true
  | .inr _ => false

/-- Whether the initial (`atEnd = false`) or final (`atEnd = true`) point of a component is the
right point of its pair: a top component runs from `pⱼ` to `qⱼ` and a bottom one from `qⱼ` to
`pⱼ`. -/
def ArcIndex.rightEnd {g f : ℕ} : ArcIndex g f → Bool → Bool
  | .inl _, atEnd => atEnd
  | .inr _, atEnd => !atEnd

/-- The first coordinate of an end of a component. -/
def ArcIndex.endX {g f : ℕ} : ArcIndex g f → Bool → ℝ
  | .inl j, atEnd => pairPoint g j (ArcIndex.rightEnd (f := f) (Sum.inl j) atEnd)
  | .inr j, atEnd => pairPoint f j (ArcIndex.rightEnd (g := g) (Sum.inr j) atEnd)

/-- The half width, along the first axis, of the feet around the ends of a component. -/
def ArcIndex.footWidth {g f : ℕ} : ArcIndex g f → ℝ
  | .inl _ => 1 / (6 * ((g : ℝ) + 1))
  | .inr _ => 1 / (6 * ((f : ℝ) + 1))

/-- The disc coordinate at an end of a component of a bottom-top tangle: its unit disc is the
foot, `1` points to the viewer, against the second axis, and `i` is chosen so that the direction
of the component followed by the disc is positive: leftwards at a left point, where the component
runs downwards, rightwards at a right point, where it runs upwards. -/
def endPoint {g f : ℕ} (a : ArcIndex g f) (atEnd : Bool) (w : ℂ) : modelSurface 0 0 :=
  facePoint (ArcIndex.isTop a)
    (ArcIndex.endX a atEnd +
      ArcIndex.footWidth a * (if ArcIndex.rightEnd a atEnd then w.im else -w.im))
    (-(w.re / 12))

theorem continuous_endPoint {g f : ℕ} (a : ArcIndex g f) (atEnd : Bool) :
    Continuous (endPoint a atEnd) := by
  have h : Continuous fun w : ℂ => if ArcIndex.rightEnd a atEnd then w.im else -w.im := by
    cases ArcIndex.rightEnd a atEnd
    · exact Complex.continuous_im.neg
    · exact Complex.continuous_im
  have h' : Continuous fun w : ℂ => ((ArcIndex.endX a atEnd +
      ArcIndex.footWidth a * (if ArcIndex.rightEnd a atEnd then w.im else -w.im),
      -(w.re / 12)) : ℝ × ℝ) :=
    (continuous_const.add (continuous_const.mul h)).prodMk (Complex.continuous_re.div_const _).neg
  have h'' := (continuous_facePoint (ArcIndex.isTop a)).comp h'
  unfold endPoint
  simpa only [Function.comp_def] using h''

end FiniteTypeFoundations
