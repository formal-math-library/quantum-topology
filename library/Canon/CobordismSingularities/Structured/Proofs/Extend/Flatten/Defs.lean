import Canon.CobordismSingularities.Structured.Bord
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand.Defs

/-!
# The identifications of one step of flattening

In a step of flattening at the radial coordinate of codimension `i₀ + 1` the coordinate of the
strata is pushed.  The identification of a deeper wall is read at the pushed vector of the link
and pushed back, along the collapsed band with the coordinate and component of the link; that of
a shallower wall is read at the pushed vector of its stratum and keeps its coordinate and
component.

## Main definitions

* `CobordismSingularities.Extend.pushPair c W a`: the push of a point and vector.
* `CobordismSingularities.Extend.deepWall c c' W d`: a deeper wall pulled back.
* `CobordismSingularities.Extend.shallowWall c W d`: a shallower wall pulled back.
* `CobordismSingularities.Extend.flatWalls W d i₀ p`: the walls after the step.
-/

open HigherBord Set Function

noncomputable section

namespace CobordismSingularities.Extend

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- A point and vector with the coordinate `c` pushed by the depth `a` and the component
multiplied by the rate. -/
def pushPair (c : ℕ) (W a : ℝ) (y : PointVector) : PointVector :=
  (update y.1 c (push W a (y.1 c)), update y.2 c (pushRate W a (y.1 c) * y.2 c))

variable (c c' : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ)

/-- The pushed coordinate. -/
@[simp]
theorem pushPair_fst_apply (a : ℝ) (y : PointVector) :
    (pushPair c W a y).1 c = push W a (y.1 c) :=
  update_self ..

/-- The scaled component. -/
@[simp]
theorem pushPair_snd_apply (a : ℝ) (y : PointVector) :
    (pushPair c W a y).2 c = pushRate W a (y.1 c) * y.2 c :=
  update_self ..

/-- The other coordinates and components stay. -/
theorem pushPair_of_ne {q : ℕ} (h : q ≠ c) (a : ℝ) (y : PointVector) :
    (pushPair c W a y).1 q = y.1 q ∧ (pushPair c W a y).2 q = y.2 q :=
  ⟨update_of_ne h .., update_of_ne h ..⟩

/-- Equal pushes with the same coordinate come from the same point and vector. -/
theorem eq_of_pushPair_eq {c : ℕ} {W a : ℝ} (hW : 0 < W) (ha : 0 ≤ a) {y y' : PointVector}
    (h : pushPair c W a y = pushPair c W a y') (h1 : y.1 c = y'.1 c) : y = y' := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> rcases eq_or_ne q c with rfl | hq
  · exact h1
  · rw [← (pushPair_of_ne c W hq a y).1, h, (pushPair_of_ne c W hq a y').1]
  · have h2 := congrArg (fun u : PointVector => u.2 q) h
    simp only [pushPair_snd_apply, h1] at h2
    exact mul_left_cancel₀ (one_pos.trans_le (one_le_pushRate hW ha _)).ne' h2
  · rw [← (pushPair_of_ne c W hq a y).2, h, (pushPair_of_ne c W hq a y').2]

/-- A point and vector of a family are pushed at their parameter. -/
theorem movePush_eq (u : FamilyVector n l) :
    movePush c W d u = (((pushPair c W (d u.1.2.2) (u.1.1, u.2.1)).1, u.1.2),
      ((pushPair c W (d u.1.2.2) (u.1.1, u.2.1)).2, u.2.2)) :=
  rfl

/-- A deeper wall after the push at the coordinate `c` of the wall and `c'` of the link: the
vectors whose pushes belong to the wall, the same in both up to the depth. -/
def deepWall (S : Set (WallGraph n l)) : Set (WallGraph n l) :=
  {w | 0 ≤ w.1.2.1 c' ∧
    ((w.1.1, pushPair c' W (d w.1.1.1.2.2) w.1.2), pushPair c W (d w.1.1.1.2.2) w.2) ∈ S ∧
    (w.1.2.1 c' ≤ d w.1.1.1.2.2 → w.2.1 c = w.1.2.1 c' ∧ w.2.2 c = w.1.2.2 c')}

/-- A shallower wall after the push at the coordinate `c`: the vectors whose pushes belong to the
wall, with the coordinate and component of the stratum. -/
def shallowWall (S : Set (WallGraph n l)) : Set (WallGraph n l) :=
  {w | 0 ≤ w.1.1.1.1 c ∧
    ((movePush c W d w.1.1, w.1.2), pushPair c W (d w.1.1.1.2.2) w.2) ∈ S ∧
    w.2.1 c = w.1.1.1.1 c ∧ w.2.2 c = w.1.1.2.1 c}

/-- The walls after the step at the codimension `i₀ + 1`. -/
def flatWalls {X : StructuredShape n k} (i₀ : Fin k) (p : X.Tuple m K l) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) : Set (WallGraph n l) :=
  if i < i₀ then shallowWall (radialCoord k i₀) W d (p.walls i j β)
  else if i₀ < i ∧ (j : ℕ) ≤ i₀ then
    deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i j β)
  else p.walls i j β

end CobordismSingularities.Extend
