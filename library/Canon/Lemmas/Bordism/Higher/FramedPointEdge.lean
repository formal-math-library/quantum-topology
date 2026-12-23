import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Tangle.Higher.Point
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Boxes as framed points

A family of boxes with the coordinates as framing is a family of framed points.  The cube from
`-3` to `-1` in every direction, the shape of the framed point of the tangles, moves smoothly to
the unit cube.

## Main definitions and results

* `HigherBord.PBordFrGamma.boxTuple`: the framed boxes as simplices of the bordisms.
* `HigherBord.PBordFrGamma.pointEdge`, with its two ends.
-/

open CategoryTheory Simplicial Opposite

namespace HigherBord

open HigherCat HigherTangle

variable {n l : ℕ}

/-- The framed boxes spanned by families of intervals, as a simplex of the bordisms with one
entry. -/
noncomputable def PBordFrGamma.boxTuple (K : Fin n → SimplexCategory)
    (J : ∀ i, IntSimplex (K i).len l) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).obj (op ⦋l⦌) :=
  ⟨(J, fun _ => (StrSimplex.box J PUnit.unit
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- Restricting framed boxes restricts their intervals. -/
theorem PBordFrGamma.boxTuple_map {m : ℕ} (K : Fin n → SimplexCategory)
    (J : ∀ i, IntSimplex (K i).len l) (f : ⦋m⦌ ⟶ ⦋l⦌) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).map f.op (boxTuple K J) =
      boxTuple K fun i => (J i).spatial f.toOrderHom :=
  Subtype.ext (Prod.ext rfl (funext fun _ => StrSimplex.preimage_graphInf_box _ _ _ _))

/-- The interval from `-3` to `-1` moving smoothly to the unit interval. -/
noncomputable def IntSimplex.toUnit : IntSimplex 0 1 where
  a _ s := 3 * Real.smoothTransition (s.1 1) - 3
  b _ s := 2 * Real.smoothTransition (s.1 1) - 1
  smooth_a _ := ⟨fun x => 3 * Real.smoothTransition (x 1) - 3,
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1))).sub
      contDiff_const, fun _ => rfl⟩
  smooth_b _ := ⟨fun x => 2 * Real.smoothTransition (x 1) - 1,
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1))).sub
      contDiff_const, fun _ => rfl⟩
  lt _ s := by linarith [Real.smoothTransition.le_one (s.1 1)]
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The edge of framed points from the cube from `-3` to `-1` to the unit cube. -/
noncomputable def PBordFrGamma.pointEdge (n : ℕ) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).obj (op ⦋1⦌) :=
  boxTuple (zeroIndex n) fun _ => IntSimplex.toUnit

/-- The edge starts at the cube from `-3` to `-1`. -/
theorem PBordFrGamma.pointEdge_δ_one (n : ℕ) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).map (SimplexCategory.δ 1).op
        (pointEdge n) = boxTuple (zeroIndex n) fun _ => standardIntervals _ 0 := by
  refine (boxTuple_map _ _ _).trans (congrArg (boxTuple _) (funext fun i => ?_))
  have h : ∀ s : ExtSimplex 0,
      (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 1 = 0 := fun s => by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    simp [SimplexCategory.δ, ExtSimplex.vertex]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [IntSimplex.spatial, IntSimplex.toUnit, standardIntervals, h]

/-- The edge ends at the standard framed point. -/
theorem PBordFrGamma.pointEdge_δ_zero (n : ℕ) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).map (SimplexCategory.δ 0).op
        (pointEdge n) = PBordFrGamma.point n := by
  refine (boxTuple_map _ _ _).trans ?_
  have h : ∀ s : ExtSimplex 0,
      (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom s).1 1 = 1 := fun s => by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    simp [SimplexCategory.δ, ExtSimplex.vertex]
  have e : (fun _ : Fin n =>
      IntSimplex.toUnit.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom) =
      fun _ => IntSimplex.unitFamily 0 0 := by
    refine funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    all_goals simp [IntSimplex.spatial, IntSimplex.toUnit, IntSimplex.unitFamily, h] <;> norm_num
  exact congrArg (boxTuple (zeroIndex n)) e

end HigherBord
