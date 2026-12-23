import Canon.Lemmas.CobordismGeneral.Rotation.Circle
import Canon.Lemmas.CobordismGeneral.Rotation.Disc

/-!
# The graph of the circle framed by the plane

The surface of the constant profile `1/16` is the framed circle of the arcs: its graph over any
intervals which cut it transversally is `circleGraph`. Hence a part of the circle on which one
arc goes round is the tuple of that arc.

## Main results

* `CobordismGeneral.Rotation.turnObject_graph`: the surface of the constant profile is the circle.
* `CobordismGeneral.Rotation.cutCircle_graph`: the cut circle is the framed circle.
* `CobordismGeneral.Rotation.cutCircle_reindex_eq_tuple`: a part of the cut circle as one arc.
-/

open CategoryTheory Bundle HigherBord

noncomputable section

namespace CobordismGeneral.Rotation

variable {n : ℕ} {k : Fin (n + 2) → ℕ} {I : ∀ i : Fin (n + 2), IntSimplex (k i) 0}

/-- The frame of the plane at a point of the circle is the value of the framing of the circle. -/
theorem planeFrame_eq_circleValue (p u : (Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) :
    planeFrame p u = circleValue (p.1 0) p.2 (u.1 0) u.2 := by
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> ring

/-- **The surface of the constant profile `1/16` is the framed circle.** -/
theorem turnObject_graph (h : IsTurnSurface (fun _ => (1 / 16 : ℝ)) I) (β : Fin 1) :
    (turnObject h).1.2 β = circleGraph I := by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  ext z
  rw [mem_turnObject, mem_circleGraph_iff]
  simp only [planeFrame_eq_circleValue, deriv_const', zero_mul, sub_zero, sub_eq_zero]

/-- The cut circle has the graph of the framed circle over its intervals. -/
theorem cutCircle_graph (n : ℕ) (β : Fin 1) :
    (cutCircle n).1.2 β = circleGraph (cutIntervals n 0) :=
  turnObject_graph (isTurnSurface_cutCircle n) β

/-- A part of the cut circle which one arc goes round is the tuple of that arc. -/
theorem cutCircle_reindex_eq_tuple (n : ℕ) {k' : Fin (n + 2) → ℕ}
    (g : ∀ i : Fin (n + 2), Fin (k' i + 1) →o Fin (cutLevel n i + 1))
    (A : ArcFamily (fun i => (cutIntervals n 0 i).reindex (g i)) 2)
    (hA : A.graph = circleGraph fun i => (cutIntervals n 0 i).reindex (g i))
    (hd : ArcFamily.AreDisjoint fun _ : Fin 1 => A) :
    (cutCircle n).reindex g = ArcFamily.tuple (fun _ : Fin 1 => A) hd :=
  reindex_eq_tuple (cutCircle_graph n) g A hA hd

end CobordismGeneral.Rotation

end
