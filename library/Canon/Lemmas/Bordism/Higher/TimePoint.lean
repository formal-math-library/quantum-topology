import Canon.Lemmas.Bordism.Higher.ClosedFamilySimplex

/-!
# The points of the extended simplex as times

## Main results

* `HigherBord.timePoint_injective`: a point is the point of one time.
* `HigherBord.timePoint_const_eq_vertex`: the times of the vertices of the interval.
-/

namespace HigherBord

/-- A time is determined by the point of the extended simplex. -/
theorem timePoint_injective {l : ℕ} : Function.Injective (timePoint (l := l)) := fun a b h =>
  funext fun i => by simpa [timePoint] using congrFun (congrArg Subtype.val h) i.succ

/-- The extended simplex of dimension zero is the point of the only time. -/
theorem eq_timePoint_zero (s : ExtSimplex 0) : s = timePoint (0 : Fin 0 → ℝ) :=
  (timePoint_tail s).symm.trans (congrArg timePoint (Subsingleton.elim _ _))

/-- The time of a vertex of the interval. -/
theorem timePoint_const_eq_vertex (b : Fin 2) :
    timePoint (fun _ : Fin 1 => ((b : ℕ) : ℝ)) = ExtSimplex.vertex b := by
  rw [← timePoint_tail (ExtSimplex.vertex b)]
  refine congrArg timePoint (funext fun k => ?_)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  fin_cases b <;> simp [ExtSimplex.vertex]

end HigherBord
