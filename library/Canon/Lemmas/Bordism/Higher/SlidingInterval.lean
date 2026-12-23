import Canon.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.ExtendedSimplex

/-!
# A sliding interval

The family of the intervals `[t, t + 1]` over the extended `1`-simplex, where `t` is the second
barycentric coordinate: a path in the space of closed intervals from `[0, 1]` to `[1, 2]`, and
an example of a family of intervals that is not constant.

## Main definitions

* `HigherBord.IntSimplex.sliding`: the family `[t, t + 1]` over `|Δ^1|_e`.
-/

namespace HigherBord

namespace IntSimplex

/-- The family of the intervals `[t, t + 1]` over the extended `1`-simplex, `t` being the
second barycentric coordinate: the interval `[0, 1]` at the vertex `0` and the interval
`[1, 2]` at the vertex `1`. -/
def sliding : IntSimplex 0 1 where
  a _ s := s.1 1
  b _ s := s.1 1 + 1
  smooth_a _ := ⟨fun x => x 1, contDiff_apply ℝ ℝ 1, fun _ => rfl⟩
  smooth_b _ := ⟨fun x => x 1 + 1, (contDiff_apply ℝ ℝ 1).add contDiff_const, fun _ => rfl⟩
  lt _ _ := lt_add_one _
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- At the vertex `0` the sliding interval starts at `0`. -/
theorem sliding_a_vertex_zero : sliding.a 0 (ExtSimplex.vertex 0) = 0 := by
  show (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0
  exact Pi.single_eq_of_ne (by decide) 1

/-- At the vertex `1` the sliding interval starts at `1`. -/
theorem sliding_a_vertex_one : sliding.a 0 (ExtSimplex.vertex 1) = 1 := by
  show (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1
  exact Pi.single_eq_same 1 1

/-- The sliding interval has length `1`. -/
theorem sliding_b (s : ExtSimplex 1) : sliding.b 0 s = sliding.a 0 s + 1 :=
  rfl

end IntSimplex

end HigherBord
