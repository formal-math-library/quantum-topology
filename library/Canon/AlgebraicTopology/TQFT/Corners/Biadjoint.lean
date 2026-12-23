import Canon.AlgebraicTopology.TQFT.Morse

open Set
open scoped Manifold ContDiff

noncomputable section


local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace Manifold

/-- The three kinds of nondegenerate critical point of a Morse function on a surface, read with
the level increasing: a circle is born, two circles merge or one splits, a circle dies.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §2, p.6,
prose.
Catalogue: qt-def-birth-death-and-saddle-point-of-a-morse-function-on-a-surfac. -/
inductive SurfaceCriticalType
  /-- The birth of a circle: a local minimum. -/
  | birth
  /-- The saddle point: circles merge or split. -/
  | saddle
  /-- The death of a circle: a local maximum. -/
  | death

namespace SurfaceCriticalType

/-- The index of the handle attached at a critical point of this kind: `0` for a birth, `1` for a
saddle, `2` for a death.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §2, p.6,
prose.
Catalogue: qt-def-birth-death-and-saddle-point-of-a-morse-function-on-a-surfac. -/
def index : SurfaceCriticalType → ℕ
  | birth => 0
  | saddle => 1
  | death => 2

end SurfaceCriticalType

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)

/-- `p` is a critical point of kind `t` of `f` on the surface `B`: the model has dimension `2`,
`f` is `C²` at `p`, `df_p = 0`, the chart Hessian at `p` is nondegenerate, and its Morse index is
`t.index`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §2, p.6,
prose.
Catalogue: qt-def-birth-death-and-saddle-point-of-a-morse-function-on-a-surfac. -/
def IsSurfaceCriticalPoint (f : B → ℝ) (t : SurfaceCriticalType) (p : B) : Prop :=
  Module.finrank ℝ EB = 2 ∧ ContMDiffAt J 𝓘(ℝ) 2 f p ∧ mfderiv J 𝓘(ℝ) f p = 0 ∧
    Function.Bijective (secondDerivInChart J f p) ∧ morseIndex J f p = t.index

end Manifold

namespace MorseDecomposition.ElementaryType

/-- The kind of the critical point of an elementary surface: the cap (`∅ → S¹`) is a birth, the
cup (`S¹ → ∅`) a death, the pants and copants saddles.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §2, p.6,
prose.
Catalogue: qt-def-birth-death-and-saddle-point-of-a-morse-function-on-a-surfac. -/
def criticalType : ElementaryType → Manifold.SurfaceCriticalType
  | cap => .birth
  | cup => .death
  | pants => .saddle
  | copants => .saddle

end MorseDecomposition.ElementaryType
