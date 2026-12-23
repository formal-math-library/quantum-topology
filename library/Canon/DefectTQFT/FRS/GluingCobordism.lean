import Canon.DGGPR.CobordismOperations
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Hemispheres of the round sphere

Surfaces are cut along circles and closed by hemispheres of the unit sphere of space, with a field
at the pole.

## Main definitions

* `DefectTQFT.FRS.roundSphere`, `DefectTQFT.FRS.hemisphere`, `DefectTQFT.FRS.pole`: the unit sphere,
  its two halves and their centres.
* `DefectTQFT.FRS.IsPositiveFrame o x v`: the vectors `v` at `x` are a positive basis.
-/

open scoped Manifold

noncomputable section

namespace DefectTQFT.FRS

/-- The vectors `v` at the point `x` of an oriented manifold form, in this order, a positive
basis. -/
def IsPositiveFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) {n : ℕ} (x : M)
    (v : Fin n → TangentSpace I x) : Prop :=
  ∃ (h : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
    (∀ i, b i = v (Fin.cast h i)) ∧ b.orientation = o.toFun x

/-- The unit sphere of space. -/
def roundSphere : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- The closed upper (`upper = true`) or lower hemisphere, `z ≥ 0` or `z ≤ 0`. -/
def hemisphere (upper : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ roundSphere | 0 ≤ (if upper then 1 else -1) * p.2.2}

/-- The centre of a hemisphere, `(0, 0, 1)` or `(0, 0, -1)`. -/
def pole (upper : Bool) : ℝ × ℝ × ℝ :=
  (0, 0, if upper then 1 else -1)

/-- The reflection `(x, y, z) ↦ (x, y, -z)`, which exchanges the two hemispheres. -/
def flipZ (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, -p.2.2)

end DefectTQFT.FRS

end
