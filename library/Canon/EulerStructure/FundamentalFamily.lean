/-
Fundamental families of cells in a covering of a CW complex.
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Fundamental families of cells

Let `p : E → X` be a covering of a CW complex `X`.  The induced CW structure of `E` has as cells
the lifts of the cells of `X`: a cell of `E` over the cell `(n, i)` of `X` is given by a lift to
`E` of the characteristic map of that cell.  A *fundamental family* is a choice of one cell of
`E` over every cell of `X`.  Turaev uses fundamental families of cells in the maximal abelian
covering to base its cellular chain complex and to present Euler structures; the torsions of
other regular coverings use them in the same way.

## Main definitions

* `Topology.CWComplex.FundamentalFamily p`: the fundamental families of cells in `E`.
-/

universe u

namespace Topology.CWComplex

/-- A fundamental family of cells in the total space `E` of a covering `p : E → X` of a CW
complex `X`: over each cell `(n, i)` of `X` exactly one cell of `E`, given as a lift of the
characteristic map of the cell, from the closed unit ball of `Fin n → ℝ`, through `p`.  The open
cell of `E` of the family over `(n, i)` is the image under the lift of the open unit ball. -/
def FundamentalFamily {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    [cw : CWComplex (Set.univ : Set X)] (p : E → X) : Type u :=
  { lift : ∀ (n : ℕ) (_ : cell (Set.univ : Set X) n),
      C(Metric.closedBall (0 : Fin n → ℝ) 1, E) //
    IsCoveringMap p ∧ ∀ (n : ℕ) (i : cell (Set.univ : Set X) n)
      (v : Metric.closedBall (0 : Fin n → ℝ) 1), p (lift n i v) = map n i v }

namespace FundamentalFamily

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [cw : CWComplex (Set.univ : Set X)] {p : E → X}

/-- The fundamental family of cells of a covering map `p` made of the given lifts of the
characteristic maps. -/
def mk (isCoveringMap : IsCoveringMap p)
    (lift : ∀ (n : ℕ) (_ : cell (Set.univ : Set X) n),
      C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (apply_lift : ∀ (n : ℕ) (i : cell (Set.univ : Set X) n)
      (v : Metric.closedBall (0 : Fin n → ℝ) 1), p (lift n i v) = map n i v) :
    FundamentalFamily p :=
  ⟨lift, isCoveringMap, apply_lift⟩

/-- The lift of the characteristic map of each cell. -/
def lift (f : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    C(Metric.closedBall (0 : Fin n → ℝ) 1, E) :=
  f.1 n i

/-- The map of a fundamental family is a covering map. -/
theorem isCoveringMap (f : FundamentalFamily p) : IsCoveringMap p :=
  f.2.1

/-- The lift covers the characteristic map. -/
theorem apply_lift (f : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n)
    (v : Metric.closedBall (0 : Fin n → ℝ) 1) : p (f.lift n i v) = map n i v :=
  f.2.2 n i v

/-- The lifts of the family made of given lifts. -/
@[simp]
theorem lift_mk (isCoveringMap : IsCoveringMap p)
    (lift : ∀ (n : ℕ) (_ : cell (Set.univ : Set X) n),
      C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (apply_lift : ∀ (n : ℕ) (i : cell (Set.univ : Set X) n)
      (v : Metric.closedBall (0 : Fin n → ℝ) 1), p (lift n i v) = map n i v) :
    (mk isCoveringMap lift apply_lift).lift = lift :=
  rfl

/-- A fundamental family is determined by its lifts. -/
@[ext]
theorem ext {f g : FundamentalFamily p} (h : f.lift = g.lift) : f = g :=
  Subtype.ext h

end FundamentalFamily

end Topology.CWComplex
