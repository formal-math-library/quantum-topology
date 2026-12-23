/-
Homology classes between generators of a bordered Heegaard diagram.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.BorderedFloer.AnalyticDiagram

/-!
# Homology classes of a bordered Heegaard diagram

Let `Σ̄` be the compact surface with boundary of a bordered Heegaard diagram, with its α-curves,
β-circles and basepoint `z` on the boundary.  The homology classes from a generator `x` to a
generator `y` are the classes of `Σ̄ × [0, 1] × [-2, 2]` relative to
`(α × 1 ∪ β × 0 ∪ (∂Σ̄ - z) × [0, 1]) × [-2, 2]` and the strips `x × [0, 1] × -2` and
`y × [0, 1] × 2`, whose boundary is the fundamental class of these strips.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram.CompactSurface`: the surface `Σ̄`.
* `BorderedFloer.AnalyticBorderedDiagram.homologyClasses x y`: the set `π₂(x, y)`.
-/

open AlgebraicTopology Set Metric
open scoped unitInterval

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The compact surface `Σ̄` with boundary: the filled surface without an open disc around the
puncture. -/
abbrev CompactSurface : Type :=
  ((H.endChart.symm '' ball 0 (1 / 2))ᶜ : Set H.Surface)

/-- The product `Σ̄ × [0, 1] × [-2, 2]`. -/
abbrev ThickSurface : Type :=
  (H.CompactSurface × I) × Icc (-2 : ℝ) 2

/-- The boundary circle of `Σ̄`. -/
def boundaryCircle : Set H.Surface :=
  H.endChart.symm '' sphere 0 (1 / 2)

/-- The basepoint `z` on the boundary circle, in the direction of the positive real axis. -/
def basepoint : H.Surface :=
  H.endChart.symm (1 / 2)

/-- The subset `S_α ∪ S_β ∪ S_∂` of `Σ̄ × [0, 1]`, that is, `α × 1 ∪ β × 0 ∪ (∂Σ̄ - z) × [0, 1]`. -/
def sides : Set (H.CompactSurface × I) :=
  {v | (v.1 : H.Surface) ∈ H.alphaSet ∧ v.2 = 1 ∨ (v.1 : H.Surface) ∈ H.betaSet ∧ v.2 = 0 ∨
    (v.1 : H.Surface) ∈ H.boundaryCircle \ {H.basepoint}}

/-- The subset `(S_α ∪ S_β ∪ S_∂) × [-2, 2] ∪ x × [0, 1] × -2 ∪ y × [0, 1] × 2` of
`Σ̄ × [0, 1] × [-2, 2]`. -/
def classBoundary (x y : H.Generator) : Set H.ThickSurface :=
  H.sides ×ˢ univ ∪ {v | (v.1.1 : H.Surface) ∈ x.1 ∧ (v.2 : ℝ) = -2} ∪
    {v | (v.1.1 : H.Surface) ∈ y.1 ∧ (v.2 : ℝ) = 2}

/-- The strip `a × [0, 1] × t`, as a singular simplex from `a × 0 × t` to `a × 1 × t`. -/
def strip (a : H.CompactSurface) (t : Icc (-2 : ℝ) 2) :
    C(stdSimplex ℝ (Fin 2), H.ThickSurface) :=
  ⟨fun v => ((a, stdSimplexHomeomorphUnitInterval v), t), by fun_prop⟩

/-- The set `π₂(x, y)` of the *homology classes* from the generator `x` to the generator `y`: the
relative classes of `Σ̄ × [0, 1] × [-2, 2]` whose boundary, once the part of the boundary over
`S_α ∪ S_β ∪ S_∂` is collapsed, is the fundamental class of the strips over `x` and `y`.  With these
signs the boundary along the α-curves runs from `x` to `y`. -/
def homologyClasses (x y : H.Generator) :
    Set (relativeHomology ℤ univ (H.classBoundary x y) (subset_univ _) 2) :=
  {B | (relativeHomology.fromAbsolute ℤ (H.classBoundary x y) (H.sides ×ˢ univ)
      (subset_union_left.trans subset_union_left) 1).hom
        ((relativeHomology.boundary ℤ univ (H.classBoundary x y) (subset_univ _) 1).hom B) =
    ∑ᶠ (a : H.CompactSurface) (_ : (a : H.Surface) ∈ x.1),
      relativeHomology.ofSimplex ℤ (H.classBoundary x y) (H.sides ×ˢ univ)
        (subset_union_left.trans subset_union_left) 1 (H.strip a ⟨-2, by norm_num⟩) -
    ∑ᶠ (a : H.CompactSurface) (_ : (a : H.Surface) ∈ y.1),
      relativeHomology.ofSimplex ℤ (H.classBoundary x y) (H.sides ×ˢ univ)
        (subset_union_left.trans subset_union_left) 1 (H.strip a ⟨2, by norm_num⟩)}

/-- The part `α ∪ β ∪ ∂Σ̄` of the surface `Σ̄`. -/
def compactCurves : Set H.CompactSurface :=
  {a | (a : H.Surface) ∈ H.alphaSet ∪ H.betaSet ∪ H.boundaryCircle}

variable {H}

/-- The projection to `Σ̄` carries `classBoundary` to the curves. -/
theorem mapsTo_compactCurves (x y : H.Generator) :
    MapsTo (ContinuousMap.fst.comp ContinuousMap.fst) (H.classBoundary x y) H.compactCurves := by
  rintro v ((⟨h | h | h, -⟩ | h) | h)
  · exact Or.inl (Or.inl h.1)
  · exact Or.inl (Or.inr h.1)
  · exact Or.inr h.1
  · exact Or.inl (Or.inr (x.2.1 h.1).2)
  · exact Or.inl (Or.inr (y.2.1 h.1).2)

end BorderedFloer.AnalyticBorderedDiagram
