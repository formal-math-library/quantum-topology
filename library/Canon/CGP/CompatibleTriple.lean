/-
Compatible triples of Costantino, Geer and Patureau-Mirand: a ribbon graph in a 3-manifold
coloured by weight modules, with a cohomology class of its complement.
-/
import Canon.RibbonGraph.Meridian
import Canon.AlgebraicTopology.RelativePath
import Canon.FundamentalGroup.FreeLoop
import Canon.QuantumGroup.UnrolledTensor

/-!
# Compatible triples

Let `T` be a ribbon graph in an oriented 3-manifold `M`, coloured by the weight modules of the
unrolled quantum group of `sl(2)`, and let `ω` be a class in `H¹(M ∖ T; ℂ/2ℤ)`.  The triple
`(M, T, ω)` is compatible when the colour of every edge of `T` is homogeneous, of the degree
that `ω` takes on the meridians of the edge.

## Main definitions

* `CGP.IsCompatible r T w`: the triple `(M, T, w)` is compatible.
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The triple `(M, T, w)` is compatible, for a ribbon graph `T` in the oriented manifold `M`
coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` and a
class `w` of `H¹(M ∖ T; ℂ/2ℤ)`: for every edge `e` of `T` its colour `X` is homogeneous of
degree `w(m_e)`, the value of `w` on a meridian `m_e` of this edge.  The meridian bounds a disc
whose intersection number with the directed edge is `+1`, and the condition is asked of every
meridian of every edge.  The degree of a colour thus refers to the direction of its edge: for
the edge with the opposite direction the class takes the opposite value on the meridians.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: singular cohomology of the complement, valued on a curve by a cocycle on the simplex running once around it; meridians follow the right-hand rule about the directed edge, all are asked; any oriented manifold and any r ≠ 0 are allowed (the sources: compact, dimension 3). -/
def IsCompatible (r : ℕ) [NeZero r] (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∀ (e : Set M) (X : WeightModuleB r), T.IsEdge e X →
    ∀ μ : C(Circle, ↥(T.support)ᶜ), T.IsMeridian e μ →
      WeightModuleB.hasDegree r
        (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w)
        X

end CGP
