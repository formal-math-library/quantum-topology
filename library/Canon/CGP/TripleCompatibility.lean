/-
Compatible triples: a 3-manifold, a ribbon graph in it coloured by weight modules of the
unrolled quantum group of `sl(2)`, and a cohomology class of the complement of the graph whose
values on the meridians are the degrees of the colours.
-/
import Canon.CGP.CompatibleTriple

/-!
# Compatible triples

The weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` are graded by
`ℂ/2ℤ`: the piece of degree `α` consists of the modules all of whose weights lie in the class
`α`.  Let `T` be a ribbon graph in an oriented 3-manifold `M` coloured by weight modules and let
`ω` be a class of `H¹(M ∖ T; ℂ/2ℤ)`.  The triple `(M, T, ω)` is a compatible triple when the
colour of every edge `e` of `T` lies in the piece of degree `ω(m_e)`, the value of `ω` on a
meridian `m_e` of `e`.

## Main definitions

* `CGP.IsCompatibleTriple r T w`: `(M, T, w)` is a compatible triple.
-/

universe u

open scoped Manifold ContDiff

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- `(M, T, w)` is a compatible triple, for a ribbon graph `T` in the oriented manifold `M`
coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` and a
class `w` of `H¹(M ∖ T; ℂ/2ℤ)`: for every edge `e` of `T`, the colour of `e` lies in the graded
piece `C_α` of the weight modules with `α = w(m_e)`, that is, every weight of the colour, an
eigenvalue of `H`, lies in the class modulo `2ℤ` that `w` takes on a meridian `m_e` of `e`.
The meridian is oriented so that it bounds a disc which the directed edge crosses with
intersection number `+1`.

See more: bcgp-non-semisimple-tqft p.8
Convention: the condition of `CGP.IsCompatible`, with the graded piece written out by weights: the class is a singular cohomology class of the complement of the graph, and all meridians of an edge are asked; the manifold may be any oriented manifold, the source's being compact of dimension 3. -/
def IsCompatibleTriple (r : ℕ) [NeZero r] (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∀ (e : Set M) (X : WeightModuleB r) (μ : C(Circle, ↥(T.support)ᶜ)),
    T.IsEdge e X → T.IsMeridian e μ →
    ∀ lam : ℂ, Module.End.HasEigenvalue (X.obj.ρ UnrolledSl2.H) lam →
      (lam : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w

end CGP
