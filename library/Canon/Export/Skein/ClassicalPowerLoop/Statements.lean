import Canon.MarkedSurface.NullSegment
import Canon.MarkedSurface.Skein
import Canon.QuantumTrace.SLn.Monodromy
import Canon.Skein.GeneralizedMarkedSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# A loop that winds along a simple loop

The statement that in the classical skein algebra such a loop is a Chebyshev polynomial in the
simple loop.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

/-- Let `S` be a compact oriented surface with finitely many marked points and `U` its interior
without them.  The loop `α` in `U` is generically immersed and has no null segment.  The loop `γ`
is generically immersed without crossings and does not contract.  If in the fundamental group of
`U` at some `x₀` the class of `α` is conjugate to the `k`-th power of that of `γ`, `k` nonzero,
then in the classical skein algebra `[α]` is the value at `[γ]` of the Chebyshev polynomial
`C_|k|`.

Catalogue: qt-thm-w-export-hasnonullsegment-mk-single-eq-chebyshev
Convention: the surface of the classical skein algebra is compact and oriented with finitely many marked points, none at all being allowed; a component enters through its own parametrisation, and homotopies take place in the interior off the marked points. -/
theorem mk_eq_chebyshev_of_conj_zpow {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (Sg : Skein.PointedSurface S) (U : Set S)
    (hU : U = (𝓡∂ 2).interior S \ (Sg.marked : Set S)) (α γ : C(AddCircle (1 : ℝ), U))
    (hα : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α))
    (hnull : MarkedSurface.HasNoNullSegment α)
    (hγ : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp γ))
    (hγe : Function.Injective γ)
    (a : Path (α 0) (α 0)) (ha : ∀ u : unitInterval, a u = α (u : ℝ))
    (b : Path (γ 0) (γ 0)) (hb : ∀ u : unitInterval, b u = γ (u : ℝ))
    (hγn : ¬ b.Homotopic (Path.refl (γ 0)))
    (x₀ : U) (p : Path x₀ (α 0)) (q : Path x₀ (γ 0)) (k : ℤ) (hk : k ≠ 0)
    (hconj : IsConj (FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧)
      (FundamentalGroup.fromPath ⟦(q.trans b).trans q.symm⟧ ^ k)) :
    MarkedSurface.SkeinAlgebra.mk (Sg.marked : Set S) (Set.range fun θ => (α θ : S)) =
      aeval (MarkedSurface.SkeinAlgebra.mk (Sg.marked : Set S) (Set.range fun θ => (γ θ : S)))
        (Chebyshev.C ℤ k.natAbs) :=
  sorry

end Export
