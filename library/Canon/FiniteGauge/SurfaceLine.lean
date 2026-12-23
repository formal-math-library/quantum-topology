/-
The line bundle of a group 3-cocycle over the bundles on a closed oriented surface is a hermitian
line bundle over a groupoid.
-/
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.LineBundle

/-!
# The lines of a cocycle over the bundles on a closed oriented surface

The principal bundles over a space form a groupoid, and over a closed oriented surface with a
cycle that represents its fundamental class the hermitian vector spaces of
`FiniteGauge.lineBundle` are lines.  Both facts are recorded as instances, so that the line bundle
of a cocycle over the bundles on a closed oriented surface is a functor from a groupoid to the
metrized lines, as the invariant section construction `FiniteGauge.IsInvariantSection` asks.

The first instance, `FiniteGauge.PrincipalBundleB.isGroupoid`, comes with the import of its
lemma file.
-/

universe v

namespace BordismB

open FiniteGauge

/-- Over a closed oriented surface `Y` with a cycle `y` that represents its fundamental class, the
hermitian vector space that the line bundle of a `3`-cocycle `ω` attaches to a principal bundle
`Q` is a line: the cycle `y` has no boundary and every singular `3`-cycle of the surface is a
boundary. -/
instance FundamentalCycle.fact_finrank_lineBundle_obj {Γ : Type v} [Group Γ]
    {ω : Γ → Γ → Γ → Circle} {hω : groupCohomology.IsMulCocycle₃B ω}
    {Y : ClosedOrientedManifold 2} (y : FundamentalCycle Y)
    (Q : PrincipalBundleB Γ Y.carrier) :
    Fact (Module.finrank ℂ ((lineBundle ω hω y).obj Q) = 1) :=
  ⟨Q.finrank_line hω y.chain
    (Manifold.IsFundamentalCycle.boundary_eq_zero y.isFundamentalCycle)
    fun _ hc => Y.exists_boundary_eq hc⟩

end BordismB
