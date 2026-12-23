/-
Generators of a diagram read off a filled flow are told apart by their states.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Domains

/-!
# The state of a generator

## Main results

* `FarFloer.FibredDetection.stateOf_injective`
-/

noncomputable section

open Set Function Topology
open Canon Canon.Sutured HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- Different generators have different states. -/
theorem stateOf_injective {M : Canon.ClosedOrientedManifold 3}
    {K : _root_.Knot.Link (𝓡 3) M.carrier 1}
    {h s : M.carrier → ℝ}
    {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
    {D : PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z) :
    Injective R.stateOf := fun t t' he => by
  classical
  have hiff : ∀ p, p ∈ SymmetricProductSpace.points t.1 ↔
      p ∈ SymmetricProductSpace.points t'.1 := fun p => by
    simpa [FilledFlow.Reading.stateOf, R.back_collar] using
      Set.ext_iff.1 he (G.middle.collar (R.foot p, 0))
  refine Subtype.ext (Sym.coe_injective (Multiset.ext.2 fun p => ?_))
  have h1 := FilledFlow.Reading.count_points t p
  have h2 := FilledFlow.Reading.count_points t' p
  simp only [hiff] at h1
  exact_mod_cast h1.trans h2.symm

end FarFloer.FibredDetection

end
