/-
Surface subgroups and cubulation of closed hyperbolic 3-manifold groups.
-/
import Canon.Hyperbolic.SurfaceSubgroups
import Canon.Topology.CATZeroCubeComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.Basic

/-!
# Surface subgroups of closed hyperbolic 3-manifold groups

A closed hyperbolic 3-manifold `M` is a compact connected orbit space `H³/Γ`; the group `Γ` is the
fundamental group of `M`, acting by deck transformations.

## Main statements

* `Hyperbolic.exists_separating_surfaceSubgroup_and_cubulation`: the theorem of Kahn–Markovic on
  quasi-Fuchsian surface subgroups and the cubulation of Bergeron–Wise.
-/

namespace Hyperbolic

/-- **Surface subgroups.** Let `M` be a closed hyperbolic 3-manifold, `M ≅ H³/Γ`. For any two
distinct points of the sphere at infinity a quasi-Fuchsian subgroup of `Γ` that is the group of a
closed surface of genus at least two has a limit curve with the two points on different sides:
neither lies on it and they are in different components of its complement. Consequently the
fundamental group of `M` acts freely and cocompactly by cubical automorphisms on a CAT(0) cube
complex.

Catalogue: qt-thm-w-step-surface-subgroups
Convention: a closed hyperbolic 3-manifold is a compact connected space with a complete structure `M ≅ H³/Γ`, orientable or not; `π₁(M)` acts on the sphere at infinity as the deck group `Γ`; a cubulation is stated for the fundamental group at every base point. -/
theorem exists_separating_surfaceSubgroup_and_cubulation (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (S : CompleteStructure M) :
    (∀ p q : OnePoint ℂ, p ≠ q →
      ∃ H : S.QuasiFuchsianSurfaceSubgroup,
        p ∉ limitSet H.toSubgroup ∧ q ∉ limitSet H.toSubgroup ∧
        connectedComponentIn (limitSet H.toSubgroup)ᶜ p ≠
          connectedComponentIn (limitSet H.toSubgroup)ᶜ q) ∧
    ∀ m : M, ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X)
      (_ : MulAction (FundamentalGroup M m) X),
      K.IsCATZero ∧ K.IsCubicalAction (FundamentalGroup M m) ∧
        IsCancelSMul (FundamentalGroup M m) X ∧
        CompactSpace (MulAction.orbitRel.Quotient (FundamentalGroup M m) X) := sorry

end Hyperbolic
