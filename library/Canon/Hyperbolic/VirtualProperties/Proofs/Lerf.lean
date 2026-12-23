/-
Subgroup separability of closed hyperbolic 3-manifold groups.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.FibreQuasiconvex
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.FromParts
import Canon.Hyperbolic.VirtualProperties.Statements

/-!
# Closed hyperbolic 3-manifold groups are LERF

Quasiconvex subgroups are separable by virtual specialness, and every other finitely generated
subgroup is a virtual fibre subgroup.

## Main results

* `Hyperbolic.isLERF_fundamentalGroup_proved`
-/

namespace Hyperbolic

/-- Every finitely generated subgroup of the fundamental group is separable.

Route: a subgroup of finite index is the group of a compact special cube complex
(`exists_isSpecial_mulEquiv_fundamentalGroup_proved`), whose quasiconvex subgroups are virtual
retracts
(`CubeComplex.IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved`).
By residual finiteness these, and with them the virtual fibre subgroups, are separable
(`Group.isLERF_of_isQuasiconvex_or_ker`, applied in `isLERF_fundamentalGroup_of_special`).
Departure: that the other finitely generated subgroups are virtual fibres is not taken from the
tameness theorem and the covering theorem of Thurston and Canary.  Instead, a subgroup of finite
index is fibred with surface kernel (`LowDimensionalTopology.exists_surfaceKernel_finiteIndex`, by the
virtual fibring criterion
`Manifold3.exists_finite_covering_isFibredOverCircle_and_isQuasiFibred_proved`), finitely
generated subgroups of infinite index in the kernel are quasiconvex, which is the theorem of Scott
and Swarup, proved here by cubic distortion from crossing chains of axes
(`LowDimensionalTopology.isQuasiconvex_of_relIndex_eq_zero`), and a subgroup that is not quasiconvex has,
by an area bound for convex hulls (`LowDimensionalTopology.hasHullAreaBound`) and averaging over shifts, a
periodic side, whose stabiliser gives a virtual fibre
(`LowDimensionalTopology.hasKernelDichotomy_of_qc_of_area`). -/
theorem isLERF_fundamentalGroup_proved (N : Type) [TopologicalSpace N] [CompactSpace N]
    [ConnectedSpace N] (hN : Nonempty (CompleteStructure N)) (x : N) :
    Group.IsLERF (FundamentalGroup N x) := by
  obtain ⟨S⟩ := hN
  exact LowDimensionalTopology.isLERF_fundamentalGroup_of_qc S x
    fun {N} _ _ _ S {x} χ {g} hg e T hT hgen B hB hle hidx =>
      LowDimensionalTopology.isQuasiconvex_of_relIndex_eq_zero S χ hg e T hT hgen B hB hle hidx

end Hyperbolic
