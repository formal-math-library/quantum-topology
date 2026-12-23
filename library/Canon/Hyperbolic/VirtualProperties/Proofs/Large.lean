/-
Largeness of closed hyperbolic 3-manifold groups.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Special
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Lemmas.Hyperbolic.VirtualProperties.Assembly.Large
import Canon.Topology.SpecialCubeComplex.Proofs

/-!
# Largeness of closed hyperbolic 3-manifold groups

A virtually special group virtually retracts onto a free subgroup of rank two.

## Main results

* `Hyperbolic.isLarge_fundamentalGroup_proved`
-/

open scoped Manifold ContDiff

namespace Hyperbolic

/-- The fundamental group is large.

Route: the argument of the source's (G.13), for the group of a special cube complex in place of the
group of the manifold. A subgroup of finite index is that of a compact special cube complex, by the
theorems of Wise and Agol (`Hyperbolic.exists_isSpecial_mulEquiv_fundamentalGroup_proved`). It
contains a quasiconvex free subgroup of rank two, the source's Schottky subgroup
(`Hyperbolic.CompleteStructure.exists_free_quasiconvex_subgroup`), onto which it virtually retracts
by the canonical completion of Haglund–Wise
(`CubeComplex.IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved`). The
retraction is a surjection from a subgroup of finite index
(`Hyperbolic.isLarge_fundamentalGroup_of_isSpecial`). -/
theorem isLarge_fundamentalGroup_proved (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) (x : M) :
    Group.IsLarge (FundamentalGroup M x) :=
  isLarge_fundamentalGroup_of_isSpecial hM x
    (exists_isSpecial_mulEquiv_fundamentalGroup_proved M hM x) fun hK y =>
      (hK.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved y).2

end Hyperbolic
