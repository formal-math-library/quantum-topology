/-
Virtual specialness of closed hyperbolic 3-manifold groups.
-/
import Canon.Hyperbolic.SurfaceSubgroups.Proofs
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Lemmas.Hyperbolic.VirtualProperties.Assembly.VirtuallySpecial
import Canon.Topology.CATZeroCubeComplex.Proofs

/-!
# Virtual specialness of closed hyperbolic 3-manifold groups

Cubulation and the theorem on cubulated hyperbolic groups give a special subgroup of finite index.

## Main results

* `Hyperbolic.exists_isSpecial_mulEquiv_fundamentalGroup_proved`
-/

open scoped Manifold ContDiff

namespace Hyperbolic

/-- A subgroup of finite index of the fundamental group is that of a compact special cube complex.

Route: by the theorems of Kahn–Markovic and of Sageev and Bergeron–Wise the group is that of a
compact non-positively curved cube complex, cubulated by quasi-Fuchsian surface subgroups
(`Hyperbolic.exists_separating_surfaceSubgroup_and_cubulation_proved`).  It is word hyperbolic by
the lemma of Švarc and Milnor (`Hyperbolic.CompleteStructure.isWordHyperbolic_fundamentalGroup`).
So Agol's theorem on cubulated hyperbolic groups
(`CubeComplex.IsCATZero.exists_finiteIndex_isSpecial_quotient_proved`) gives a subgroup of finite
index with special quotient, which is its fundamental group as the cube complex is simply connected
(`Hyperbolic.exists_isSpecial_mulEquiv_of_cubulation`).  In Agol's theorem the criterion of Haglund
and Wise for special quotients is `CubeComplex.IsCATZero.exists_special_quotient_of_isSeparable`,
and the malnormal special quotient theorem and the appendix of Agol, Groves and Manning are
`CubeComplex.Agol.exists_filling_hasProperCofiniteSystem` and
`CubeComplex.Filling.exists_deep_hasSeparableQuasiconvexSubgroups`.
Departures: the dense set of surface subgroups is used only in the form that their limit curves
separate any two points of the sphere at infinity; manifolds with a geometrically finite surface are
not treated apart, so Wise's theorem on quasiconvex hierarchies is not needed; the cubulations of
Hsu and Wise are not used. -/
theorem exists_isSpecial_mulEquiv_fundamentalGroup_proved (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) (m : M) :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (x : X),
      ConnectedSpace X ∧ Finite (Σ n, K.cell n) ∧ K.IsSpecial ∧
        ∃ H : Subgroup (FundamentalGroup M m),
          H.FiniteIndex ∧ Nonempty (H ≃* FundamentalGroup X x) := by
  obtain ⟨S⟩ := hM
  obtain ⟨X, i, K, a, h⟩ := (exists_separating_surfaceSubgroup_and_cubulation_proved M S).2 m
  exact exists_isSpecial_mulEquiv_of_cubulation ⟨S⟩ m ⟨X, i, a, K, h⟩
    (fun hG X _ _ K hK hc _ _ => hK.exists_finiteIndex_isSpecial_quotient_proved hG hc)

end Hyperbolic
