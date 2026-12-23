/-
Proof of the classification of finite-group bundles by their monodromy.
-/
import Canon.Export.FiniteType.NonemptyIsoIff.Statements
import Canon.Lemmas.FiniteGauge.Classification

/-!
# Classification of finite-group bundles by their monodromy: proof
-/

universe u v

namespace Export

open CategoryTheory FiniteGauge

/-- Bundles over a connected, locally path-connected base are isomorphic exactly when their
monodromies are conjugate.

Route: Steenrod's classification of bundles with discrete structure group, proved in the library
as `FiniteGauge.PrincipalBundleB.isIsomorphic_iff_conj` (a bundle map is the lift of the covering
through a point of the fibre); a connected, locally path-connected space is path-connected
(`pathConnectedSpace_iff_connectedSpace`). -/
theorem nonempty_iso_iff_holonomy_conj_proved {G : Type v} [Group G] [Finite G] {X : Type u}
    [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X] {x : X}
    (P Q : PrincipalBundleB G X) (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) :
    Nonempty (P ≅ Q) ↔
      ∃ g : G, ∀ γ : FundamentalGroup X x, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact P.isIsomorphic_iff_conj Q e e'

end Export
