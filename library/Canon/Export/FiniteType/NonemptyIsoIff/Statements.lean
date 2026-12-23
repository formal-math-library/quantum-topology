/-
Principal bundles with finite structure group over a connected base, classified by monodromy.
-/
import Canon.FiniteGauge.Holonomy
import Mathlib.Topology.Connected.LocPathConnected

/-!
# Classification of finite-group bundles by their monodromy

Over a connected, locally path-connected base, the isomorphism class of a principal bundle with
finite structure group is read off from the conjugacy class of its holonomy at one point.
-/

universe u v

namespace Export

open CategoryTheory FiniteGauge

/-- Let `G` be a finite group and `X` a connected, locally path-connected space with base point
`x`.  For principal `G`-bundles `P`, `Q` over `X` and points `e`, `e'` of their fibres over `x`,
the bundles are isomorphic over `X` if and only if the monodromy of `Q` at `e'` is the monodromy
of `P` at `e` conjugated by an element of `G`.

Catalogue: qt-thm-w-export-nonempty-iso-iff -/
theorem nonempty_iso_iff_holonomy_conj {G : Type v} [Group G] [Finite G] {X : Type u}
    [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X] {x : X}
    (P Q : PrincipalBundleB G X) (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) :
    Nonempty (P ≅ Q) ↔
      ∃ g : G, ∀ γ : FundamentalGroup X x, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ :=
  sorry

end Export
