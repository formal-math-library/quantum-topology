/-
Dehn fillings along an embedded torus exist and are Hausdorff and locally path-connected.
-/
import Canon.Manifold3.TorusFilling
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Existence of Dehn fillings
-/

open Topology

namespace Export

/-- Let `M` be a compact Hausdorff locally path-connected space, `e` an embedding of the torus
`S¹ × S¹` into `M`, and `p`, `q` coprime integers.  Then there is a space `N` which is Hausdorff,
locally path-connected and a Dehn filling of `M` along `e` with slope `p/q`.

Catalogue: qt-thm-w-export-exists-isdehnfilling
Convention: the solid torus is `S¹ × D²`, its meridian the boundary of the disc over `1`; the slope is given by the representative `u ↦ (u ^ p, u ^ q)` of its class, as in `Manifold3.IsTorusFilling`; the spaces lie in the lowest universe. -/
theorem exists_isDehnFilling (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] (e : Circle × Circle → M) (he : IsEmbedding e) (p q : ℤ)
    (hpq : IsCoprime p q) :
    ∃ (N : Type) (_ : TopologicalSpace N),
      T2Space N ∧ LocallyPathConnectedSpace N ∧ Manifold3.IsTorusFilling e p q N :=
  sorry

end Export
