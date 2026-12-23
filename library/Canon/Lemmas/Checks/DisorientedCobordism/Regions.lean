/-
The regions of a smooth disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutType
import Canon.Lemmas.OpenClosedTFT.Euler.Gluing

/-!
# The regions of a smooth disoriented surface

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.isOpen_regionSet`: regions are open.
* `ClarkMorrisonWalker.SmoothCobordism.eulerCharacteristic_regionSet_diff`: without some of its
  boundary points, a region has the same Euler characteristic.
-/

open Set Function Topology Manifold Sum AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

instance : Finite M.Region := by
  obtain ⟨C⟩ := M.nonempty_cut
  have : Finite (ConnectedComponents C.surface.carrier) := finite_of_compact_of_discrete
  exact .of_equiv _ C.regionEquiv

/-- **Regions are open.** -/
theorem isOpen_regionSet (r : M.Region) : IsOpen (M.regionSet r) := by
  have h := M.isClosed_seam.isOpen_compl.isOpenMap_subtype_val _
    ((isOpen_discrete {r}).preimage ConnectedComponents.continuous_coe)
  refine (?_ : M.regionSet r = _) ▸ h
  ext x
  exact ⟨fun ⟨hx, hr⟩ => ⟨⟨x, hx⟩, hr, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩

/-- **Boundary points of a region** do not contribute to its Euler characteristic. -/
theorem eulerCharacteristic_regionSet_diff (r : M.Region) {B : Set M.carrier}
    (hB : B ⊆ (𝓡∂ 2).boundary M.carrier) : (∃ n, IsHomologyFinite ↥(M.regionSet r \ B) n) ∧
      eulerCharacteristic ↥(M.regionSet r \ B) = eulerCharacteristic (M.regionSet r) := by
  obtain ⟨C⟩ := M.nonempty_cut
  obtain ⟨p, rfl⟩ := C.regionEquiv.surjective r
  have : Finite (ConnectedComponents C.surface.carrier) := finite_of_compact_of_discrete
  obtain ⟨u⟩ := C.nonempty_homotopyEquiv_regionSet_diff p hB
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_isClopen quarterPlane (S := C.surface.component p)
    ((isClopen_discrete {p}).preimage ConnectedComponents.continuous_coe)
  exact ⟨⟨n, hn.of_homotopyEquiv u⟩, (eulerCharacteristic_eq_of_homotopyEquiv u).trans
    (C.eulerCharacteristic_regionSet p).symm⟩

end ClarkMorrisonWalker.SmoothCobordism
