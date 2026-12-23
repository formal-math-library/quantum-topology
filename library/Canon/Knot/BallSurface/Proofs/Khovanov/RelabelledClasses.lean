/-
Boundaries read through a relabelling.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip

/-!
# Classes read on a relabelled diagram

A relabelling of planar diagrams carries boundaries to boundaries, both ways.  So a chain computed
on a diagram that is relabelled to the code of a frame is a boundary there if and only if it is one
on the diagram.

## Main results

* `FarFloer.HaydenSundberg.relabelChains_mem_range_iff`.
-/

noncomputable section

open Canon (LinkDiagram VirtualTangleDiagram DrawnDiagram)
open Canon.LinkHomology

namespace FarFloer.HaydenSundberg

variable {R : Type*} [CommRing R] {D C : LinkDiagram} (M : D.Relabelling C)
  (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)

include hC

/-- A relabelling commutes with the differentials. -/
theorem khovanovDifferential_relabelChains (v : Chains R D) :
    khovanovDifferential R C (relabelChains R M v) =
      relabelChains R M (khovanovDifferential R D v) :=
  LinearMap.congr_fun (isKhovanovChainMap_relabelChains (R := R) M
    (isPlanar_of_ofLinkDiagram
      (LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hC))
    (isPlanar_of_ofLinkDiagram hC)).2 v

/-- A relabelling keeps and reflects boundaries. -/
theorem relabelChains_mem_range_iff (v : Chains R D) :
    relabelChains R M v ∈ LinearMap.range (khovanovDifferential R C) ↔
      v ∈ LinearMap.range (khovanovDifferential R D) := by
  have hD := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hC
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨relabelChains R M.inverse w, ?_⟩
    rw [khovanovDifferential_relabelChains M.inverse hD, hw]
    exact LinearMap.congr_fun (relabelChains_inverse_comp M hD hC) v
  · rintro ⟨w, rfl⟩
    exact ⟨relabelChains R M w, khovanovDifferential_relabelChains M hC w⟩

end FarFloer.HaydenSundberg

end
