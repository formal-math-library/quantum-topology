/-
Removing a pinched product region by an isotopy relative to the edge: statement.
-/
import Canon.Export.Waldhausen.PinchedCrossing
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Topology.Covering.Classification
import Canon.Topology.IsotopyClasses
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Pushing a surface across a pinched product region
-/

open Set

namespace Export

open TopManifold

/-- Let `O` be an open 3-manifold in a space `X` and let the surfaces `S`, `T` cross transversely
in `O`, relative to the edge `h = 0` of the side `0 ≤ h`.  Let a pinched product region of the
crossing (a filled pinch), with image `W`, lie in the side and meet the edge only in the rim; let
`N ⊇ W` be open.  Then there are a compact `K ⊆ N ∩ O` and a homeomorphism `ψ` isotopic to the
identity by homeomorphisms that fix `(X ∖ K) ∪ {h = 0}` such that inside `{0 < h}` the set `S`
meets `ψ(T)` in `O` exactly where it met `T` outside `W`; and there is `T₁`, a surface in `O`,
crossing `S` transversely relative to the edge, equal to `ψ(T)` in the side, with
`S ∩ T₁ ∩ O = (S ∩ T ∩ O) ∖ (W ∩ {h ≠ 0})`.

Catalogue: qt-thm-w-export-isfilling-exists-push-edge
Convention: manifolds have no boundary; `X` is Hausdorff, else the map need not extend by the identity; a filling of a pinch, with image W, is the embedded product over the pinch's part of S, collapsed along the rim, so W is three-dimensional; that part may be any compact piece, a disc included. -/
theorem exists_push_edge {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X}
    (hOo : IsOpen O) (hO : IsTopologicalManifold 3 O) (hO₀ : boundary 3 O = ∅)
    (h : C(X, ℝ)) {C : SurfaceCrossing S T O} (hC : C.IsTransverseRelEdge h)
    (P : C.ProductRegion) (hside : ∀ x ∈ range P.map, 0 ≤ h x)
    (hedge : ∀ x ∈ range P.map, h x = 0 → ∃ p ∈ P.rim, (p : X) = x)
    {N : Set X} (hN : IsOpen N) (hWN : range P.map ⊆ N) :
    ∃ (K : Set X) (ψ : X ≃ₜ X), IsCompact K ∧ K ⊆ N ∩ O ∧
      (∃ hψ : ψ ∈ fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0}),
        (⟨ψ, hψ⟩ : fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0})) ∈
          Homeomorph.isotopicToOne (fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0}))) ∧
      S ∩ ψ '' T ∩ O ∩ {x | 0 < h x} = (S ∩ T ∩ O ∩ {x | 0 < h x}) \ range P.map ∧
      ∃ (T₁ : Set X) (C' : SurfaceCrossing S T₁ O), C'.IsTransverseRelEdge h ∧
        IsTopologicalManifold 2 (T₁ ∩ O : Set X) ∧ boundary 2 (T₁ ∩ O : Set X) = ∅ ∧
        T₁ ∩ {x | 0 ≤ h x} = ψ '' (T ∩ {x | 0 ≤ h x}) ∧
        S ∩ T₁ ∩ O = (S ∩ T ∩ O) \ (range P.map ∩ {x | h x ≠ 0}) :=
  sorry

end Export
