/-
Dimension and irreducible components through closed points of a Jacobson space.
-/
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension

/-!
# Closed points of a Jacobson space

In a Jacobson space the closed points see every irreducible closed set, so they have the same
irreducible closed sets, components and Krull dimension.  The same holds inside every locally
closed subset.

## Main results

* `JacobsonSpace.irreducibleClosedsOrderIso`: irreducible closed sets of the space and of its
  closed points.
* `JacobsonSpace.topologicalKrullDim_inter_closedPoints`: the dimension of a locally closed set
  is that of its closed points.
-/

open Set Topology TopologicalSpace

namespace JacobsonSpace

variable {X : Type*} [TopologicalSpace X]

/-- A locally closed subset of a Jacobson space is a Jacobson space. -/
theorem of_isLocallyClosed [JacobsonSpace X] {Z : Set X} (hZ : IsLocallyClosed Z) :
    JacobsonSpace Z := by
  rw [jacobsonSpace_iff_locallyClosed]
  intro T hT hT'
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := nonempty_inter_closedPoints (hT.image Subtype.val)
    (hT'.image IsInducing.subtypeVal (by rwa [Subtype.range_coe]))
  exact ⟨y, hy, preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val hx⟩

/-- The closed points of a locally closed subset are the closed points of the space in it. -/
theorem closedPoints_subtype [JacobsonSpace X] {Z : Set X} (hZ : IsLocallyClosed Z) :
    closedPoints Z = Subtype.val ⁻¹' closedPoints X := by
  refine Subset.antisymm (fun x hx => ?_)
    (preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val)
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  rw [← image_singleton]
  exact (mem_closedPoints_iff.1 hx).isLocallyClosed.image IsInducing.subtypeVal
    (by rwa [Subtype.range_coe])

section

variable [JacobsonSpace X]

/-- Irreducible closed sets of a Jacobson space and of its closed points correspond. -/
def irreducibleClosedsOrderIso :
    IrreducibleCloseds X ≃o IrreducibleCloseds (closedPoints X) where
  toFun W := ⟨Subtype.val ⁻¹' (W : Set X), by
      have h : IsIrreducible ((W : Set X) ∩ closedPoints X) := by
        rw [← isIrreducible_iff_closure, closure_inter_closedPoints W.isClosed]
        exact W.isIrreducible
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hxW, hx⟩ := h.nonempty
        exact ⟨⟨x, hx⟩, hxW⟩
      · intro u v hu hv hu' hv'
        obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
        obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hv
        obtain ⟨a, ha, hau⟩ := hu'
        obtain ⟨b, hb, hbv⟩ := hv'
        obtain ⟨c, ⟨hcW, hc⟩, hcu, hcv⟩ :=
          h.2 U V hU hV ⟨a, ⟨ha, a.2⟩, hau⟩ ⟨b, ⟨hb, b.2⟩, hbv⟩
        exact ⟨⟨c, hc⟩, hcW, hcu, hcv⟩,
    W.isClosed.preimage continuous_subtype_val⟩
  invFun T := ⟨closure (Subtype.val '' (T : Set (closedPoints X))),
    (T.isIrreducible.image _ continuous_subtype_val.continuousOn).closure, isClosed_closure⟩
  left_inv W := IrreducibleCloseds.ext <| by
    show closure (Subtype.val '' (Subtype.val ⁻¹' (W : Set X))) = W
    rw [Subtype.image_preimage_coe, inter_comm]
    exact closure_inter_closedPoints W.isClosed
  right_inv T := IrreducibleCloseds.ext <| by
    simp only [IrreducibleCloseds.coe_mk]
    rw [← IsInducing.subtypeVal.closure_eq_preimage_closure_image, T.isClosed.closure_eq]
  map_rel_iff' {W W'} := by
    refine ⟨fun h => ?_, fun h x hx => h (show x.1 ∈ (W : Set X) from hx)⟩
    show (W : Set X) ⊆ W'
    rw [← closure_inter_closedPoints W.isClosed, ← closure_inter_closedPoints W'.isClosed]
    exact closure_mono fun x hx => ⟨h (show (⟨x, hx.2⟩ : closedPoints X) ∈ _ from hx.1), hx.2⟩

/-- The closed points of a Jacobson space have its Krull dimension. -/
theorem topologicalKrullDim_closedPoints :
    topologicalKrullDim (closedPoints X) = topologicalKrullDim X :=
  (Order.krullDim_eq_of_orderIso irreducibleClosedsOrderIso).symm

/-- A locally closed set has the dimension of the closed points in it. -/
theorem topologicalKrullDim_inter_closedPoints {Z : Set X} (hZ : IsLocallyClosed Z) :
    topologicalKrullDim ↑(Z ∩ closedPoints X) = topologicalKrullDim Z := by
  have := of_isLocallyClosed hZ
  rw [← topologicalKrullDim_closedPoints (X := Z), closedPoints_subtype hZ]
  have he : IsEmbedding fun x : (Subtype.val ⁻¹' closedPoints X : Set Z) =>
      (⟨x.1.1, x.1.2, x.2⟩ : ↑(Z ∩ closedPoints X)) :=
    IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (show IsEmbedding (fun x : (Subtype.val ⁻¹' closedPoints X : Set Z) => x.1.1) from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (isHomeomorph_iff_isEmbedding_surjective.2
      ⟨he, fun x => ⟨⟨⟨x.1, x.2.1⟩, x.2.2⟩, rfl⟩⟩)).symm

end

end JacobsonSpace
