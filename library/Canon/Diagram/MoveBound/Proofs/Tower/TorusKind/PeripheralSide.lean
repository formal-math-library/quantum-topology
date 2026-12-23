/-
A product side below a cut from a torus parallel to the boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.ProductSide
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SideColour

/-!
# Parallel tori below a cut

Let a set of a glued space be homeomorphic to the interior of a manifold.  When a flat surface in
it goes to a torus parallel to a boundary torus, the part of the product is a product side of the
surface in the set.

* `LowDimensionalTopology.Tower.IsProductSide.preimage`: product sides pull back along homeomorphisms.
* `LowDimensionalTopology.Tower.exists_isProductSide_of_isParallelBy`: **the product side**.
-/

open Set Topology NormalSurfaces NormalSurfaces.TorusUniqueness
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A product side pulls back along a homeomorphism. -/
theorem IsProductSide.preimage {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U']
    {W S : Set U'} (h : IsProductSide W S) (e : U ≃ₜ U') : IsProductSide (e ⁻¹' W) (e ⁻¹' S) where
  subset := preimage_mono h.subset
  isClosed := h.isClosed.preimage e.continuous
  isOpen_diff := h.isOpen_diff.preimage e.continuous
  push {a b} γ hγ ha hb := by
    obtain ⟨γ', hγ', hhom⟩ := h.push (γ.map e.continuous) hγ ha hb
    refine ⟨(γ'.map e.symm.continuous).cast (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm,
      fun t => ?_, ?_⟩
    · show e (e.symm (γ' t)) ∈ S
      rw [e.apply_symm_apply]
      exact hγ' t
    · have h2 := hhom.map ⟨e.symm, e.symm.continuous⟩
      have e1 : γ = ((γ.map e.continuous).map e.symm.continuous).cast (e.symm_apply_apply a).symm
          (e.symm_apply_apply b).symm := by
        ext t
        simp
      rw [e1]
      exact ⟨h2.some.pathCast (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm⟩

/-- **A surface whose image is parallel to the boundary has a product side.** -/
theorem exists_isProductSide_of_isParallelBy {τ : Type} {g : TetrahedralGluing τ}
    {V : Set g.space} {S : Set g.space} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (e : V ≃ₜ Canon.manifoldInterior 3 X) {G W : Set X}
    (hpar : IsParallelBy (Subtype.val '' (e '' (Subtype.val ⁻¹' S : Set V))) G W)
    (hG : Disjoint G (Canon.manifoldInterior 3 X)) :
    IsProductSide (e ⁻¹' (Subtype.val ⁻¹' W) : Set V) (Subtype.val ⁻¹' S) := by
  have hsub : Subtype.val '' (e '' (Subtype.val ⁻¹' S : Set V)) ⊆ Canon.manifoldInterior 3 X := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  have h := (isProductSide_of_isParallelBy hX hpar hsub hG).preimage e
  rwa [preimage_image_eq _ Subtype.val_injective, preimage_image_eq _ e.injective] at h

end LowDimensionalTopology.Tower

end
