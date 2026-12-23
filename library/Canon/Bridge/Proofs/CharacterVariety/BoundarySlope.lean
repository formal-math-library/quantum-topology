import Canon.GroupTheory.Primitive
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.SlopeCurve
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.CharacterVariety.BoundaryClass
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# Boundary tori and slopes in the two parts of the library

A boundary consisting of a single torus, primitive classes and curves of a given slope, compared
with `Canon.Torus`, `Canon.CharacterVariety.IsPrimitiveClass` and
`Canon.CharacterVariety.HasClassUpToSign`.

## Main results

* `Manifold3.BoundaryTori.nonempty_homeomorph_torus`.
* `Canon.CharacterVariety.isPrimitiveClass_iff_isPrimitive`.
* `Canon.CharacterVariety.HasClassUpToSign.isCurveOfSlope`.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Manifold3.BoundaryTori

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- When the boundary is a single parametrised torus, the boundary is homeomorphic to the
torus. -/
theorem nonempty_homeomorph_torus (h : Nonempty (BoundaryTori M 1)) :
    Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus) := by
  obtain ⟨B⟩ := h
  have hr : range (B.torus 0) = Canon.manifoldBoundary 3 M := by
    rw [Canon.manifoldBoundary_eq_boundary, ← B.iUnion_range]
    exact subset_antisymm (subset_iUnion (fun i => range (B.torus i)) 0)
      (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
  exact ⟨((B.isEmbedding 0).toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

end Manifold3.BoundaryTori

namespace Canon.CharacterVariety

/-- A primitive class is the same thing as a primitive element. -/
theorem isPrimitiveClass_iff_isPrimitive {A : Type*} [_root_.Group A] (a : A) :
    IsPrimitiveClass a ↔ Group.IsPrimitive a := by
  refine ⟨fun h => h.2, fun h => ⟨fun h1 => ?_, h⟩⟩
  rcases h 1 0 (by rw [h1, zpow_zero]) with h0 | h0 <;> omega

variable {T : Type*} [TopologicalSpace T]

/-- A curve whose class is a non-trivial `a` up to sign is a curve of slope `a`. -/
theorem HasClassUpToSign.isCurveOfSlope {x₀ : T} {C : Set T} {a : FundamentalGroup T x₀}
    (h : HasClassUpToSign C a) (ha : a ≠ 1) : Manifold3.IsCurveOfSlope a C := by
  obtain ⟨c, hc, hr, γ, hγ⟩ := h
  refine ⟨ha, ?_⟩
  rcases hγ with hγ | hγ
  · exact ⟨c, hc, hr, γ, by rw [← hγ, MulEquiv.apply_symm_apply]; rfl⟩
  · have := FundamentalGroup.exists_embedding_representsLoop_inv (α := a⁻¹) (c := C)
      ⟨c, hc, hr, γ, by rw [← hγ, MulEquiv.apply_symm_apply]; rfl⟩
    rwa [inv_inv] at this

/-- The component through a point of the trace of `S` on a subset `B`, read in the subspace `B`,
is the component of the preimage of `S`. -/
theorem preimage_connectedComponentIn_inter {B S : Set T} (p : B) (hp : (p : T) ∈ S) :
    (Subtype.val ⁻¹' connectedComponentIn (S ∩ B) (p : T) : Set B) =
      connectedComponentIn (Subtype.val ⁻¹' S) p := by
  apply Subset.antisymm
  · have hsub : connectedComponentIn (S ∩ B) (p : T) ⊆ range (Subtype.val : B → T) := by
      rw [Subtype.range_coe]
      exact (connectedComponentIn_subset _ _).trans inter_subset_right
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (S ∩ B) (p : T) : Set B) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponentIn
    exact hpre.subset_connectedComponentIn (mem_connectedComponentIn ⟨hp, p.2⟩)
      fun q hq => ((connectedComponentIn_subset (S ∩ B) (p : T)) hq).1
  · intro q hq
    have h1 : (Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' S) p : Set T) ⊆ S ∩ B := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨connectedComponentIn_subset (Subtype.val ⁻¹' S) p hr, r.2⟩
    exact (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn (F := Subtype.val ⁻¹' S) hp, rfl⟩ h1 ⟨q, hq, rfl⟩

end Canon.CharacterVariety
