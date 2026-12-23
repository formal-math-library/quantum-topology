/-
The fibres of maps to the circle that are surfaces are properly embedded.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.Manifold3.ThurstonNormOfHom

/-!
# Fibres of maps to the circle are properly embedded

A fibre of a map to the circle, over a point near which the map is a product, is a proper
submanifold as soon as it is a topological surface: its boundary is its part on the boundary of the
3-manifold, and it is locally flat.

## Main result

* `ComparisonTheorems.ThurstonNorm.isProperSubmanifold_of_isDualSurface`
-/

open Manifold3 Set TopManifold Topology

namespace ComparisonTheorems.ThurstonNorm

/-- A topological surface, with or without boundary, that is a fibre of a map to the circle over a
point near which the map is a product is a proper submanifold: the product neighbourhood gives the
charts. -/
theorem isProperSubmanifold_of_isDualSurface {M : Type*} [TopologicalSpace M] {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {S : Set M} (h : IsDualSurface φ S)
    (hS : IsTopologicalManifold 2 ↥S) : IsProperSubmanifold 3 2 S := by
  obtain ⟨f, p, U, e, hU, hp, rfl, hf, -⟩ := h
  let c : ↥(f ⁻¹' {p}) × ↥U → M := fun q => e.symm (q.2, q.1)
  have hc : IsOpenEmbedding c := (hU.preimage f.continuous).isOpenEmbedding_subtypeVal.comp
    (e.symm.isOpenEmbedding.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hpre : c ⁻¹' (f ⁻¹' {p}) = univ ×ˢ {(⟨p, hp⟩ : ↥U)} := by
    ext q
    have hq : f (c q) = q.2 := by rw [← hf, e.apply_symm_apply]
    simp [hq, Subtype.ext_iff]
  have hslice : IsProperSubmanifold 3 2 (univ ×ˢ {(⟨p, hp⟩ : ↥U)} : Set (↥(f ⁻¹' {p}) × ↥U)) :=
    isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1) hS.exists_halfSpace_chart
      ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p).subtypeRestr
        (s := (⟨U, hU⟩ : TopologicalSpace.Opens Circle)) ⟨⟨p, hp⟩⟩,
        by simp [OpenPartialHomeomorph.subtypeRestr_source]⟩
  refine ⟨by norm_num, isClosed_singleton.preimage f.continuous, fun x hx => ?_⟩
  have hxU : x ∈ f ⁻¹' U := by rwa [mem_preimage, show f x = p from hx]
  have hx' : c ((e ⟨x, hxU⟩).2, ⟨p, hp⟩) = x := by
    change (e.symm (⟨p, hp⟩, (e ⟨x, hxU⟩).2) : M) = x
    rw [← show e ⟨x, hxU⟩ = (⟨p, hp⟩, (e ⟨x, hxU⟩).2) from
      Prod.ext (Subtype.ext ((hf _).trans hx)) rfl, e.symm_apply_apply]
  have hq := hslice.2.2 ((e ⟨x, hxU⟩).2, ⟨p, hp⟩) (by simp)
  rw [← hpre] at hq
  rw [← hx']
  exact hq.imp (·.of_isOpenEmbedding hc) (·.of_isOpenEmbedding hc)

end ComparisonTheorems.ThurstonNorm
