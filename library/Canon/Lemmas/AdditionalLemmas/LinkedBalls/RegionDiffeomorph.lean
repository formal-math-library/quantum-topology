/-
Cobordisms of linked balls with diffeomorphic regions are isotopic.
-/
import Canon.Lemmas.FurtherNotions.LinkedBalls.Regions

/-!
# Diffeomorphic regions and isotopies

If a diffeomorphism of the regions of two cobordisms of linked balls is the identity on both spheres
and carries one oriented surface, with its framing if there is one, to the other, then an isotopy of
the outer ball that fixes its sphere does so too.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_equivalent_carry`: a cobordism is equivalent to the one it is
  carried to.
* `AdditionalLemmas.LinkedBalls.exists_equivalent_of_isRegionDiffeomorph`: the same for diffeomorphisms
  of regions.
* `AdditionalLemmas.LinkedBalls.equivalent_iff_exists_isRegionDiffeomorph`: equivalent cobordisms are
  those with diffeomorphic regions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold FoamCat FurtherNotions.LinkedBalls

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y : BallLink} {framed framed' : Bool}

/-- A cobordism is equivalent to the one that the last stage of an isotopy carries it to. -/
theorem exists_equivalent_carry (f : BallCobordism X Y framed) (g : BallCobordism X Y framed')
    {S : Set Y.space} {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hψ : IsIsotopyFixing S ψ)
    (hS : (𝓡∂ 4).boundary Y.space ⊆ S)
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, ψ 1 (f.embedding x) = g.embedding x)
    (hi : ψ 1 '' (f.embedding '' (𝓡∂ 4).interior X.space) =
      g.embedding '' (𝓡∂ 4).interior X.space) :
    ∃ k : BallCobordism X Y framed, f.Equivalent k ∧ k.embedding = g.embedding ∧
      k.surface.carrier = ψ 1 '' f.surface.carrier ∧
      k.surface.frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) '' f.surface.frames ∧
      k.framing = tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' f.framing :=
  ⟨carry f g (ψ 1) (fun y hy => hψ.2.2 1 y (hS hy)) hb hi, ⟨ψ, isIsotopyFixing_mono hψ hS,
    fun e => absurd e Bool.false_ne_true, hb, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- A cobordism is equivalent to the one that a diffeomorphism of regions carries it to. -/
theorem exists_equivalent_of_isRegionDiffeomorph {f : BallCobordism X Y framed}
    {f' : BallCobordism X Y framed'} {D : Y.space → Y.space} (h : IsRegionDiffeomorph f f' D) :
    ∃ k : BallCobordism X Y framed, f.Equivalent k ∧ k.embedding = f'.embedding ∧
      k.surface.carrier = f'.surface.carrier ∧ k.surface.frames = f'.surface.frames ∧
      k.framing = tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) '' f.framing := by
  obtain ⟨ψ, O, hψ, he, hO, hfO, hD⟩ := h.exists_isotopy
  obtain ⟨hc, hf⟩ := h.image_surface (ψ 1).contMDiff hO hfO hD
  obtain ⟨k, hk, ke, kc, kf, kn⟩ := exists_equivalent_carry f f' hψ subset_rfl he
    (image_interior_eq (f := f.unframe) (g := f'.unframe) (ψ 1) (hψ.2.2 1) he)
  exact ⟨k, hk, ke, kc.trans hc, kf.trans hf, kn.trans (image_congr fun v hv =>
    (tangentMapWithin_eq_of_eqOn (ψ 1).contMDiff hO hD ⟨hfO (f.proj_mem_carrier hv),
      f.surface_subset' (f.proj_mem_carrier hv)⟩).symm)⟩

/-- **Diffeomorphic regions.**  Two cobordisms are equivalent exactly if a diffeomorphism of their
regions that is the identity on both spheres carries one oriented surface to the other, and one
framing to the other. -/
theorem equivalent_iff_exists_isRegionDiffeomorph {f f' : BallCobordism X Y framed} :
    f.Equivalent f' ↔ ∃ D, IsRegionDiffeomorph f f' D ∧
      tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) '' f.framing = f'.framing := by
  refine ⟨exists_isRegionDiffeomorph, fun ⟨D, h, hn⟩ => ?_⟩
  obtain ⟨k, ⟨ψ, hψ, hr, he, hc, hf, hn'⟩, ke, kc, kf, kn⟩ :=
    exists_equivalent_of_isRegionDiffeomorph h
  exact ⟨ψ, hψ, hr, ke ▸ he, hc.trans kc, hf.trans kf, hn'.trans (kn.trans hn)⟩

end AdditionalLemmas.LinkedBalls

end
