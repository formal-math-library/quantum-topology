/-
Gluings of surgery on claspers which agree outside a compact set.
-/
import Canon.Bridge.Proofs.Clasper.CarriedGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine

/-!
# Gluings which agree outside a compact set

A clasper in an interior piece of a cobordism lies in a compact part of it, and a surgery there is
glued to the rest of the cobordism.  So the moves of a gluing of surgery are made with the map
unchanged outside a compact set, which is equality along `Filter.cocompact`.

## Main results

* `FiniteTypeFoundations.Cutting.exists_gluing_eventuallyEq`: change of the tubes of a clasper.
* `FiniteTypeFoundations.Cutting.exists_combine_eventuallyEq`: components that give the manifold
  back, added to a link carried onto that of a clasper.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.Clasper
open Canon.UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

omit [T2Space M] in
/-- Tubes of the link of a clasper start in its framing planes. -/
theorem eventually_plane {P : Canon.GraphClasper o} {τ : Fin P.numEdges × Bool → Circle × ℂ → M}
    (h : P.IsSurgeryLink τ) (i : Fin P.numEdges × Bool) (z : Circle) :
    ∀ᶠ t : ℝ in 𝓝 0, τ i (z, (t : ℂ)) ∈ P.halfEdgeImage i framingPlane := by
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
  exact (h.2 i).2.2 z t ht

/-- A gluing on tubes about the link of a clasper gives one on any other such tubes with the same
map outside a compact set. -/
theorem exists_gluing_eventuallyEq {P : Canon.GraphClasper o}
    {τ τ' : Fin P.numEdges × Bool → Circle × ℂ → M}
    {σ : Fin P.numEdges × Bool → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o o' τ σ ψ)
    (hcore : ∀ i, coreCircle (τ i) = P.halfEdgeImage i hairpin)
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ i (z, (t : ℂ)) ∈ P.halfEdgeImage i framingPlane)
    (hl' : IsFramedLinkTubes o τ') (hcore' : ∀ i, coreCircle (τ' i) = P.halfEdgeImage i hairpin)
    (hplane' : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ P.halfEdgeImage i framingPlane) :
    ∃ σ' ψ', IsFramedSurgeryGluing o o' τ' σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨K, hK, hsub⟩ := exists_compact_superset (isCompact_iUnion fun i =>
    isCompact_range ((g.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)) : IsCompact (⋃ i, coreCircle (τ i)))
  obtain ⟨σ', ψ', g', heq⟩ := Canon.GraphClasper.exists_gluing_eqOn g hcore hplane hl' hcore'
    hplane' (A := (interior K)ᶜ) isOpen_interior.isClosed_compl fun i => disjoint_left.2
      fun x hx hxA => hxA (hsub (mem_iUnion.2 ⟨i, (hcore i).symm ▸ hx⟩))
  exact ⟨σ', ψ', g', eventuallyEq_of_mem hK.compl_mem_cocompact fun x hx =>
    heq x fun h => hx (interior_subset h)⟩

/-- Components which give the manifold back by a map which is the identity outside a compact set
may be added to a link which this map carries onto the link of a clasper. -/
theorem exists_combine_eventuallyEq {G : Canon.GraphClasper o}
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    {σ : Fin G.numEdges × Bool → Circle × ℂ → N} {ψ : M → N}
    (hτ : G.IsSurgeryLink τ) (g : IsFramedSurgeryGluing o o' τ σ ψ) [T2Space N]
    {κ : Type*} {τs σs : κ → Circle × ℂ → M} {χ : M → M}
    (h₁ : IsFramedSurgeryGluing o o τs σs χ) (hχ : χ =ᶠ[cocompact M] id)
    {L : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hlink : IsFramedLinkTubes o (Sum.elim τs L))
    (hcore : ∀ i, coreCircle (χ ∘ L i) = G.halfEdgeImage i hairpin)
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, χ (L i (z, (t : ℂ))) ∈ G.halfEdgeImage i framingPlane) :
    ∃ σ' ψ', IsFramedSurgeryGluing o o' (Sum.elim τs L) σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  have hsub : ∀ i, range (L i) ⊆ (⋃ b, coreCircle (τs b))ᶜ := fun i y hy hm => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hlink.disjoint (i := .inr i) (j := .inl b) Sum.inr_ne_inl) hy
      (coreCircle_subset_range _ hb)
  have hl : IsFramedLinkTubes o fun i => χ ∘ L i :=
    ⟨fun i => (hlink.tube (.inr i)).comp_of_subset (hsub i) h₁.injOn
        (fun _ hp => h₁.isLocalDiffeomorphAt hp) fun _ hp => h₁.preservesOrientationAt hp,
      fun i l hil => by
        simp only [range_comp]
        exact Disjoint.image (hlink.disjoint (Sum.inr_injective.ne hil)) h₁.injOn (hsub i) (hsub l),
      inferInstance⟩
  obtain ⟨σ₂, θ, h₂, hθ⟩ := exists_gluing_eventuallyEq g (fun i => (hτ.2 i).2.1)
    (eventually_plane hτ) hl hcore hplane
  refine ⟨_, _, h₁.combine hlink h₂, ?_⟩
  filter_upwards [hθ, hχ] with x hx hx'
  rw [comp_apply, hx', id, hx]

end FiniteTypeFoundations.Cutting

end
