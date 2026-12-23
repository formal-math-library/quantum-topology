/-
The exterior of a link cut along a connected surface that it bounds is irreducible.
-/
import Canon.Knot.AdaptedExterior
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.CutAlongSurface
import Canon.Manifold3.Irreducible

/-!
# The cut-open exterior is irreducible

Let `E` be an exterior of a link adapted to a preconnected surface `F`. The part of `E` off the
surface and off the boundary tori is the complement in the 3-sphere of the union of `F` with the
closed tubes, which is preconnected, so by Alexander's theorem every bicollared sphere of it bounds
a ball there. The manifold cut along the surface has this complement for its interior, so it is
irreducible.

## Main results

* `SkeinStructure.StateSurface.mem_of_isExteriorAdaptedTo`: the link lies in the surface.
* `SkeinStructure.StateSurface.isPreconnected_compl_interior_diff`: the surface with the closed
  tubes is preconnected.
* `SkeinStructure.StateSurface.isIrreducible_of_isCutAlongSurface`: the cut-open exterior is
  irreducible.
-/

open scoped Manifold
open Set Metric Topology

noncomputable section

namespace SkeinStructure.StateSurface

/-- An open embedding of a thickened sphere into a space misses the boundary points. -/
theorem notMem_boundary_of_bicollar {X : Type*} [TopologicalSpace X]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : c q ∉ TopManifold.boundary 3 X := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
  obtain ⟨e, -⟩ := Manifold3.RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
  have he : IsOpenEmbedding fun p => (e p : EuclideanSpace ℝ (Fin 3)) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨q⟩
  exact TopManifold.notMem_boundary_of_mem_source (he.toOpenPartialHomeomorph _) (by simp)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A link lies in every surface to which an exterior of it is adapted. -/
theorem mem_of_isExteriorAdaptedTo (h : L.IsExteriorAdaptedTo F E) (i : Fin n)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ range (L i)) : p ∈ F := by
  obtain ⟨ν, -, hcore, -, hσ, -⟩ := h
  obtain ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩ := (hcore i).symm ▸ hp
  obtain ⟨σ, hσ⟩ := hσ i
  exact (hσ z 0 (by simp)).2 (by simp)

/-- The surface with the closed tubes of an adapted exterior is preconnected. -/
theorem isPreconnected_compl_interior_diff (h : L.IsExteriorAdaptedTo F E)
    (hF : IsPreconnected F) : IsPreconnected (interior E \ F)ᶜ := by
  have hLF := fun i p hp => mem_of_isExteriorAdaptedTo h i (p := p) hp
  obtain ⟨ν, hν, hcore, -, -, rfl⟩ := h
  set T : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun i => ν i '' (univ ×ˢ closedBall (0 : ℂ) 1) with hT
  have hclosure : ∀ i, closure (ν i '' {p | ‖p.2‖ < 1}) = T i := fun i => by
    have hball : {p : Circle × ℂ | ‖p.2‖ < 1} = univ ×ˢ ball (0 : ℂ) 1 := by
      ext p; simp
    rw [hball]
    refine Subset.antisymm (closure_minimal (image_mono (prod_mono le_rfl ball_subset_closedBall))
      ((isCompact_univ.prod (isCompact_closedBall 0 1)).image (hν i).continuous).isClosed) ?_
    refine Subset.trans ?_ (image_closure_subset_closure_image (hν i).continuous)
    rw [closure_prod_eq, closure_univ, closure_ball (0 : ℂ) one_ne_zero]
  have hC : (interior (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ \ F)ᶜ = (F ∪ ⋃ i, T i) := by
    rw [interior_compl, closure_iUnion_of_finite, iUnion_congr hclosure, sdiff_eq, compl_inter,
      compl_compl, compl_compl, union_comm]
  rw [hC]
  rcases eq_empty_or_nonempty (⋃ i, T i) with hU | ⟨p, hp⟩
  · rwa [hU, union_empty]
  obtain ⟨i₀, -⟩ := mem_iUnion.1 hp
  obtain ⟨x, hx⟩ : (range (L i₀)).Nonempty :=
    hcore i₀ ▸ ⟨ν i₀ (1, 0), mem_image_of_mem _ rfl⟩
  have hxF := hLF i₀ x hx
  have : Nonempty (Fin n) := ⟨i₀⟩
  rw [union_iUnion]
  refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun i => Or.inl hxF⟩ fun i => ?_
  obtain ⟨y, hy⟩ : (range (L i)).Nonempty := hcore i ▸ ⟨ν i (1, 0), mem_image_of_mem _ rfl⟩
  refine hF.union y (hLF i y hy) ?_
    ((isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
      (hν i).continuous.continuousOn)
  obtain ⟨q, (hq : q.2 = 0), rfl⟩ := (hcore i).symm ▸ hy
  exact ⟨q, ⟨mem_univ _, by simp [hq]⟩, rfl⟩

/-- **The exterior cut along a connected surface is irreducible.** -/
theorem isIrreducible_of_isCutAlongSurface (h : L.IsExteriorAdaptedTo F E) (hF : IsPreconnected F)
    {X : Type*} [TopologicalSpace X] [T2Space X] {π : X → E}
    (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' F) π) : Manifold3.IsIrreducible X := by
  obtain ⟨hcpt, -, hcont, hsurj, hinj, hsub, -, -⟩ := hπ
  intro c hc
  have hoff : ∀ q, π (c q) ∉ (Subtype.val ⁻¹' F : Set E) := fun q hq =>
    notMem_boundary_of_bicollar hc q (hsub hq)
  -- the bicollar in the sphere
  let c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q => π (c q)
  have hc' : IsOpenEmbedding c' :=
    Manifold3.isOpenEmbedding_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 3)) rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp (hcont.comp hc.continuous))
      fun a b hab => hc.injective (hinj (hoff a) (hoff b) (Subtype.ext hab))
  have hcE : range c' ⊆ interior E :=
    interior_maximal (range_subset_iff.2 fun q => (π (c q)).2) hc'.isOpen_range
  have hdisj : Disjoint (interior E \ F)ᶜ (range fun x => c' (x, 0)) := by
    rw [disjoint_compl_left_iff_subset]
    rintro _ ⟨x, rfl⟩
    exact ⟨hcE (mem_range_self _), hoff _⟩
  obtain ⟨f, hf, ho, hfS, hfC⟩ := Manifold3.exists_ball_disjoint_of_isPreconnected hc'
    (isPreconnected_compl_interior_diff h hF) hdisj
  have hfr : ∀ b, f b ∈ interior E \ F := fun b => by
    by_contra hb
    exact disjoint_left.1 hfC hb (mem_range_self b)
  -- the lift of the ball
  choose g hg using fun b => hsurj ⟨f b, interior_subset (hfr b).1⟩
  have hgF : ∀ b, g b ∈ (π ⁻¹' (Subtype.val ⁻¹' F))ᶜ := fun b hb => by
    rw [mem_preimage, hg b] at hb
    exact (hfr b).2 hb
  have huniq : ∀ b x, (π x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = f b → x = g b := by
    intro b x hx
    have hxb : π x = π (g b) := Subtype.ext (by rw [hx, hg b])
    refine hinj (fun hxF => hgF b ?_) (hgF b) hxb
    rwa [mem_preimage, ← hxb]
  have hgc : Continuous g := by
    refine continuous_iff_isClosed.2 fun K hK => ?_
    have hK' : g ⁻¹' K = f ⁻¹' (Subtype.val '' (π '' K)) := by
      ext b
      constructor
      · exact fun hb => ⟨π (g b), mem_image_of_mem π hb, by rw [hg b]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxb⟩
        rwa [huniq b x hxb] at hx
    rw [hK']
    exact ((hK.isCompact.image hcont).image continuous_subtype_val).isClosed.preimage hf.continuous
  have hgi : Function.Injective g := fun a b hab =>
    hf.injective (congrArg Subtype.val ((hg a).symm.trans ((congrArg π hab).trans (hg b))))
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have himage : ∀ B, g '' B = π ⁻¹' (Subtype.val ⁻¹' (f '' B)) := fun B => by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, by rw [hg b]⟩
    · rintro ⟨b, hb, hbx⟩
      exact ⟨b, hb, (huniq b x hbx.symm).symm⟩
  refine ⟨g, (hgc.isClosedEmbedding hgi).isEmbedding, ?_, ?_⟩
  · rw [himage]
    exact (ho.preimage continuous_subtype_val).preimage hcont
  · rw [himage, hfS]
    ext x
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (hinj (hoff (v, 0)) (fun hxF => hoff (v, 0) (by
        rwa [mem_preimage, ← Subtype.ext hv] at hxF)) (Subtype.ext hv)).symm ▸ rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩

end SkeinStructure.StateSurface
