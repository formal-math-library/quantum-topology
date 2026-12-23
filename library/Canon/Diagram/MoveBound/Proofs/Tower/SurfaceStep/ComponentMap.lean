/-
The bounded map of two matched cut surfaces, component by component.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutMatch
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Skeleton
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Glue

/-!
# The map of matched components

The components of two matched cuts are placed discs that meet only in their rims.  A map of the
boundaries and the arcs that carries rim to rim is extended disc by disc.

## Main results

* `LowDimensionalTopology.Tower.exists_componentMap`: **the map, component by component**.
-/

open Set Finset Canon Canon.TriangleSurface Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

section

variable {α : Type*} [DecidableEq α]

/-- The component of a triangle of a component. -/
theorem component_eq_of_mem {S : Finset (Finset α)} {u t : Finset α}
    (ht : t ∈ component S u) : component S t = component S u := by
  ext x
  rw [mem_component, mem_component]
  exact and_congr_right fun _ => ⟨(mem_component.1 ht).2.trans,
    (reflTransGen_adj_symm (mem_component.1 ht).2).trans⟩

/-- Components of a surface with a common vertex are equal. -/
theorem component_eq_of_mem_vertices {S : Finset (Finset α)} (hS : IsSurface S) {u v : Finset α}
    {z : α} (hu : z ∈ vertices (component S u)) (hv : z ∈ vertices (component S v)) :
    component S u = component S v := by
  obtain ⟨t, ht, hzt⟩ := TriangleSurface.mem_vertices.1 hu
  rw [← component_eq_of_mem ht, component_eq_of_mem
    ((hS.isSaturated_component v).2 t (mem_component.1 ht).1 z hzt hv)]

end

section

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {S : Finset (Finset α)} {W : Finset α}
  {ψ : α → α → FreeGroup (β × β)} {lab : α → β × β} {L : α → β → ZMod 2}

omit [LinearOrder β] in
/-- The triangle under a triangle of a component. -/
theorem image_fst_mem_of_mem_component {u s : Finset (α × Option Bool)}
    (hs : s ∈ component (cutSurface S W ψ) u) : s.image Prod.fst ∈ S := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (mem_component.1 hs).1
  rwa [image_fst_cutLift]

variable (hA : IsLetteredSurface S W ψ lab L)
include hA

/-- **Two components meet only in their rims.** -/
theorem IsLetteredSurface.exists_rim_edge {u v s t : Finset (α × Option Bool)}
    (hne : component (cutSurface S W ψ) u ≠ component (cutSurface S W ψ) v)
    (hs : s ∈ component (cutSurface S W ψ) u) (ht : t ∈ component (cutSurface S W ψ) v)
    (hst : (s.image Prod.fst ∩ t.image Prod.fst).Nonempty) :
    ∃ e ∈ boundary (component (cutSurface S W ψ) u),
      s.image Prod.fst ∩ t.image Prod.fst ⊆ e.image Prod.fst := by
  classical
  have hcut := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  have hsat := hcut.isSaturated_component u
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (mem_component.1 hs).1
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (mem_component.1 ht).1
  rw [image_fst_cutLift, image_fst_cutLift] at hst ⊢
  -- a common vertex is on an arc, as the components have no common copy
  have harc : ∀ x ∈ a ∩ c, x ∈ arcVertices S W := fun x hx => by
    by_contra hxA
    obtain ⟨hxa, hxc⟩ := Finset.mem_inter.1 hx
    refine hne (component_eq_of_mem_vertices hcut (z := cutLift S W ψ a x) ?_ ?_)
    · exact TriangleSurface.mem_vertices.2 ⟨_, hs, Finset.mem_image_of_mem _ hxa⟩
    · exact TriangleSurface.mem_vertices.2 ⟨_, ht, Finset.mem_image.2
        ⟨x, hxc, by simp [cutLift, hxA]⟩⟩
  by_cases hone : (a ∩ c).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hone
    have hxA : x ∈ arcVertices S W := harc x (hx ▸ Finset.mem_singleton_self x)
    have hxa : x ∈ a := (Finset.mem_inter.1 (hx ▸ Finset.mem_singleton_self x : x ∈ a ∩ c)).1
    obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 (mem_vertices_boundary_of_isSaturated hsat
      (TriangleSurface.mem_vertices.2 ⟨_, hs, Finset.mem_image_of_mem _ hxa⟩)
      (show cutLift S W ψ a x ∈ vertices (boundary (cutSurface S W ψ)) by
        rw [cutLift, if_pos hxA]
        exact hA.both_sides hxA _))
    refine ⟨e, he, ?_⟩
    rw [hx, Finset.singleton_subset_iff]
    exact Finset.mem_image.2 ⟨_, hxe, cutLift_fst⟩
  have hpos := hst.card_pos
  obtain ⟨e, heac, he2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (a ∩ c).card by omega)
  have heS : e ∈ edges S :=
    TriangleSurface.mem_edges.2 ⟨he2, a, ha, heac.trans Finset.inter_subset_left⟩
  have heA : e ⊆ arcVertices S W := fun x hx => harc x (heac hx)
  -- a triangle has a corner off the midpoints
  have hac : a ∩ c ⊆ e := by
    obtain ⟨x, hx, hxW⟩ := hA.marked.exists_old a ha
    refine (Finset.eq_of_subset_of_card_le heac ?_).ge
    have : (a ∩ c).card < a.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.inter_subset_left, fun h => hxW (arcVertices_subset (harc x (h.symm ▸ hx)))⟩)
    rw [hA.surface.card_eq a ha] at this
    omega
  have hea : e ⊆ a := heac.trans Finset.inter_subset_left
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
  exact ⟨e.image (cutLift S W ψ a), hA.mem_boundary_component
    ((mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).2
      ⟨a, ha, e, heS, hea, .inr heA, rfl⟩) (Finset.mem_image_of_mem _ hx)
    (TriangleSurface.mem_vertices.2 ⟨_, hs, Finset.mem_image_of_mem _ (hea hx)⟩),
    by rwa [image_fst_cutLift]⟩

end

variable {V W β : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] [LinearOrder β]

/-- **The rims of the components**: the boundary and the arcs. -/
theorem IsLetteredSurface.iUnion_rim {S : Finset (Finset V)} {M : Finset V}
    {ψ : V → V → FreeGroup (β × β)} {lab : V → β × β} {L : V → β → ZMod 2}
    (hA : IsLetteredSurface S M ψ lab L) :
    (⋃ u ∈ cutSurface S M ψ, ⋃ f ∈ boundary (component (cutSurface S M ψ) u),
      convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool)))) =
      (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∪
        ⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V) := by
  classical
  have hcut := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  ext z
  simp only [mem_iUnion, mem_union, Finset.mem_filter, exists_prop]
  constructor
  · rintro ⟨u, -, f, hf, hz⟩
    obtain ⟨t, -, e, he, -, hor, rfl⟩ := (mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).1
      ((hcut.isSaturated_component u).mem_boundary_iff.1 hf).1
    rw [← Finset.coe_image, image_fst_cutLift] at hz
    exact hor.imp (fun h => ⟨e, h, hz⟩) fun h => ⟨e, ⟨he, h⟩, hz⟩
  · intro h
    obtain ⟨e, he, hor, hz⟩ : ∃ e ∈ edges S, (e ∈ boundary S ∨ e ⊆ arcVertices S M) ∧
        z ∈ convexHull ℝ (e : Set V) := by
      rcases h with ⟨e, he, hz⟩ | ⟨e, ⟨he, hA'⟩, hz⟩
      exacts [⟨e, boundary_subset_edges he, .inl he, hz⟩, ⟨e, he, .inr hA', hz⟩]
    obtain ⟨he2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
    refine ⟨_, Finset.mem_image_of_mem _ ht, e.image (cutLift S M ψ t), hA.mem_boundary_component
      ((mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).2 ⟨t, ht, e, he, het, hor, rfl⟩)
      (Finset.mem_image_of_mem _ hx) (TriangleSurface.mem_vertices.2
        ⟨_, mem_component.2 ⟨Finset.mem_image_of_mem _ ht, .refl⟩,
          Finset.mem_image_of_mem _ (het hx)⟩), ?_⟩
    rwa [← Finset.coe_image, image_fst_cutLift]

variable [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DecidableEq W]

/-- The pieces of the map of the components. -/
theorem componentMap_bound {a b d l : ℕ} (hl : l ≤ a) :
    iteratedExp 28 (a + b + iteratedExp 4 (a + b + 10) + d + l + 10) ≤
      iteratedExp 40 (a + b + d + 10) := by
  set x := a + b + d + 10
  have hx : 0 < x := by omega
  have hN : iteratedExp 4 (a + b + 10) ≤ iteratedExp 4 x := iteratedExp_mono_right 4 (by omega)
  have h4 := self_le_iteratedExp 4 x
  have h2 : 4 * iteratedExp 4 x ≤ iteratedExp 6 x := by
    have : 2 * iteratedExp 4 x ≤ iteratedExp 5 x := two_mul_iteratedExp_le 4 hx
    have : 2 * iteratedExp 5 x ≤ iteratedExp 6 x := two_mul_iteratedExp_le 5 hx
    omega
  calc iteratedExp 28 (a + b + iteratedExp 4 (a + b + 10) + d + l + 10)
      ≤ iteratedExp 28 (iteratedExp 6 x) := iteratedExp_mono_right 28 (by omega)
    _ = iteratedExp (28 + 6) x := (iteratedExp_add 28 6 x).symm
    _ ≤ iteratedExp 40 x := iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- **The map, component by component.** -/
theorem exists_componentMap
    {S : Finset (Finset V)} {M : Finset V} {ψ : V → V → FreeGroup (β × β)} {lab : V → β × β}
    {Lc : V → β → ZMod 2} {S' : Finset (Finset W)} {M' : Finset W}
    {ψ' : W → W → FreeGroup (β × β)} {lab' : W → β × β} {Lc' : W → β → ZMod 2} {h : V → W}
    {d : ℕ} (hd : Module.finrank ℝ V ≤ d ∧ Module.finrank ℝ W ≤ d)
    (hS : HasUniqueWeights S) (hS' : HasUniqueWeights S')
    (hA : IsLetteredSurface S M ψ lab Lc) (hB : IsLetteredSurface S' M' ψ' lab' Lc')
    (hh : IsBoundaryMatch S M ψ lab Lc S' M' ψ' lab' Lc' h)
    (hdisc : ∀ u ∈ cutSurface S' M' ψ', IsDisc (component (cutSurface S' M' ψ') u))
    (hsep : ∀ z₁ z₂, IsEndLift S' M' ψ' z₁ → IsEndLift S' M' ψ' z₂ →
      cutClass Lc' lab' z₁ = cutClass Lc' lab' z₂ → ∀ u ∈ cutSurface S' M' ψ',
        z₁ ∈ TriangleSurface.vertices (component (cutSurface S' M' ψ') u) →
        z₂ ∈ TriangleSurface.vertices (component (cutSurface S' M' ψ') u)) :
    ∃ G : V → W,
      HasPiecesOn (iteratedExp 40 (S.card + S'.card + d + 10)) G
        (⋃ s ∈ S, convexHull ℝ (s : Set V)) ∧
      ContinuousOn G (⋃ s ∈ S, convexHull ℝ (s : Set V)) ∧
      BijOn G (⋃ s ∈ S, convexHull ℝ (s : Set V)) (⋃ s ∈ S', convexHull ℝ (s : Set W)) ∧
      HasPiecesOn (iteratedExp 40 (S.card + S'.card + d + 10))
        (Function.invFunOn G (⋃ s ∈ S, convexHull ℝ (s : Set V)))
        (⋃ s ∈ S', convexHull ℝ (s : Set W)) ∧
      EqOn G (linearExtend (boundary S) h) (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∧
      (∀ i, G '' (⋃ e ∈ (edges S).filter (fun e => e ⊆ arcVertices S M ∧ ∀ w ∈ e, lab w = i),
          convexHull ℝ (e : Set V)) =
        ⋃ e ∈ (edges S').filter (fun e => e ⊆ arcVertices S' M' ∧ ∀ w ∈ e, lab' w = i),
          convexHull ℝ (e : Set W)) ∧
      ∀ u ∈ cutSurface S M ψ, ∃ u' ∈ cutSurface S' M' ψ',
        IsDisc (component (cutSurface S M ψ) u) ∧
        Set.InjOn Prod.fst
          (TriangleSurface.vertices (component (cutSurface S M ψ) u) : Set (V × Option Bool)) ∧
        Set.InjOn Prod.fst
          (TriangleSurface.vertices (component (cutSurface S' M' ψ') u') :
            Set (W × Option Bool)) ∧
        (∀ z, IsEndLift S M ψ z →
          (z ∈ TriangleSurface.vertices (component (cutSurface S M ψ) u) ↔
            (h z.1, z.2) ∈ TriangleSurface.vertices (component (cutSurface S' M' ψ') u'))) ∧
        G '' (⋃ f ∈ component (cutSurface S M ψ) u,
            convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool)))) =
          ⋃ f ∈ component (cutSurface S' M' ψ') u',
            convexHull ℝ (Prod.fst '' (f : Set (W × Option Bool))) := by
  classical
  obtain ⟨hmap, -, hdiscA, hfwd, hbwd, hinjA⟩ := exists_matched_components hA hB hh hdisc hsep
  obtain ⟨g, hgN, hgc, hgi, hgb, hgarc, hgrim⟩ := exists_skeletonMap hS hS' hA hB hh
  have hcut := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  have hcut' := isSurface_cutSurface hB.surface hB.cocycle hB.marked hB.zero
  set C := (cutSurface S M ψ).image (component (cutSurface S M ψ)) with hC
  choose rep hrep hrepC using fun i : Fin C.card => Finset.mem_image.1 (C.equivFin.symm i).2
  choose mate hmate hiff using fun i => hfwd (rep i) (hrep i)
  have hidx : ∀ u ∈ cutSurface S M ψ, ∃ i,
      component (cutSurface S M ψ) (rep i) = component (cutSurface S M ψ) u := fun u hu =>
    ⟨C.equivFin ⟨_, Finset.mem_image_of_mem _ hu⟩, by rw [hrepC, Equiv.symm_apply_apply]⟩
  have hrepne : ∀ i j, i ≠ j →
      component (cutSurface S M ψ) (rep i) ≠ component (cutSurface S M ψ) (rep j) :=
    fun i j hij h => hij (C.equivFin.symm.injective (Subtype.ext (by rw [← hrepC i, ← hrepC j, h])))
  -- one component of the second cut is matched to one of the first alone
  have hend : ∀ u ∈ cutSurface S M ψ, ∀ i,
      component (cutSurface S M ψ) (rep i) = component (cutSurface S M ψ) u →
      ∀ u' ∈ cutSurface S' M' ψ', (∀ z, IsEndLift S M ψ z →
        (z ∈ vertices (component (cutSurface S M ψ) u) ↔
          (h z.1, z.2) ∈ vertices (component (cutSurface S' M' ψ') u'))) →
      component (cutSurface S' M' ψ') (mate i) = component (cutSurface S' M' ψ') u' := by
    intro u hu i hi u' _ hu'
    obtain ⟨-, z, hz, hzu⟩ := hA.exists_end_mem hu
    exact component_eq_of_mem_vertices hcut' ((hiff i z hz).1 (hi ▸ hzu)) ((hu' z hz).1 hzu)
  have hmatene : ∀ i j, i ≠ j →
      component (cutSurface S' M' ψ') (mate i) ≠ component (cutSurface S' M' ψ') (mate j) := by
    intro i j hij e
    obtain ⟨-, z, hz, hzu⟩ := hA.exists_end_mem (hrep i)
    exact hrepne i j hij (component_eq_of_mem_vertices hcut hzu
      ((hiff j z hz).2 (e ▸ (hiff i z hz).1 hzu)))
  have hrim : (⋃ i, ⋃ f ∈ boundary (component (cutSurface S M ψ) (rep i)),
      convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool)))) =
      (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∪
        ⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V) := by
    rw [← hA.iUnion_rim]
    refine Subset.antisymm (iUnion_subset fun i => subset_biUnion_of_mem
      (u := fun u => ⋃ f ∈ boundary (component (cutSurface S M ψ) u),
        convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool)))) (hrep i))
      (iUnion₂_subset fun u hu => ?_)
    obtain ⟨i, hi⟩ := hidx u hu
    rw [← hi]
    exact subset_iUnion (fun i => ⋃ f ∈ boundary (component (cutSurface S M ψ) (rep i)),
      convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool)))) i
  have hl : C.card ≤ S.card := Finset.card_image_le.trans Finset.card_image_le
  obtain ⟨G, hGN, hGc, hGb, hGg, hGcomp, hGinv⟩ := exists_glue_discs hS hS'
    (K := fun i => component (cutSurface S M ψ) (rep i))
    (D := fun i => component (cutSurface S' M' ψ') (mate i))
    (p := (Prod.fst : V × Option Bool → V)) (q := (Prod.fst : W × Option Bool → W))
    (fun i => hdiscA _ (hrep i)) (fun i => hdisc _ (hmate i))
    (fun i => hinjA _ (hrep i)) (fun i => hB.injOn_fst_component (hmate i))
    (fun i s hs => image_fst_mem_of_mem_component hs)
    (fun i s hs => image_fst_mem_of_mem_component hs)
    (fun t ht => by
      obtain ⟨i, hi⟩ := hidx _ (Finset.mem_image_of_mem _ ht)
      exact ⟨i, _, hi ▸ mem_component.2 ⟨Finset.mem_image_of_mem _ ht, .refl⟩, image_fst_cutLift t⟩)
    (fun t ht => by
      have hu' : t.image (cutLift S' M' ψ' t) ∈ cutSurface S' M' ψ' :=
        Finset.mem_image_of_mem _ ht
      obtain ⟨u, hu, hu''⟩ := hbwd _ hu'
      obtain ⟨i, hi⟩ := hidx u hu
      exact ⟨i, _, (hend u hu i hi _ hu' hu'').symm ▸ mem_component.2 ⟨hu', .refl⟩,
        image_fst_cutLift t⟩)
    (fun i j hij s hs t ht => hA.exists_rim_edge (hrepne i j hij) hs ht)
    (fun i j hij s hs t ht => hB.exists_rim_edge (hmatene i j hij) hs ht)
    (n := S.card + S'.card) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩ hd
    (hrim ▸ hgN) (hrim ▸ hgc) (hrim ▸ hgi)
    (fun i => hgrim _ (hrep i) _ (hmate i) (hiff i))
  have hb := componentMap_bound (b := S'.card) (d := d) hl
  rw [hrim] at hGg
  refine ⟨G, hGN.mono hb, hGc, hGb, hGinv.mono hb,
    (hGg.mono subset_union_left).trans hgb, fun c => ?_, fun u hu => ?_⟩
  · have hsub : (⋃ e ∈ (edges S).filter (fun e => e ⊆ arcVertices S M ∧ ∀ w ∈ e, lab w = c),
        convexHull ℝ (e : Set V)) ⊆
        ⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V) :=
      biUnion_subset_biUnion_left fun e he => by
        simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.1⟩
    rw [(hGg.mono (hsub.trans subset_union_right)).image_eq, hgarc c]
  · obtain ⟨i, hi⟩ := hidx u hu
    refine ⟨mate i, hmate i, hdiscA u hu, hinjA u hu, hB.injOn_fst_component (hmate i),
      fun z hz => hi ▸ hiff i z hz, ?_⟩
    rw [← hi]
    exact hGcomp i

end LowDimensionalTopology.Tower
