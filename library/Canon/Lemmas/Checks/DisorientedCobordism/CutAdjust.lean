/-
Adjusting maps of disoriented surfaces cut open along the ends.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutType
import Canon.Lemmas.Manifold.StripSlide
import Canon.Lemmas.Topology.FinitePieces

/-!
# Adjusting along the ends

A homeomorphism of two disoriented surfaces cut open, which respects the sides of the seams, carries
the intervals of the ends to each other, but may change their parameters.  A slide along the
intervals makes it respect these too.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.Cut.exists_freeCollar_eq_of_mem_free`: the free boundary is
  made of the intervals of the ends.
* `ClarkMorrisonWalker.SmoothCobordism.Cut.exists_adjustment`: the slide.
-/

open Set Filter Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism.Cut

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M M' : SmoothCobordism S T}

/-- The free boundary is made of the intervals of the ends. -/
theorem exists_freeCollar_eq_of_mem_free (C : M.Cut) {x : C.surface.carrier}
    (hx : x ∈ C.surface.free) : ∃ i s, C.freeCollar i (halfLineMk 0, s) = x := by
  obtain ⟨hxe, hxc, hxi⟩ := C.surface.mem_free_iff.1 hx
  by_cases hxs : C.glue x ∈ M.seam
  · rcases (C.glue_mem_seam_iff x).1 hxs with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
    · obtain ⟨e, rfl⟩ : ∃ e, s = time e := by
        by_contra! h
        exact hxi (a, b) s ⟨lt_of_le_of_ne s.2.1 fun h' => h true (Subtype.ext h'.symm),
          lt_of_le_of_ne s.2.2 fun h' => h false (Subtype.ext h')⟩ rfl
      rw [← C.corner_endMark]
      obtain ⟨i, h | h⟩ := exists_start_or_finish (C.endMark a e) b
      · exact ⟨i, 0, by rw [C.freeCollar_start, h]⟩
      · exact ⟨i, 1, by rw [C.freeCollar_finish, h]⟩
    · exact absurd rfl (hxc _ z)
  · obtain ⟨y, -, hy⟩ := M.bijOn_boundary.surjOn
      (((C.isLocalDiffeomorphAt_glue x hxs).isBoundaryPoint_iff (by simp)).1 hxe)
    rcases y with m | ⟨c, z⟩ | ⟨i, t, ht⟩
    · exact absurd (hy ▸ M.mark_mem_seam m) hxs
    · obtain ⟨w, hw⟩ := C.exists_glue_circleEnd_eq c z
      exact absurd (C.eq_of_glue_eq (hy.symm.trans hw.symm) hxs).symm (hxc _ w)
    · exact ⟨i, ⟨t, Ioo_subset_Icc_self ht⟩, (C.eq_of_glue_eq
        (hy.symm.trans (C.glue_freeCollar_zero i ⟨t, Ioo_subset_Icc_self ht⟩).symm) hxs).symm⟩

theorem isOpenEmbedding_freeCollar (C : M.Cut) (i : EndInterval S T) :
    IsOpenEmbedding (C.freeCollar i) :=
  (C.isLocalDiffeomorph_freeCollar i).isLocalHomeomorph.isOpenEmbedding_of_injective
    (C.injective_freeCollar i)

/-- An interval of an end, in the surface cut open. -/
theorem isClosedEmbedding_freeCollar_zero (C : M.Cut) (i : EndInterval S T) :
    IsClosedEmbedding fun s => C.freeCollar i (halfLineMk 0, s) :=
  ((C.isOpenEmbedding_freeCollar i).continuous.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => congrArg Prod.snd (C.injective_freeCollar i h)

variable (C : M.Cut) (C' : M'.Cut) (eA : C.Arc ≃ C'.Arc) (eL : C.Loop ≃ C'.Loop)
  (ψ : C.surface.carrier ≃ₜ C'.surface.carrier)

/-- **Adjustment.**  A homeomorphism of two disoriented surfaces cut open, followed by a slide along
the ends, respects the parameters of the ends.  Every component has points near which nothing
slides. -/
theorem exists_adjustment (hb : ∀ x, ψ x ∈ C'.surface.edge ↔ x ∈ C.surface.edge)
    (hs : ∀ a, C'.start (eA a) = C.start a) (hf : ∀ a, C'.finish (eA a) = C.finish a)
    (hi : ∀ a b s, ψ (C.surface.intervalEnd (a, b) s) = C'.surface.intervalEnd (eA a, b) s)
    (hl : ∀ l b z,
      ψ (C.surface.circleEnd (inl (l, b)) z) = C'.surface.circleEnd (inl (eL l, b)) z)
    (hc : ∀ c z, ψ (C.surface.circleEnd (inr c) z) = C'.surface.circleEnd (inr c) z) :
    ∃ θ : C'.surface.carrier ≃ₜ C'.surface.carrier,
      (∀ a s, θ (C'.surface.intervalEnd a s) = C'.surface.intervalEnd a s) ∧
      (∀ c z, θ (C'.surface.circleEnd c z) = C'.surface.circleEnd c z) ∧
      (∀ i s, θ (ψ (C.freeCollar i (halfLineMk 0, s))) = C'.freeCollar i (halfLineMk 0, s)) ∧
      (∀ x, ConnectedComponents.mk (θ x) = ConnectedComponents.mk x) ∧
      ∀ p, ∃ x, ConnectedComponents.mk x = p ∧ ∀ᶠ y in 𝓝 x, θ y = y := by
  have hend : ∀ a e, C'.endMark (eA a) e = C.endMark a e := fun a e => by
    cases e
    · exact hf a
    · exact hs a
  have hcorner : ∀ k, ψ (C.corner k) = C'.corner k := fun k => by
    have h : eA (C.arcAt k.1) = C'.arcAt k.1 := by
      rw [← C'.arcAt_endMark (eA (C.arcAt k.1)) k.1.isEntry, hend, C.endMark_arcAt]
    rw [corner, hi, h]
    rfl
  -- the change of parameter of an interval
  have hg : ∀ i s, ∃ u, C.freeCollar i (halfLineMk 0, u) =
      ψ.symm (C'.freeCollar i (halfLineMk 0, s)) := by
    intro i s
    have hγ : Continuous fun s => ψ.symm (C'.freeCollar i (halfLineMk 0, s)) :=
      ψ.symm.continuous.comp (C'.isClosedEmbedding_freeCollar_zero i).continuous
    have hmem : ∀ s, ψ.symm (C'.freeCollar i (halfLineMk 0, s)) ∈ C.surface.free := fun s => by
      obtain ⟨h1, h2, h3⟩ := C'.surface.mem_free_iff.1 (C'.freeCollar_mem_free i s)
      refine C.surface.mem_free_iff.2 ⟨?_, fun c z h => ?_, fun a t ht h => ?_⟩
      · rwa [← hb, ψ.apply_symm_apply]
      · have h4 := (congrArg ψ h).trans (ψ.apply_symm_apply _)
        rcases c with l | c
        · exact h2 _ z ((hl l.1 l.2 z).symm.trans h4)
        · exact h2 _ z ((hc c z).symm.trans h4)
      · exact h3 _ t ht ((hi a.1 a.2 t).symm.trans ((congrArg ψ h).trans (ψ.apply_symm_apply _)))
    refine FinitePieces.subset_of_inter_nonempty
      (C := fun j => range fun s => C.freeCollar j (halfLineMk 0, s))
      (fun j => (C.isClosedEmbedding_freeCollar_zero j).isClosed_range)
      (fun j j' h => (C.disjoint_freeCollar h).mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _)) (isPreconnected_range hγ) ?_ (i := i)
      ⟨_, ⟨0, rfl⟩, 0, ?_⟩ ⟨s, rfl⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨j, u, h⟩ := C.exists_freeCollar_eq_of_mem_free (hmem t)
      exact mem_iUnion.2 ⟨j, u, h⟩
    · dsimp only
      rw [C'.freeCollar_start, C.freeCollar_start, ← hcorner, ψ.symm_apply_apply]
  choose g hg using hg
  have hg' : ∀ i s, ψ (C.freeCollar i (halfLineMk 0, g i s)) = C'.freeCollar i (halfLineMk 0, s) :=
    fun i s => by rw [hg, ψ.apply_symm_apply]
  have hinj : ∀ i, Injective fun s => C.freeCollar i (halfLineMk 0, s) := fun i =>
    (C.isClosedEmbedding_freeCollar_zero i).injective
  have hinj' : ∀ i, Injective fun s => C'.freeCollar i (halfLineMk 0, s) := fun i =>
    (C'.isClosedEmbedding_freeCollar_zero i).injective
  have hgc : ∀ i, Continuous (g i) := fun i =>
    (C.isClosedEmbedding_freeCollar_zero i).isInducing.continuous_iff.2
      ((ψ.symm.continuous.comp (C'.isClosedEmbedding_freeCollar_zero i).continuous).congr
        fun s => (hg i s).symm)
  have hg0 : ∀ i, g i 0 = 0 := fun i => hinj i <| ψ.injective <| by
    dsimp only
    rw [hg', C'.freeCollar_start, C.freeCollar_start, hcorner]
  have hg1 : ∀ i, g i 1 = 1 := fun i => hinj i <| ψ.injective <| by
    dsimp only
    rw [hg', C'.freeCollar_finish, C.freeCollar_finish, hcorner]
  have hgm : ∀ i, StrictMono (g i) := fun i =>
    (hgc i).strictMono_of_inj_boundedOrder ((hg0 i).trans_le (zero_le_one.trans_eq (hg1 i).symm))
      fun s t h => hinj' i <| by
        dsimp only
        rw [← hg', ← hg', h]
  obtain ⟨θ, hθ, hθ'⟩ := exists_stripSlide C'.isOpenEmbedding_freeCollar C'.disjoint_freeCollar
    hgc hgm hg0 hg1
  have hside : ∀ x, C'.glue x ∈ M'.seam → θ x = x := fun x hx => by
    by_cases h : ∃ i, x ∈ range (C'.freeCollar i)
    · obtain ⟨i, ⟨t, s⟩, rfl⟩ := h
      rw [hθ, stripSlide_of_eq]
      rcases (C'.glue_freeCollar_mem_seam_iff i (t, s)).1 hx with h | h
      · rw [show s = 0 from h, hg0]
      · rw [show s = 1 from h, hg1]
    · exact hθ' x (not_exists.1 h)
  have hmk : ∀ i p q,
      ConnectedComponents.mk (C'.freeCollar i p) = ConnectedComponents.mk (C'.freeCollar i q) := by
    have : PreconnectedSpace (EuclideanHalfSpace 1) :=
      Subtype.preconnectedSpace EuclideanHalfSpace.convex.isPreconnected
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    exact fun i => MarkedSurface.mk_eq_mk_of_preconnectedSpace
      (C'.isOpenEmbedding_freeCollar i).continuous
  refine ⟨θ, fun a s => hside _ ((C'.glue_mem_seam_iff _).2 (.inl ⟨a.1, a.2, s, rfl⟩)),
    fun c z => ?_, fun i s => ?_, fun x => ?_, fun p => ?_⟩
  · by_cases h : ∃ i, C'.surface.circleEnd c z ∈ range (C'.freeCollar i)
    · obtain ⟨i, ⟨t, s⟩, h⟩ := h
      have h1 : (t, s) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :=
        ((C'.isLocalDiffeomorph_freeCollar i (t, s)).isBoundaryPoint_iff (by simp)).2
          (h ▸ C'.surface.circleEnd_mem_edge c z)
      rw [ModelWithCorners.boundary_prod, boundary_Icc] at h1
      rcases h1 with h1 | h1
      · rw [← h, hθ, stripSlide_of_eq]
        rcases h1.2 with h2 | h2
        · rw [show s = 0 from h2, hg0]
        · rw [show s = 1 from h2, hg1]
      · obtain rfl : t = halfLineMk 0 := (MarkedSurface.isBoundaryPoint_halfLine_iff t).1 h1.1
        exact ((C'.surface.mem_free_iff.1 (C'.freeCollar_mem_free i s)).2.1 c z h.symm).elim
    · exact hθ' _ (not_exists.1 h)
  · obtain ⟨u, rfl⟩ := mem_range_of_exists_le_of_exists_ge (hgc i)
      ⟨0, (hg0 i).trans_le (show 0 ≤ s from s.2.1)⟩
      ⟨1, (show s ≤ 1 from s.2.2).trans_eq (hg1 i).symm⟩
    rw [hg', hθ, stripSlide_zero]
  · by_cases h : ∃ i, x ∈ range (C'.freeCollar i)
    · obtain ⟨i, p, rfl⟩ := h
      rw [hθ]
      exact hmk i _ _
    · rw [hθ' x (not_exists.1 h)]
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
    by_cases h : ∃ i q, ConnectedComponents.mk (C'.freeCollar i q) = ConnectedComponents.mk x
    · obtain ⟨i, q, h⟩ := h
      refine ⟨C'.freeCollar i (halfLineMk 2, 0), (hmk i _ q).trans h, ?_⟩
      rw [← (C'.isOpenEmbedding_freeCollar i).map_nhds_eq, eventually_map]
      have h1 : ∀ᶠ r : HalfStrip in 𝓝 (halfLineMk 2, 0), 1 < halfLineCoord r.1 :=
        (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
          (lt_mem_nhds (by simp [halfLineCoord_mk_of_nonneg zero_le_two]))
      filter_upwards [h1] with r hr
      rw [hθ, stripSlide_of_one_le hr.le]
    · refine ⟨x, rfl, (C'.eventually_mk_eq x).mono fun y hy => hθ' y ?_⟩
      rintro i ⟨q, rfl⟩
      exact h ⟨i, q, hy⟩

end ClarkMorrisonWalker.SmoothCobordism.Cut
