/-
The inner side from its pieces in the tetrahedra.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CapCell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalSides
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs

/-!
# Gluing the inner parts of the tetrahedra

When the level crosses each segment from the vertex once and cuts from each tetrahedron a disc and
an inner cell, the inner side is the cone over the level: the inner segments go to the segments
from the apex, the inner parts of the triangles to the caps over the arcs, and those of the
tetrahedra to the caps over the discs, each time extending the map on the boundaries.

## Main results

* `Canon.Ends.IsSignedSubdivision.isConeLike_of_cells`: the cone.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  [FiniteDimensional ℝ E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}
  {N : E → ℕ}

/-- **The inner side is a cone over the level when its parts in the tetrahedra are cells.** -/
theorem IsSignedSubdivision.isConeLike_of_cells (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos)
    (hN : IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite)
      (posVertices K P h.finite) 1 N)
    (hpos : pos) (hD : ∀ t ∈ baseTriangles K₀ v hK₀.finite, IsDisc (pieceSurface h.finite P v t))
    (hW : ∀ t ∈ baseTriangles K₀ v hK₀.finite,
      IsPLCell 2 (nonposSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E))
        ((levelSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E)) ∪
          (nonposSet K P ∩ sideUnion v t))) :
    IsConeLike K v P := by
  classical
  set T₀ := baseTriangles K₀ v hK₀.finite
  set L := levelSet K P
  let apex : E × ℝ := (0, 1)
  let hull : Finset E → Set E := fun ρ ↦ convexHull ℝ ((insert v ρ : Finset E) : Set E)
  have hLc : IsClosed L := (isCompact_levelSet h.finite).isClosed
  have hvL : v ∉ L := (h.notMem_levelSet hK₀.vertex_mem).1
  have hLn : L ⊆ nonposSet K P := levelSet_subset.trans inter_subset_left
  have hface : ∀ t ∈ T₀, ∀ ρ ⊆ t, insert v ρ ∈ K₀.faces := fun t ht ρ hρ ↦
    K₀.down_closed (hK₀.tetrahedron ht).1 (Finset.insert_subset_insert v hρ)
      (Finset.insert_nonempty v ρ)
  have hvert : ∀ t ∈ T₀, ∀ {w}, w ∈ t → w ∈ vertices T₀ := fun t ht w hw ↦
    mem_vertices.2 ⟨t, ht, hw⟩
  -- faces at the vertex meet in the face on the common part
  have hinter : ∀ {t t' ρ ρ' : Finset E}, t ∈ T₀ → t' ∈ T₀ → ρ ⊆ t → ρ' ⊆ t' → ∀ {x},
      x ∈ hull ρ → x ∈ hull ρ' → x ∈ hull (ρ ∩ ρ') := fun {t t' ρ ρ'} ht ht' hρ hρ' {x} hx hx' ↦ by
    have := K₀.inter_subset_convexHull (hface t ht ρ hρ) (hface t' ht' ρ' hρ') ⟨hx, hx'⟩
    rwa [← Finset.coe_inter, ← Finset.insert_inter_distrib] at this
  have hhull1 : ∀ w, hull {w} = segment ℝ v w := fun w ↦ by
    simp only [hull, Finset.coe_pair, convexHull_pair]
  have hsmall : ∀ {ρ : Finset E}, ρ.card ≤ 1 → ∀ {x}, x ∈ hull ρ →
      x = v ∨ ∃ w ∈ ρ, x ∈ segment ℝ v w := fun {ρ} hc {x} hx ↦ by
    rcases ρ.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp only [hull, insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] at hx
      exact .inl hx
    · obtain rfl : ρ = {w} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hw, fun y hy ↦ Finset.card_le_one.1 hc y hy w hw⟩
      exact .inr ⟨w, hw, (hhull1 w).subset hx⟩
  choose! c hcv hcw hcL hcn using fun w (hw : w ∈ vertices T₀) ↦
    h.exists_crossing_point hK₀ hN hpos hw
  have hvw : ∀ {w}, v ∈ segment ℝ v w := fun {w} ↦ left_mem_segment ℝ v w
  have hvn : ∀ w ∈ vertices T₀, v ∈ nonposSet K P := fun w hw ↦
    ((hcn w hw).superset (left_mem_segment ℝ v (c w))).1
  have hcmem : ∀ w ∈ vertices T₀, c w ∈ L := fun w hw ↦ ((hcL w hw).superset rfl).1
  have hedge : ∀ e ∈ edges T₀, ∀ w ∈ e, w ∈ vertices T₀ := fun e he w hw ↦
    vertices_edges_subset (mem_vertices.2 ⟨e, he, hw⟩)
  -- two segments meet at the vertex, and so no two crossing points are equal
  have hsegs : ∀ w ∈ vertices T₀, ∀ w' ∈ vertices T₀, w ≠ w' → ∀ x,
      x ∈ segment ℝ v w → x ∈ segment ℝ v w' → x = v := fun w hw w' hw' hne x hx hx' ↦ by
    obtain ⟨t, ht, hwt⟩ := mem_vertices.1 hw
    obtain ⟨t', ht', hwt'⟩ := mem_vertices.1 hw'
    have := hinter ht ht' (Finset.singleton_subset_iff.2 hwt) (Finset.singleton_subset_iff.2 hwt')
      ((hhull1 w).superset hx) ((hhull1 w').superset hx')
    rw [Finset.singleton_inter_of_notMem (by simpa using hne)] at this
    exact (hsmall (by simp) this).elim id fun ⟨y, hy, _⟩ ↦ absurd hy (Finset.notMem_empty y)
  -- the first stage: the level and the segments
  let g₀ : E → E × ℝ := fun x ↦ if x = v then apex else flatten x
  have hg₀L : EqOn g₀ flatten L := fun x hx ↦ if_neg fun he : x = v ↦ hvL (he ▸ hx)
  have hg₀ : IsPiecewiseAffineBijOn g₀ (L ∪ {v}) (flatten '' L ∪ {apex}) := by
    refine ⟨isPiecewiseAffineOn_of_finite_cover (s := fun b : Bool ↦ cond b L {v})
      (fun b ↦ by cases b; exacts [isClosed_singleton, hLc]) ?_ fun b ↦ ?_, ?_, ?_, ?_⟩
    · rintro x (hx | hx)
      exacts [mem_iUnion.2 ⟨true, hx⟩, mem_iUnion.2 ⟨false, hx⟩]
    · cases b
      · exact ((isPiecewiseAffineOn_const apex _).congr fun x (hx : x = v) ↦ if_pos hx).mono
          inter_subset_right
      · exact ((isPiecewiseAffineOn_continuousAffineMap flatten _).congr hg₀L).mono
          inter_subset_right
    · rintro x (hx | (rfl : x = v))
      exacts [.inl ⟨x, hx, (hg₀L hx).symm⟩, .inr (if_pos rfl)]
    · rintro x (hx | (rfl : x = v)) y (hy | (rfl : y = _)) he
      · exact flatten_injective (by rwa [← hg₀L hx, ← hg₀L hy])
      · rw [hg₀L hx, show g₀ y = apex from if_pos rfl] at he
        exact absurd (congrArg Prod.snd he) (by simp [apex, flatten_apply])
      · rw [hg₀L hy, show g₀ x = apex from if_pos rfl] at he
        exact absurd (congrArg Prod.snd he) (by simp [apex, flatten_apply])
      · rfl
    · rintro _ (⟨x, hx, rfl⟩ | rfl)
      exacts [⟨x, .inl hx, hg₀L hx⟩, ⟨v, .inr rfl, if_pos rfl⟩]
  have hc₀ : IsClosed (L ∪ {v}) := hLc.union isClosed_singleton
  obtain ⟨g₁, hg₁, hg₁₀, hg₁seg⟩ := exists_extend_cells (ι := vertices T₀) hc₀ hg₀
    (B := fun w ↦ nonposSet K P ∩ segment ℝ v w) (R := fun w ↦ {v, c w})
    (B' := fun w ↦ capCone {c w}) (R' := fun w ↦ {apex, flatten (c w)})
    (fun w ↦ by rw [hcn w w.2]; exact GluingSpines.isPLCell_segment (hcv w w.2).symm)
    (fun w ↦ by
      rw [capCone_singleton]
      exact GluingSpines.isPLCell_segment fun he ↦ by
        simpa [flatten_apply] using congrArg Prod.snd he)
    (fun w ↦ by rw [image_pair, show g₀ v = apex from if_pos rfl, hg₀L (hcmem w w.2)])
    (fun w ↦ by
      refine Subset.antisymm ?_ ?_
      · rintro x ⟨⟨-, hx⟩, hxL | (rfl : x = v)⟩
        exacts [.inr ((hcL w w.2).subset ⟨hxL, hx⟩), .inl rfl]
      · rintro x (rfl | rfl)
        exacts [⟨⟨hvn w w.2, hvw⟩, .inr rfl⟩,
          ⟨⟨hLn (hcmem w w.2), hcw w w.2⟩, .inl (hcmem w w.2)⟩])
    (fun w ↦ by
      refine Subset.antisymm ?_ ?_
      · rintro p ⟨hp, hpL | (rfl : p = apex)⟩
        · have := capCone_inter_flatten.subset
            (show p ∈ capCone {c w} ∩ flatten '' L from ⟨hp, hpL⟩)
          obtain ⟨y, ⟨(rfl : y = c w), -⟩, rfl⟩ := this
          exact .inr rfl
        · exact .inl rfl
      · rintro p (rfl | rfl)
        exacts [⟨apex_mem_capCone (singleton_nonempty _), .inr rfl⟩,
          ⟨image_flatten_subset_capCone ⟨_, rfl, rfl⟩, .inl ⟨_, hcmem w w.2, rfl⟩⟩])
    (fun w w' hne x hx ↦ .inr (hsegs w w.2 w' w'.2 (Subtype.coe_injective.ne hne) x hx.1.2 hx.2.2))
    (fun w w' hne p hp ↦ by
      rcases capCone_inter_subset hp with hp | hp
      · exact .inr hp
      obtain ⟨-, -, y, ⟨(rfl : y = c w), hy⟩, -⟩ := mem_capCone_iff.1 hp
      exact absurd (hsegs w w.2 w' w'.2 (Subtype.coe_injective.ne hne) (c w) (hcw w w.2)
        ((show c w = c w' from hy) ▸ hcw w' w'.2)) (hcv w w.2))
  set A₁ := (L ∪ {v}) ∪ ⋃ w : vertices T₀, nonposSet K P ∩ segment ℝ v w with hA₁
  set A₁' := (flatten '' L ∪ {apex}) ∪ ⋃ w : vertices T₀, capCone {c w} with hA₁'
  have hg₁L : EqOn g₁ flatten L := fun x hx ↦ (hg₁₀ (.inl hx)).trans (hg₀L hx)
  have hseg₁ : ∀ w ∈ vertices T₀, nonposSet K P ∩ segment ℝ v w ⊆ A₁ := fun w hw x hx ↦
    .inr (mem_iUnion.2 ⟨⟨w, hw⟩, hx⟩)
  have hcap₁ : ∀ w ∈ vertices T₀, capCone {c w} ⊆ A₁' := fun w hw p hp ↦
    .inr (mem_iUnion.2 ⟨⟨w, hw⟩, hp⟩)
  have hA₁c : IsClosed A₁ := hc₀.union (isClosed_iUnion_of_finite fun w ↦ by
    rw [hcn w w.2, ← convexHull_pair]
    exact (toFinite _).isClosed_convexHull ℝ)
  -- the second stage: the triangles from the vertex
  let arc : Finset E → Set E := fun e ↦ L ∩ hull e
  let cend : Finset E → Set E := fun e ↦ ⋃ w ∈ (e : Set E), {c w}
  have hcend : ∀ e, capCone (cend e) = ⋃ w ∈ (e : Set E), capCone {c w} := fun e ↦
    capCone_biUnion _ _
  have hsub : ∀ e ∈ edges T₀, ∀ w ∈ e, segment ℝ v w ⊆ hull e := fun e _ w hw ↦
    segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_insert_self v e))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem hw))
  have hcarc : ∀ e ∈ edges T₀, cend e ⊆ arc e := fun e he ↦ iUnion₂_subset fun w hw y hy ↦ by
    rw [show y = c w from hy]
    exact ⟨hcmem w (hedge e he w hw), hsub e he w hw (hcw w (hedge e he w hw))⟩
  -- a point of a segment that is on a triangle is the vertex or on one of its sides
  have hseghull : ∀ e ∈ edges T₀, ∀ w ∈ vertices T₀, ∀ x ∈ segment ℝ v w, x ∈ hull e →
      x = v ∨ w ∈ e := fun e he w hw x hx hxe ↦ by
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
    obtain ⟨t', ht', hwt'⟩ := mem_vertices.1 hw
    by_cases hwe : w ∈ e
    · exact .inr hwe
    have := hinter ht' ht (Finset.singleton_subset_iff.2 hwt') het ((hhull1 w).superset hx) hxe
    rw [Finset.singleton_inter_of_notMem hwe] at this
    exact .inl ((hsmall (by simp) this).elim id fun ⟨y, hy, _⟩ ↦
      absurd hy (Finset.notMem_empty y))
  have hcell₂ : ∀ e ∈ edges T₀,
      IsPLCell 1 (capCone (arc e)) (flatten '' arc e ∪ capCone (cend e)) := fun e he ↦ by
    obtain ⟨j, hj, hjR⟩ := h.isPLCell_innerSide hK₀ hN hpos he
    have hψ : IsPiecewiseAffineBijOn j (plSphere 1) _ :=
      ⟨hj.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1),
        hjR ▸ (hj.bijOn.injOn.mono (plSphere_subset_plBall 1)).bijOn_image⟩
    obtain ⟨hconn, hnt⟩ := h.isConnected_arc hK₀ hN hpos he
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 he).1
    have ha : a ∈ vertices T₀ := hedge _ he a (by simp)
    have hb : b ∈ vertices T₀ := hedge _ he b (by simp)
    have hpq : cend {a, b} = {c a, c b} := by
      simp only [cend, Finset.coe_pair, biUnion_insert, biUnion_singleton, singleton_union]
    refine hpq ▸ (isPLCell_arc hψ (hLc.inter ((Finset.finite_toSet _).isClosed_convexHull ℝ)) ?_ rfl
      ?_ hconn.isPreconnected hnt ?_).capCone
    · refine isClosed_biUnion_finset fun w hw ↦ ?_
      rw [hcn w (hedge _ he w hw), ← convexHull_pair]
      exact (toFinite _).isClosed_convexHull ℝ
    · rintro x ⟨⟨hxL, -⟩, hxS⟩
      obtain ⟨w, hw, -, hxw⟩ := mem_iUnion₂.1 hxS
      have : x = c w := (hcL w (hedge _ he w hw)).subset ⟨hxL, hxw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [this]
    · exact fun hsub' ↦ hvL (hsub' (mem_biUnion (Finset.mem_insert_self a {b})
        ⟨hvn a ha, hvw⟩)).1
  have himg₂ : ∀ e ∈ edges T₀,
      g₁ '' (arc e ∪ ⋃ w ∈ e, nonposSet K P ∩ segment ℝ v w) =
        flatten '' arc e ∪ capCone (cend e) := fun e he ↦ by
    rw [image_union, (hg₁L.mono inter_subset_left).image_eq, hcend, image_iUnion₂]
    exact congrArg _ (iUnion₂_congr fun w hw ↦ hg₁seg ⟨w, hedge e he w hw⟩)
  have hmeet₂ : ∀ e ∈ edges T₀, ∀ e' ∈ edges T₀, e ≠ e' → ∀ x ∈ hull e, x ∈ hull e' →
      x = v ∨ ∃ w ∈ vertices T₀, x ∈ segment ℝ v w := fun e he e' he' hne x hx hx' ↦ by
    obtain ⟨hec, t, ht, het⟩ := mem_edges.1 he
    obtain ⟨hec', t', ht', het'⟩ := mem_edges.1 he'
    have hc : (e ∩ e').card ≤ 1 := by
      by_contra! hlt
      exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
    exact (hsmall hc (hinter ht ht' het het' hx hx')).imp_right fun ⟨w, hw, hxw⟩ ↦
      ⟨w, hedge e he w (Finset.mem_inter.1 hw).1, hxw⟩
  obtain ⟨g₂, hg₂, hg₂₁, hg₂side⟩ := exists_extend_cells (ι := edges T₀) hA₁c hg₁
    (B := fun e ↦ nonposSet K P ∩ hull e)
    (R := fun e ↦ arc e ∪ ⋃ w ∈ (e : Finset E), nonposSet K P ∩ segment ℝ v w)
    (B' := fun e ↦ capCone (arc e)) (R' := fun e ↦ flatten '' arc e ∪ capCone (cend e))
    (fun e ↦ h.isPLCell_innerSide hK₀ hN hpos e.2) (fun e ↦ hcell₂ e e.2)
    (fun e ↦ himg₂ e e.2)
    (fun e ↦ by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (e : Finset E).card by
        rw [(mem_edges.1 e.2).1]; norm_num)
      refine Subset.antisymm ?_ (union_subset (fun x hx ↦ ⟨⟨hLn hx.1, hx.2⟩, .inl (.inl hx.1)⟩)
        (iUnion₂_subset fun w hw x hx ↦ ⟨⟨hx.1, hsub _ e.2 w hw hx.2⟩,
          hseg₁ w (hedge _ e.2 w hw) hx⟩))
      rintro x ⟨⟨hxn, hx⟩, (hxL | (rfl : x = v)) | hxs⟩
      · exact .inl ⟨hxL, hx⟩
      · exact .inr (mem_biUnion ha ⟨hxn, hvw⟩)
      · obtain ⟨⟨w, hw⟩, -, hxw⟩ := mem_iUnion.1 hxs
        refine .inr ((hseghull _ e.2 w hw x hxw hx).elim (fun he ↦ ?_)
          fun hwe ↦ mem_biUnion hwe ⟨hxn, hxw⟩)
        subst he
        exact mem_biUnion ha ⟨hxn, hvw⟩)
    (fun e ↦ by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (e : Finset E).card by
        rw [(mem_edges.1 e.2).1]; norm_num)
      have hapex : apex ∈ capCone (cend e) :=
        apex_mem_capCone ⟨c a, mem_biUnion (Finset.mem_coe.2 ha) rfl⟩
      refine Subset.antisymm ?_ (union_subset ?_ ?_)
      · rintro p ⟨hp, (hpL | (rfl : p = apex)) | hps⟩
        · exact .inl (image_mono (fun y hy ↦ hy.1)
            (capCone_inter_flatten.subset ⟨hp, hpL⟩))
        · exact .inr hapex
        · obtain ⟨⟨w, hw⟩, hpw⟩ := mem_iUnion.1 hps
          refine .inr ?_
          rcases capCone_inter_subset ⟨hp, hpw⟩ with rfl | hp'
          · exact hapex
          refine capCone_mono ?_ hp'
          rintro y ⟨hy, rfl : y = c w⟩
          exact mem_biUnion (Finset.mem_coe.2 <|
            (hseghull _ e.2 w hw _ (hcw w hw) hy.2).resolve_left
            (hcv w hw)) rfl
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨image_flatten_subset_capCone ⟨y, hy, rfl⟩, .inl (.inl ⟨y, hy.1, rfl⟩)⟩
      · exact subset_inter (capCone_mono (hcarc _ e.2))
          ((hcend e).subset.trans (iUnion₂_subset fun w hw ↦ hcap₁ w (hedge _ e.2 w hw))))
    (fun e e' hne x hx ↦ (hmeet₂ _ e.2 _ e'.2 (Subtype.coe_injective.ne hne) x hx.1.2 hx.2.2).elim
      (fun he ↦ .inl (.inr he)) fun ⟨w, hw, hxw⟩ ↦ hseg₁ w hw ⟨hx.1.1, hxw⟩)
    (fun e e' hne p hp ↦ by
      rcases capCone_inter_subset hp with rfl | hp
      · exact .inl (.inr rfl)
      obtain ⟨-, -, y, ⟨⟨hyL, hye⟩, -, hye'⟩, -⟩ := mem_capCone_iff.1 hp
      obtain hv | ⟨w, hw, hyw⟩ := hmeet₂ _ e.2 _ e'.2 (Subtype.coe_injective.ne hne) y hye hye'
      · exact absurd (hv ▸ hyL) hvL
      refine hcap₁ w hw (capCone_mono ?_ hp)
      rintro z ⟨⟨hzL, hze⟩, -, hze'⟩
      obtain hv | ⟨w', hw', hzw⟩ := hmeet₂ _ e.2 _ e'.2 (Subtype.coe_injective.ne hne) z hze hze'
      · exact absurd (hv ▸ hzL) hvL
      have hwe : w ∈ (e : Finset E) ∧ w ∈ (e' : Finset E) :=
        ⟨(hseghull _ e.2 w hw y hyw hye).resolve_left fun h' ↦ hvL (h' ▸ hyL),
          (hseghull _ e'.2 w hw y hyw hye').resolve_left fun h' ↦ hvL (h' ▸ hyL)⟩
      have hwe' : w' ∈ (e : Finset E) ∧ w' ∈ (e' : Finset E) :=
        ⟨(hseghull _ e.2 w' hw' z hzw hze).resolve_left fun h' ↦ hvL (h' ▸ hzL),
          (hseghull _ e'.2 w' hw' z hzw hze').resolve_left fun h' ↦ hvL (h' ▸ hzL)⟩
      obtain rfl : w' = w := by
        by_contra hne'
        refine hne (Subtype.ext ?_)
        have h1 := (mem_edges.1 e.2).1
        have h2 := (mem_edges.1 e'.2).1
        rw [← Finset.eq_of_subset_of_card_le (s := {w', w}) (Finset.insert_subset hwe'.1
          (Finset.singleton_subset_iff.2 hwe.1)) (by rw [Finset.card_pair hne', h1]),
          ← Finset.eq_of_subset_of_card_le (s := {w', w}) (Finset.insert_subset hwe'.2
          (Finset.singleton_subset_iff.2 hwe.2)) (by rw [Finset.card_pair hne', h2])]
      exact (hcL w' hw).subset ⟨hzL, hzw⟩)
  set A₂ := A₁ ∪ ⋃ e : edges T₀, nonposSet K P ∩ hull e with hA₂
  set A₂' := A₁' ∪ ⋃ e : edges T₀, capCone (arc e) with hA₂'
  have hg₂L : EqOn g₂ flatten L := fun x hx ↦ (hg₂₁ (.inl (.inl hx))).trans (hg₁L hx)
  have hA₂c : IsClosed A₂ := hA₁c.union (isClosed_iUnion_of_finite fun e ↦
    (h.isPLCell_innerSide hK₀ hN hpos e.2).isCompact.isClosed)
  -- the third stage: the tetrahedra
  have hside : ∀ t ∈ T₀, ∀ ρ ⊆ t, ρ.card ≤ 2 → hull ρ ⊆ sideUnion v t := fun t ht ρ hρ hc ↦ by
    obtain ⟨j, hjt, hjρ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ρ.card < t.card by rw [(hK₀.tetrahedron ht).2.2.2]; omega)
    exact (convexHull_mono (Finset.coe_subset.2 (Finset.insert_subset_insert v
      (Finset.subset_erase.2 ⟨hρ, hjρ⟩)))).trans
      (subset_biUnion_of_mem (u := fun j ↦ convexHull ℝ ((insert v (t.erase j) : Finset E) : Set E))
        hjt)
  -- the trace of a face at the vertex on a tetrahedron lies on its sides
  have htrace : ∀ t ∈ T₀, ∀ t' ∈ T₀, ∀ ρ ⊆ t', ρ.card ≤ 2 ∨ t' ≠ t → ∀ x ∈ hull t, x ∈ hull ρ →
      x ∈ sideUnion v t := fun t ht t' ht' ρ hρ hρc x hx hx' ↦ by
    refine hside t ht (t ∩ ρ) Finset.inter_subset_left ?_ (hinter ht ht' subset_rfl hρ hx hx')
    rcases hρc with hc | hne
    · exact (Finset.card_le_card Finset.inter_subset_right).trans hc
    · by_contra! hlt
      have := (hK₀.tetrahedron ht).2.2.2
      have := (hK₀.tetrahedron ht').2.2.2
      refine hne ((Finset.eq_of_subset_of_card_le (s := t ∩ ρ) (Finset.inter_subset_right.trans hρ)
        (by omega)).symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)))
  have hsideZ : ∀ t ∈ T₀, nonposSet K P ∩ sideUnion v t =
      ⋃ e ∈ {e | e ∈ edges T₀ ∧ e ⊆ t}, nonposSet K P ∩ hull e := fun t ht ↦ by
    ext x
    simp only [mem_inter_iff, hK₀.mem_sideUnion_iff ht, mem_iUnion₂, exists_prop, mem_ofPred_eq]
    exact ⟨fun ⟨hx, e, he, het, hxe⟩ ↦ ⟨e, ⟨he, het⟩, hx, hxe⟩,
      fun ⟨e, ⟨he, het⟩, hx, hxe⟩ ↦ ⟨hx, e, he, het, hxe⟩⟩
  have hsideC : ∀ t ∈ T₀, L ∩ sideUnion v t = ⋃ e ∈ {e | e ∈ edges T₀ ∧ e ⊆ t}, arc e :=
    fun t ht ↦ by
    ext x
    simp only [arc, mem_inter_iff, hK₀.mem_sideUnion_iff ht, mem_iUnion₂, exists_prop,
      mem_ofPred_eq]
    exact ⟨fun ⟨hx, e, he, het, hxe⟩ ↦ ⟨e, ⟨he, het⟩, hx, hxe⟩,
      fun ⟨e, ⟨he, het⟩, hx, hxe⟩ ↦ ⟨hx, e, he, het, hxe⟩⟩
  have hsideA : ∀ t ∈ T₀, nonposSet K P ∩ sideUnion v t ⊆ A₂ := fun t ht ↦ by
    rw [hsideZ t ht]
    exact iUnion₂_subset fun e he x hx ↦ .inr (mem_iUnion.2 ⟨⟨e, he.1⟩, hx⟩)
  have hsideA' : ∀ t ∈ T₀, capCone (L ∩ sideUnion v t) ⊆ A₂' := fun t ht ↦ by
    rw [hsideC t ht, capCone_biUnion]
    exact iUnion₂_subset fun e he x hx ↦ .inr (mem_iUnion.2 ⟨⟨e, he.1⟩, hx⟩)
  obtain ⟨g, hg, hg₂', -⟩ := exists_extend_cells (ι := T₀) hA₂c hg₂
    (B := fun t ↦ nonposSet K P ∩ hull t)
    (R := fun t ↦ (L ∩ hull t) ∪ (nonposSet K P ∩ sideUnion v t))
    (B' := fun t ↦ capCone (L ∩ hull t))
    (R' := fun t ↦ flatten '' (L ∩ hull t) ∪ capCone (L ∩ sideUnion v t))
    (fun t ↦ hW t t.2) (fun t ↦ (h.isPLCell_pieceLevel hK₀ t.2 (hD t t.2)).capCone)
    (fun t ↦ by
      rw [image_union, (hg₂L.mono inter_subset_left).image_eq, hsideZ t t.2, hsideC t t.2,
        image_iUnion₂, capCone_biUnion]
      exact congrArg _ (iUnion₂_congr fun e he ↦ hg₂side ⟨e, he.1⟩))
    (fun t ↦ by
      refine Subset.antisymm ?_ (union_subset
        (fun x hx ↦ ⟨⟨hLn hx.1, hx.2⟩, .inl (.inl (.inl hx.1))⟩)
        fun x hx ↦ ⟨⟨hx.1, sideUnion_subset v t hx.2⟩, hsideA t t.2 hx⟩)
      rintro x ⟨⟨hxn, hx⟩, ((hxL | (rfl : x = v)) | hxs) | hxe⟩
      · exact .inl ⟨hxL, hx⟩
      · exact .inr ⟨hxn, hside t t.2 ∅ (Finset.empty_subset _) (by simp)
          (subset_convexHull ℝ _ (by simp))⟩
      · obtain ⟨⟨w, hw⟩, -, hxw⟩ := mem_iUnion.1 hxs
        obtain ⟨t', ht', hwt'⟩ := mem_vertices.1 hw
        exact .inr ⟨hxn, htrace t t.2 t' ht' _ (Finset.singleton_subset_iff.2 hwt') (.inl (by simp))
          x hx ((hhull1 w).superset hxw)⟩
      · obtain ⟨⟨e, he⟩, -, hxe⟩ := mem_iUnion.1 hxe
        obtain ⟨hec, t', ht', het'⟩ := mem_edges.1 he
        exact .inr ⟨hxn, htrace t t.2 t' ht' e het' (.inl hec.le) x hx hxe⟩)
    (fun t ↦ by
      have hne : (L ∩ sideUnion v t).Nonempty :=
        (h.isPLCell_pieceLevel hK₀ t.2 (hD t t.2)).rim.1.nonempty
      refine Subset.antisymm ?_ (union_subset ?_
        (subset_inter (capCone_mono (inter_subset_inter_right _ (sideUnion_subset v t)))
          (hsideA' t t.2)))
      · rintro p ⟨hp, ((hpL | (rfl : p = apex)) | hps) | hpe⟩
        · exact .inl (image_mono (fun y hy ↦ hy.1) (capCone_inter_flatten.subset ⟨hp, hpL⟩))
        · exact .inr (apex_mem_capCone hne)
        · obtain ⟨⟨w, hw⟩, hpw⟩ := mem_iUnion.1 hps
          refine .inr ?_
          rcases capCone_inter_subset ⟨hp, hpw⟩ with rfl | hp'
          · exact apex_mem_capCone hne
          refine capCone_mono ?_ hp'
          rintro y ⟨⟨hyL, hyt⟩, rfl : y = c w⟩
          obtain ⟨t', ht', hwt'⟩ := mem_vertices.1 hw
          exact ⟨hyL, htrace t t.2 t' ht' _ (Finset.singleton_subset_iff.2 hwt') (.inl (by simp))
            _ hyt ((hhull1 w).superset (hcw w hw))⟩
        · obtain ⟨⟨e, he⟩, hpe⟩ := mem_iUnion.1 hpe
          obtain ⟨hec, t', ht', het'⟩ := mem_edges.1 he
          refine .inr ?_
          rcases capCone_inter_subset ⟨hp, hpe⟩ with rfl | hp'
          · exact apex_mem_capCone hne
          refine capCone_mono ?_ hp'
          rintro y ⟨⟨hyL, hyt⟩, -, hye⟩
          exact ⟨hyL, htrace t t.2 t' ht' e het' (.inl hec.le) y hyt hye⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨image_flatten_subset_capCone ⟨y, hy, rfl⟩, .inl (.inl (.inl ⟨y, hy.1, rfl⟩))⟩)
    (fun t t' hne x hx ↦ hsideA t t.2 ⟨hx.1.1, htrace t t.2 t' t'.2 t' subset_rfl
      (.inr (Subtype.coe_injective.ne hne.symm)) x hx.1.2 hx.2.2⟩)
    (fun t t' hne p hp ↦ by
      rcases capCone_inter_subset hp with rfl | hp
      · exact .inl (.inl (.inr rfl))
      refine hsideA' t t.2 (capCone_mono ?_ hp)
      exact fun y hy ↦ ⟨hy.1.1, htrace t t.2 t' t'.2 t' subset_rfl
        (.inr (Subtype.coe_injective.ne hne.symm)) y hy.1.2 hy.2.2⟩)
  -- the pieces fill both sides
  have htet : ∀ x ∈ K.space, ∃ t : T₀, x ∈ hull t := fun x hx ↦ by
    rw [h.subdivision.space_eq] at hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨q, hq, hsq, hqc, hvq⟩ := hK₀.exists_tetrahedron hs
    have ht : q.erase v ∈ T₀ := by
      simp only [T₀, baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨K₀.down_closed hq (Finset.erase_subset v q) (Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hvq, hqc]; norm_num)), Finset.notMem_erase v q,
        by rw [Finset.card_erase_of_mem hvq, hqc]⟩
    refine ⟨⟨_, ht⟩, ?_⟩
    show x ∈ convexHull ℝ ((insert v (q.erase v) : Finset E) : Set E)
    rw [Finset.insert_erase hvq]
    exact convexHull_mono (Finset.coe_subset.2 hsq) hxs
  have hvn' : v ∈ nonposSet K P := by
    obtain ⟨t, ht⟩ := hK₀.isConnected.1
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < t.card by
      rw [(hK₀.tetrahedron ht).2.2.2]; norm_num)
    exact hvn w (hvert t ht hw)
  have hsrc : A₂ ∪ ⋃ t : T₀, nonposSet K P ∩ hull t = nonposSet K P := by
    refine Subset.antisymm ?_ fun x hx ↦ .inr ?_
    · refine union_subset (union_subset (union_subset (union_subset hLn
        (singleton_subset_iff.2 hvn')) ?_) ?_) ?_ <;>
        exact iUnion_subset fun _ ↦ inter_subset_left
    · obtain ⟨t, ht⟩ := htet x hx.1
      exact mem_iUnion.2 ⟨t, hx, ht⟩
  have hLne : L.Nonempty := by
    obtain ⟨t, ht⟩ := hK₀.isConnected.1
    exact (h.isPLCell_pieceLevel hK₀ ht (hD t ht)).rim.1.nonempty.mono inter_subset_left
  have htgt : A₂' ∪ ⋃ t : T₀, capCone (L ∩ hull t) = capCone L := by
    refine Subset.antisymm ?_ fun p hp ↦ .inr ?_
    · refine union_subset (union_subset (union_subset (union_subset image_flatten_subset_capCone
        (singleton_subset_iff.2 (apex_mem_capCone hLne))) ?_) ?_) ?_ <;>
        refine iUnion_subset fun i ↦ capCone_mono ?_
      · exact singleton_subset_iff.2 (hcmem i i.2)
      · exact inter_subset_left
      · exact inter_subset_left
    · obtain ⟨k, hk, y, hy, rfl⟩ := mem_capCone_iff.1 hp
      obtain ⟨t, ht⟩ := htet y hy.1
      exact mem_iUnion.2 ⟨t, mem_capCone_iff.2 ⟨k, hk, y, ⟨hy, ht⟩, rfl⟩⟩
  refine ⟨g, ?_, fun y hy ↦ ?_, ?_⟩
  · rw [hsrc, htgt] at hg
    exact hg
  · exact (hg₂' (.inl (.inl (.inl hy)))).trans (hg₂L hy)
  · rw [hg₂' (.inl (.inl (.inr rfl))), hg₂₁ (.inl (.inr rfl)), hg₁₀ (.inr rfl)]
    exact if_pos rfl

end Canon.Ends
