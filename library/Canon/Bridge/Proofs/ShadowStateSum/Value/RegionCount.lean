import Canon.Bridge.Proofs.ShadowStateSum.Rows.Regions
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionEuler
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionMap

/-!
# The Euler characteristic of a region counted in the index types of a row

Triangles, edges that are not singular and vertices off the singular graph lie in the region of
any triangle at them, and the other edges and vertices lie in none. So the Euler characteristic of
a region is the number of its triangles less that of those edges plus that of those vertices that
go to it.

## Main results

* `Canon.ShadowRow.mem_region_iff_of_mem`: where a point off the singular set lies.
* `Canon.ShadowRow.eulerChar_surface_eq_card`: the count.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines HandleCalculus.LineField Canon.Ends

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {T : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- An edge is singular when it is in three triangles. -/
theorem isSingularEdge_iff_card (hK : IsSpineComplex T) {v y : E} (h : {v, y} ∈ T.faces)
    (hvy : v ≠ y) :
    T.IsSingularEdge v y ↔ (trianglesAt hK.finite ({v, y} : Finset E)).card = 3 := by
  rw [SimplicialComplex.IsSingularEdge, trianglesAt_pair_eq hK.finite,
    Set.encard_coe_eq_coe_finsetCard]
  obtain hc | hc := hK.card_trianglesAt hK.finite h (Finset.card_pair hvy) <;>
    norm_num [hc, hvy]

omit [FiniteDimensional ℝ E] in
/-- A vertex is off the singular set when it has no branches. -/
theorem notMem_singularSet_iff_branches (hK : IsSpineComplex T) {v : E} (hv : {v} ∈ T.faces) :
    v ∉ singularSet hK.finite ↔ T.branches v = ∅ := by
  rw [mem_singularSet_openFace_iff hK.finite hv (show v ∈ openFace {v} by
    rw [openFace_singleton]; rfl), Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨e, he, hc, h3, hve⟩ ↦ ?_⟩
  · obtain ⟨t, ⟨ht, -, h1, h2⟩⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) hx.2)
    have he := T.down_closed ht (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
      ⟨v, by simp⟩
    exact h ⟨_, he, Finset.card_pair hx.1, (isSingularEdge_iff_card hK he hx.1).1 hx, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    obtain rfl | rfl : v = a ∨ v = b := by simpa using hve
    · exact h b ((isSingularEdge_iff_card hK he hab).2 h3)
    · rw [Finset.pair_comm] at h3 he
      exact h a ((isSingularEdge_iff_card hK he hab.symm).2 h3)

variable (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
  {region : Finset E → Regions T.space}
  (hreg : ∀ t ∈ T.faces, t.card = 3 →
    (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))

include hT hX hreg

/-- A point of a triangle off the singular set lies in the region of that triangle alone. -/
theorem mem_region_iff_of_mem {t : Finset E} (ht : t ∈ T.faces) (h3 : t.card = 3) {z : E}
    (hz : z ∈ convexHull ℝ (t : Set E)) (Y : Regions T.space) :
    z ∈ Y.1 ↔ z ∉ singularSet hT ∧ region t = Y := by
  obtain ⟨D, x, hx, rfl⟩ := Y
  refine ⟨fun h ↦ ?_, fun ⟨hns, h⟩ ↦ ?_⟩
  · have hd : z ∈ discPoints T.space := connectedComponentIn_subset _ _ h
    refine ⟨((discPoints_eq hT hX).subset hd).2, Subtype.ext ?_⟩
    rw [hreg t ht h3, ← regionAt_eq_of_mem hT hX ht h3 hd hz]
    exact (connectedComponentIn_eq h).symm
  · have hd : z ∈ discPoints T.space :=
      (discPoints_eq hT hX).superset ⟨T.convexHull_subset_space ht hz, hns⟩
    rw [← h, hreg t ht h3, ← regionAt_eq_of_mem hT hX ht h3 hd hz]
    exact mem_connectedComponentIn hd

/-- The open face of a face lies in a region when it misses the singular set and a triangle
round it goes to the region. -/
theorem openFace_subset_region_iff {s : Finset E} (hs : s ∈ T.faces) (Y : Regions T.space) :
    openFace s ⊆ Y.1 ↔
      (∀ z ∈ openFace s, z ∉ singularSet hT) ∧ ∃ Δ : Triangle T, s ⊆ Δ.1 ∧ region Δ.1 = Y := by
  have key : ∀ Δ : Triangle T, s ⊆ Δ.1 → ∀ z ∈ openFace s, z ∈ convexHull ℝ (Δ.1 : Set E) :=
    fun Δ h z hz ↦ convexHull_mono (Finset.coe_subset.2 h) (openFace_subset_convexHull s hz)
  refine ⟨fun h ↦ ?_, fun ⟨hns, Δ, hΔ, hY⟩ z hz ↦
    (mem_region_iff_of_mem hT hX hreg Δ.2.1 Δ.2.2 (key Δ hΔ z hz) Y).2 ⟨hns z hz, hY⟩⟩
  obtain ⟨t, ht, hst, h3⟩ := (isSpineComplex hT hX).exists_triangle s hs
  have hall := fun z hz ↦
    (mem_region_iff_of_mem hT hX hreg ht h3 (key ⟨t, ht, h3⟩ hst z hz) Y).1 (h hz)
  obtain ⟨z, hz⟩ := openFace_nonempty (T.nonempty_of_mem_faces hs)
  exact ⟨fun z hz ↦ (hall z hz).1, ⟨t, ht, h3⟩, hst, (hall z hz).2⟩

/-- **The Euler characteristic of a region**: its triangles less the edges that are not singular
and go to it plus the vertices off the singular graph that go to it. -/
theorem eulerChar_surface_eq_card {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    (Y : Regions T.space) (L : RegionLineField ω T.space Y.1) :
    L.surface.eulerChar = rowEuler T region Y := by
  have hK := isSpineComplex hT hX
  rw [eulerChar_surface_eq_ncard hT hX Y L, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  have htri : Nat.card {Δ : Triangle T // region Δ.1 = Y} =
      Nat.card {t | t ∈ T.faces ∧ t.card = 3 ∧ openFace t ⊆ Y.1} := by
    refine Nat.card_eq_of_bijective (fun Δ ↦ ⟨Δ.1.1, Δ.1.2.1, Δ.1.2.2,
      (openFace_subset_region_iff hT hX hreg Δ.1.2.1 Y).2 ⟨fun z hz ↦
        notMem_singularSet_of_mem_triangle hK Δ.1.2.1 Δ.1.2.2 hz, Δ.1, subset_rfl, Δ.2⟩⟩)
      ⟨fun p q h ↦ ?_, fun ⟨t, ht, h3, h⟩ ↦ ?_⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.1) h))
    · obtain ⟨-, Δ, hsub, hY⟩ := (openFace_subset_region_iff hT hX hreg ht Y).1 h
      obtain rfl := Finset.eq_of_subset_of_card_le hsub (Δ.2.2.trans h3.symm).le
      exact ⟨⟨Δ, hY⟩, rfl⟩
  have hedge : Nat.card {e : RegularEdge T //
        ∃ Δ : Triangle T, ({e.1.1, e.1.2} : Finset E) ⊆ Δ.1 ∧ region Δ.1 = Y} =
      Nat.card {e | e ∈ T.faces ∧ e.card = 2 ∧ openFace e ⊆ Y.1} := by
    refine Nat.card_eq_of_bijective (fun e ↦ ⟨{e.1.1.1, e.1.1.2}, e.1.2.1.2.1,
      Finset.card_pair e.1.2.1.1, (openFace_subset_region_iff hT hX hreg e.1.2.1.2.1 Y).2
        ⟨fun z hz ↦ notMem_singularSet_of_mem_edge hK e.1.2.1.2.1 (Finset.card_pair e.1.2.1.1)
          ((hK.card_trianglesAt hK.finite e.1.2.1.2.1 (Finset.card_pair e.1.2.1.1)).resolve_right
            fun h ↦ e.1.2.1.2.2 ((isSingularEdge_iff_card hK e.1.2.1.2.1 e.1.2.1.1).2 h)) hz,
          e.2⟩⟩) ⟨fun p q h ↦ ?_, fun ⟨s, hs, h2, h⟩ ↦ ?_⟩
    · obtain ⟨⟨⟨v, x⟩, hp, hl⟩, hpe⟩ := p
      obtain ⟨⟨⟨w, y⟩, hq, hl'⟩, hqe⟩ := q
      have h' := congrArg (fun t ↦ (t.1 : Set E)) h
      simp only [Finset.coe_pair, Set.pair_eq_pair_iff] at h'
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h' <;> cases h1 <;> cases h2
      · rfl
      · exact absurd hl (asymm_of WellOrderingRel hl')
    · obtain ⟨hns, hex⟩ := (openFace_subset_region_iff hT hX hreg hs Y).1 h
      obtain ⟨v, x, hvx, rfl⟩ := Finset.card_eq_two.1 h2
      have hreg' : IsRegularEdge T v x := ⟨hvx, hs, fun hsing ↦ by
        obtain ⟨z, hz⟩ := openFace_nonempty (T.nonempty_of_mem_faces hs)
        exact hns z hz ((mem_singularSet_openFace_iff hT hs hz).2
          ⟨_, hs, h2, (isSingularEdge_iff_card hK hs hvx).1 hsing, subset_rfl⟩)⟩
      obtain hl | hl | hl := trichotomous_of WellOrderingRel v x
      · exact ⟨⟨⟨(v, x), hreg', hl⟩, hex⟩, rfl⟩
      · exact absurd hl hvx
      · refine ⟨⟨⟨(x, v), hreg'.swap, hl⟩, ?_⟩, Subtype.ext (Finset.pair_comm x v)⟩
        exact Finset.pair_comm v x ▸ hex
  have hvert : Nat.card {v : DiscVertex T // ∃ Δ : Triangle T, v.1 ∈ Δ.1 ∧ region Δ.1 = Y} =
      Nat.card {v | ({v} : Finset E) ∈ T.faces ∧ v ∈ Y.1} := by
    refine Nat.card_eq_of_bijective (fun v ↦ ⟨v.1.1, ?_⟩) ⟨fun p q h ↦ ?_, fun ⟨v, hv, h⟩ ↦ ?_⟩
    · obtain ⟨Δ, hvΔ, hY⟩ := v.2
      have hv := T.down_closed Δ.2.1 (Finset.singleton_subset_iff.2 hvΔ)
        (Finset.singleton_nonempty _)
      exact ⟨hv, (mem_region_iff_of_mem hT hX hreg Δ.2.1 Δ.2.2
        (subset_convexHull ℝ _ hvΔ) Y).2 ⟨(notMem_singularSet_iff_branches hK hv).2 v.1.2.1, hY⟩⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.1) h))
    · obtain ⟨t, ht, hvt, h3⟩ := hK.exists_triangle _ hv
      have hvt : v ∈ t := hvt (Finset.mem_singleton_self v)
      obtain ⟨hns, hY⟩ :=
        (mem_region_iff_of_mem hT hX hreg ht h3 (subset_convexHull ℝ _ hvt) Y).1 h
      have hbr := (notMem_singularSet_iff_branches hK hv).1 hns
      obtain ⟨x, hxt, hxv⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) v
      refine ⟨⟨⟨v, hbr, x, hxv.symm, T.down_closed ht ?_ ⟨v, by simp⟩,
        fun hs ↦ Set.notMem_empty x (hbr ▸ hs)⟩, ⟨t, ht, h3⟩, hvt, hY⟩, rfl⟩
      exact Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hxt)
  have he : Nat.card {e : RegularEdge T //
        ∃ z, T.IsOrderedFace ![e.1.1, e.1.2, z] ∧ region {e.1.1, e.1.2, z} = Y} =
      Nat.card {e : RegularEdge T //
        ∃ Δ : Triangle T, ({e.1.1, e.1.2} : Finset E) ⊆ Δ.1 ∧ region Δ.1 = Y} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ ⟨?_, ?_⟩)
    · rintro ⟨z, hz, hY⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := isOrderedFace_triple.1 hz
      exact ⟨⟨_, h₄, Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩⟩,
        by simp [Finset.subset_iff], hY⟩
    · rintro ⟨⟨t, ht, h3⟩, hsub, rfl⟩
      obtain ⟨z, hz, hze⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({e.1.1, e.1.2} : Finset E).card < t.card by
          rw [Finset.card_pair e.2.1.1, h3]; norm_num)
      obtain ⟨hzv, hzy⟩ : z ≠ e.1.1 ∧ z ≠ e.1.2 := by simpa using hze
      have heq : ({e.1.1, e.1.2, z} : Finset E) = t := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hsub (by simp)) (Finset.insert_subset (hsub (by simp))
          (Finset.singleton_subset_iff.2 hz)))
        (by rw [h3, Finset.card_eq_three.2 ⟨_, _, _, e.2.1.1, hzv.symm, hzy.symm, rfl⟩])
      exact ⟨z, isOrderedFace_triple.2 ⟨e.2.1.1, hzv.symm, hzy.symm, heq ▸ ht⟩, by rw [heq]⟩
  have hv : Nat.card {v : DiscVertex T //
        ∃ a b, T.IsOrderedFace ![v.1, a, b] ∧ region {v.1, a, b} = Y} =
      Nat.card {v : DiscVertex T // ∃ Δ : Triangle T, v.1 ∈ Δ.1 ∧ region Δ.1 = Y} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ⟨?_, ?_⟩)
    · rintro ⟨a, b, hab, hY⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := isOrderedFace_triple.1 hab
      exact ⟨⟨_, h₄, Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩⟩, by simp, hY⟩
    · rintro ⟨⟨t, ht, h3⟩, hvt, rfl⟩
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1
        (show (t.erase v.1).card = 2 by rw [Finset.card_erase_of_mem hvt, h3])
      have heq : ({v.1, a, b} : Finset E) = t := by rw [← he, Finset.insert_erase hvt]
      have hva : ∀ x ∈ ({a, b} : Finset E), v.1 ≠ x := fun x hx ↦
        (Finset.ne_of_mem_erase (he ▸ hx)).symm
      exact ⟨a, b, isOrderedFace_triple.2 ⟨hva a (by simp), hva b (by simp), hab, heq ▸ ht⟩,
        by rw [heq]⟩
  rw [rowEuler, he, hv, htri, hedge, hvert]

end Canon.ShadowRow

end
