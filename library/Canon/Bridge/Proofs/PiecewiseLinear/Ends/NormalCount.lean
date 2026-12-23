import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalPieces

/-!
# The Euler characteristic of a level cut along the triangles from the vertex

The Euler characteristic of a level in normal position is the sum of those of its parts over the
triangles of the base, corrected by the arcs above the edges and the points above the vertices.

* `Canon.Ends.IsSignedSubdivision.eulerChar_levelSurface_eq`
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

/-- Each vertex and each edge of a set of triangles counts its triangles. -/
theorem sum_degree_singleton {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    (h3 : ∀ t ∈ T, t.card = 3) :
    ∑ w ∈ vertices T, degree T {w} = ∑ e ∈ edges T, degree T e := by
  simp only [degree, Finset.card_filter]
  rw [Finset.sum_comm (s := vertices T), Finset.sum_comm (s := edges T)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.card_filter, ← Finset.card_filter]
  have hv : (vertices T).filter (fun w ↦ {w} ⊆ t) = t := by
    ext w
    simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨mem_vertices.2 ⟨t, ht, hw⟩, hw⟩⟩
  have he : (edges T).filter (fun e ↦ e ⊆ t) = t.powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun he ↦ ⟨he.2, (mem_edges.1 he.1).1⟩,
      fun he ↦ ⟨mem_edges.2 ⟨he.2, t, ht, he.1⟩, he.1⟩⟩
  rw [hv, he, Finset.card_powersetCard, h3 t ht]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop} {k : ℕ}
  {N : E → ℕ} {e : Finset E}

namespace IsSignedSubdivision

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
  (hN : IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite) (posVertices K P h.finite) k N)
include hK₀ h hN

/-- The cut faces inside an open triangle from `v` count minus the number of crossings. -/
theorem alternatingCount_sideTriangle (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    alternatingCount ((carriedBy h.finite (insert v e)).filter
      (IsMixed (posVertices K P h.finite) ·)) = -(k : ℤ) := by
  classical
  set A := posVertices K P h.finite
  set T := sideTriangles h.finite v e
  obtain ⟨hs, hsc, hve, -⟩ := hK₀.sideTriangle he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 he).1
  obtain ⟨hva, hvb⟩ : v ≠ a ∧ v ≠ b := by simpa [not_or] using hve
  have huniq : ∀ {d ρ ρ' : Finset E}, d ∈ K.faces → ρ ⊆ insert v {a, b} → ρ' ⊆ insert v {a, b} →
      ρ.Nonempty → ρ'.Nonempty → openFace d ⊆ openFace ρ → openFace d ⊆ openFace ρ' → ρ = ρ' := by
    intro d ρ ρ' hd hρ hρ' hne hne' h1 h2
    obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hd)
    exact face_eq_of_mem_openFace (K₀.down_closed hs hρ hne) (K₀.down_closed hs hρ' hne')
      (h1 hx) (h2 hx)
  have hsize : ∀ {d ρ}, d ∈ K.faces → openFace d ⊆ openFace ρ → IsMixed A d →
      2 ≤ d.card ∧ d.card ≤ ρ.card := fun {d ρ} hd hdρ hm ↦ by
    have := hm.1.card_pos
    have := hm.2.card_pos
    have := card_inter_add_card_sdiff' A d
    exact ⟨by omega, card_le_of_openFace_subset (K.indep hd) hdρ⟩
  set I := ((edges T).filter (IsMixed A ·)).filter fun d ↦ d ∉ boundary T
  set B := ((edges T).filter (IsMixed A ·)).filter fun d ↦ d ∈ boundary T
  set M := T.filter (IsMixed A ·)
  have hfib : (carriedBy h.finite (insert v {a, b})).filter (IsMixed A ·) = I ∪ M := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, mem_carriedBy, I, M]
    constructor
    · rintro ⟨⟨hd, hds⟩, hm⟩
      obtain ⟨h2, h3⟩ := hsize hd hds hm
      rcases (show d.card = 2 ∨ d.card = 3 by omega) with hc | hc
      · refine .inl ⟨⟨(h.mem_edges_sideTriangles hK₀ he).2 ⟨hd, hc,
          (subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset hds)⟩, hm⟩,
          fun hb ↦ ?_⟩
        obtain ⟨-, -, ρ, hρs, hρc, hdρ⟩ := (h.mem_boundary_sideTriangles hK₀ he).1 hb
        rw [huniq hd hρs subset_rfl (Finset.card_pos.1 (by omega)) (Finset.insert_nonempty _ _)
          hdρ hds] at hρc
        omega
      · exact .inr ⟨mem_refinedTriangles.2 ⟨⟨hd, hc⟩, _, Finset.mem_singleton_self _, hds⟩, hm⟩
    · rintro (⟨⟨hdT, hm⟩, hb⟩ | ⟨hdT, hm⟩)
      · obtain ⟨hd, hc, hdh⟩ := (h.mem_edges_sideTriangles hK₀ he).1 hdT
        obtain ⟨ρ, hρ, hdρ⟩ := h.subdivision.exists_openFace_subset hd
        have hρs := IsSubdivision.carrier_subset hd hρ hdρ hs
          (convexHull_min hdh (convex_convexHull ℝ _))
        obtain ⟨h2, h3⟩ := hsize hd hdρ hm
        have := Finset.card_le_card hρs
        by_cases h2' : ρ.card = 2
        · exact absurd ((h.mem_boundary_sideTriangles hK₀ he).2 ⟨hd, hc, ρ, hρs, h2', hdρ⟩) hb
        rw [Finset.eq_of_subset_of_card_le hρs (by omega)] at hdρ
        exact ⟨⟨hd, hdρ⟩, hm⟩
      · exact ⟨⟨(h.sideTriangle_subset hdT).1, (h.sideTriangle_subset hdT).2.2⟩, hm⟩
  have hIM : Disjoint I M := Finset.disjoint_left.2 fun d hI hM ↦ by
    have h2 := (mem_edges.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hI).1).1).1
    rw [(h.sideTriangle_subset (Finset.mem_filter.1 hM).1).2.1] at h2
    omega
  have hcount : alternatingCount (I ∪ M) = (I.card : ℤ) - M.card := by
    rw [alternatingCount, Finset.sum_union hIM,
      Finset.sum_congr rfl fun d hd ↦ by
        rw [(mem_edges.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1).1],
      Finset.sum_congr (s₁ := M) rfl fun d hd ↦ by
        rw [(h.sideTriangle_subset (Finset.mem_filter.1 hd).1).2.1]]
    norm_num
    ring
  -- the cut edges on the two sides
  have hB : B.card = 2 * k := by
    have hset : B = (carriedBy h.finite {v, a}).filter (IsMixed A ·) ∪
        (carriedBy h.finite {v, b}).filter (IsMixed A ·) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter, mem_carriedBy, B]
      constructor
      · rintro ⟨⟨-, hm⟩, hb⟩
        obtain ⟨hd, -, ρ, hρs, hρc, hdρ⟩ := (h.mem_boundary_sideTriangles hK₀ he).1 hb
        have hvρ := h.vertex_mem_of_isMixed hd
          (K₀.down_closed hs hρs (Finset.card_pos.1 (by omega))) hdρ hm
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1
          (show (ρ.erase v).card = 1 by rw [Finset.card_erase_of_mem hvρ, hρc])
        have hyρ := Finset.mem_erase.1 (hy ▸ Finset.mem_singleton_self y)
        rw [show ρ = {v, y} by rw [← Finset.insert_erase hvρ, hy]] at hdρ
        have := hρs hyρ.2
        simp only [Finset.mem_insert, Finset.mem_singleton, hyρ.1, false_or] at this
        rcases this with rfl | rfl
        · exact .inl ⟨⟨hd, hdρ⟩, hm⟩
        · exact .inr ⟨⟨hd, hdρ⟩, hm⟩
      · rintro (⟨⟨hd, hds⟩, hm⟩ | ⟨⟨hd, hds⟩, hm⟩) <;>
        · obtain ⟨h2, h3⟩ := hsize hd hds hm
          rw [Finset.card_pair ‹_›] at h3
          have hb := (h.mem_boundary_sideTriangles hK₀ he).2
            ⟨hd, by omega, _, by grind, Finset.card_pair ‹_›, hds⟩
          exact ⟨⟨boundary_subset_edges hb, hm⟩, hb⟩
    rw [hset, Finset.card_union_of_disjoint, hN.segment_card a, hN.segment_card b, two_mul]
    · exact vertices_edges_subset (mem_vertices.2 ⟨_, he, by simp⟩)
    · exact vertices_edges_subset (mem_vertices.2 ⟨_, he, by simp⟩)
    · refine Finset.disjoint_left.2 fun d hd hd' ↦ ?_
      rw [Finset.mem_filter, mem_carriedBy] at hd hd'
      have := huniq hd.1.1 (by grind) (by grind) (by simp) (by simp) hd.1.2 hd'.1.2
      have : a ∈ ({v, b} : Finset E) := this ▸ by simp
      grind
  -- each cut triangle has two cut edges
  have hdisc := (h.isDisc_sideTriangles hK₀ he).1
  have hdouble : 2 * M.card = 2 * I.card + B.card := by
    calc 2 * M.card = ∑ τ ∈ T, if IsMixed A τ then 2 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ τ ∈ T, (((edges T).filter (IsMixed A ·)).filter (· ⊆ τ)).card := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          rw [← card_mixed_pairs (hdisc.card_eq τ hτ)]
          refine congrArg Finset.card ?_
          ext d
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun hd ↦ ⟨⟨mem_edges.2 ⟨hd.1.2, τ, hτ, hd.1.1⟩, hd.2⟩, hd.1.1⟩,
            fun hd ↦ ⟨⟨hd.2, (mem_edges.1 hd.1.1).1⟩, hd.1.2⟩⟩
      _ = ∑ d ∈ (edges T).filter (IsMixed A ·), degree T d := by
          simp only [degree, Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ d ∈ B, degree T d + ∑ d ∈ I, degree T d :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ = B.card + 2 * I.card := by
          rw [Finset.sum_congr (s₁ := B) rfl fun d hd ↦
              (mem_boundary.1 (Finset.mem_filter.1 hd).2).2,
            Finset.sum_congr (s₁ := I) rfl fun d hd ↦
              degree_eq_two hdisc.degree_le (Finset.mem_sdiff.2
                ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1, (Finset.mem_filter.1 hd).2⟩)]
          simp only [Finset.sum_const, smul_eq_mul]
          ring
      _ = _ := add_comm _ _
  rw [hfib, hcount]
  omega

/-- **The level is cut into pieces with arcs above the edges and points above the vertices.** -/
theorem eulerChar_levelSurface_eq :
    eulerChar (levelSurface K P h.finite) =
      ∑ t ∈ baseTriangles K₀ v hK₀.finite, eulerChar (pieceSurface h.finite P v t) +
        k * (((vertices (baseTriangles K₀ v hK₀.finite)).card : ℤ) -
          (edges (baseTriangles K₀ v hK₀.finite)).card) := by
  classical
  set L := baseTriangles K₀ v hK₀.finite
  set A := posVertices K P h.finite
  set M := h.finite.toFinset.filter (IsMixed A ·)
  have hS : eulerChar (levelSurface K P h.finite) = alternatingCount M := by
    rw [eulerChar_frontier h.card_eq_four]
    refine congrArg alternatingCount (Finset.filter_congr_decidable _ _ _ |>.trans ?_)
    refine congrArg (Finset.filter _) ?_
    ext d
    rw [mem_simplices, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨hne, q, hq, hdq⟩ ↦
        K.down_closed ((mem_topFaces h.finite).1 hq).1 hdq hne,
      fun hd ↦ ⟨K.nonempty_of_mem_faces hd, hK₀.exists_topFace h.subdivision h.finite hd⟩⟩
  have hpiece : ∀ t ∈ L, eulerChar (pieceSurface h.finite P v t) =
      ∑ d ∈ M, if (d : Set E) ⊆ convexHull ℝ ((insert v t : Finset E) : Set E)
        then (-1 : ℤ) ^ d.card else 0 := fun t ht ↦ by
    rw [eulerChar_frontier fun q hq ↦ (mem_pieceTetrahedra.1 hq).1.2, alternatingCount,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [M, Finset.mem_filter, h.mem_simplices_pieceTetrahedra hK₀ ht,
      Set.Finite.mem_toFinset]
    tauto
  -- the face of the base under a cut face
  have hσ : ∀ d, ∃ σ : Finset E, d ∈ M → v ∉ σ ∧ insert v σ ∈ K₀.faces ∧
      openFace d ⊆ openFace (insert v σ) ∧
      σ ∈ L ∪ edges L ∪ (vertices L).image (fun w ↦ {w}) := fun d ↦ by
    by_cases hd : d ∈ M
    swap
    · exact ⟨∅, fun h' ↦ absurd h' hd⟩
    obtain ⟨hd, hm⟩ := Finset.mem_filter.1 hd
    rw [Set.Finite.mem_toFinset] at hd
    obtain ⟨ρ, hρ, hdρ⟩ := h.subdivision.exists_openFace_subset hd
    have hvρ := h.vertex_mem_of_isMixed hd hρ hdρ hm
    refine ⟨ρ.erase v, fun _ ↦ ⟨Finset.notMem_erase v ρ,
      by rwa [Finset.insert_erase hvρ], by rwa [Finset.insert_erase hvρ], ?_⟩⟩
    have h2 : 2 ≤ ρ.card := le_trans (by
      have := hm.1.card_pos
      have := hm.2.card_pos
      have := card_inter_add_card_sdiff' A d
      omega) (card_le_of_openFace_subset (K.indep hd) hdρ)
    have hne : (ρ.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hvρ]
      omega
    obtain ⟨t, ht, hsub⟩ := hK₀.exists_triangle _
      (K₀.down_closed hρ (Finset.erase_subset v ρ) hne) (Finset.notMem_erase v ρ)
    have h3 := (hK₀.tetrahedron ht).2.2.2
    have := Finset.card_le_card hsub
    have := hne.card_pos
    simp only [Finset.mem_union, Finset.mem_image]
    rcases (show (ρ.erase v).card = 1 ∨ (ρ.erase v).card = 2 ∨ (ρ.erase v).card = 3 by omega) with
      hc | hc | hc
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
      exact .inr ⟨w, mem_vertices.2 ⟨t, ht, hsub (hw ▸ Finset.mem_singleton_self w)⟩, hw.symm⟩
    · exact .inl (.inr (mem_edges.2 ⟨hc, t, ht, hsub⟩))
    · exact .inl (.inl (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ ht))
  choose σ hσ using hσ
  have hsum : ∑ t ∈ L, eulerChar (pieceSurface h.finite P v t) =
      ∑ d ∈ M, (degree L (σ d) : ℤ) * (-1) ^ d.card := by
    rw [Finset.sum_congr rfl hpiece, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hvσ, hσf, hdσ, -⟩ := hσ d hd
    have hd' : d ∈ K.faces := h.finite.mem_toFinset.1 (Finset.mem_filter.1 hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, degree]
    congr 3
    refine Finset.filter_congr fun t ht ↦ ⟨fun hdt ↦ ?_, fun hσt ↦ ?_⟩
    · have := IsSubdivision.carrier_subset hd' hσf hdσ (hK₀.tetrahedron ht).1
        (convexHull_min hdt (convex_convexHull ℝ _))
      exact (Finset.insert_subset_insert_iff hvσ).1 this
    · exact (subset_convexHull ℝ _).trans ((convexHull_subset_of_openFace_subset hdσ).trans
        (convexHull_mono (Finset.coe_subset.2 (Finset.insert_subset_insert v hσt))))
  -- the cut faces over one face of the base
  have hfib : ∀ s : Finset E, v ∉ s → insert v s ∈ K₀.faces →
      ∑ d ∈ M.filter (σ · = s), (-1 : ℤ) ^ d.card =
        alternatingCount ((carriedBy h.finite (insert v s)).filter (IsMixed A ·)) := fun s hvs hs ↦ by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
    rw [mem_carriedBy]
    constructor
    · rintro ⟨hd, rfl⟩
      exact ⟨⟨h.finite.mem_toFinset.1 (Finset.mem_filter.1 hd).1, (hσ d hd).2.2.1⟩,
        (Finset.mem_filter.1 hd).2⟩
    · rintro ⟨⟨hd, hds⟩, hm⟩
      have hdM : d ∈ M := Finset.mem_filter.2 ⟨h.finite.mem_toFinset.2 hd, hm⟩
      obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hd)
      have := face_eq_of_mem_openFace (hσ d hdM).2.1 hs ((hσ d hdM).2.2.1 hx) (hds hx)
      refine ⟨hdM, ?_⟩
      rw [← Finset.erase_insert (hσ d hdM).1, this, Finset.erase_insert hvs]
  have hdiff : alternatingCount M - ∑ t ∈ L, eulerChar (pieceSurface h.finite P v t) =
      ∑ s ∈ L ∪ edges L ∪ (vertices L).image (fun w ↦ {w}),
        (1 - (degree L s : ℤ)) * ∑ d ∈ M.filter (σ · = s), (-1) ^ d.card := by
    rw [hsum, alternatingCount, ← Finset.sum_sub_distrib,
      ← Finset.sum_fiberwise_of_maps_to fun d hd ↦ (hσ d hd).2.2.2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [(Finset.mem_filter.1 hd).2]
    ring
  have h3 : ∀ t ∈ L, t.card = 3 := hK₀.isSurface.card_eq
  have hdisj₁ : Disjoint L (edges L) := Finset.disjoint_left.2 fun s hs hs' ↦ by
    have := (mem_edges.1 hs').1
    rw [h3 s hs] at this
    omega
  have hdisj₂ : Disjoint (L ∪ edges L) ((vertices L).image fun w ↦ {w}) :=
    Finset.disjoint_left.2 fun s hs hs' ↦ by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hs'
      rcases Finset.mem_union.1 hs with hs | hs
      · simpa using h3 _ hs
      · simpa using (mem_edges.1 hs).1
  rw [Finset.sum_union hdisj₂, Finset.sum_union hdisj₁,
    Finset.sum_image fun a _ b _ hab ↦ Finset.singleton_injective hab] at hdiff
  have hL : ∀ t ∈ L, (1 - (degree L t : ℤ)) * ∑ d ∈ M.filter (σ · = t), (-1) ^ d.card = 0 := by
    intro t ht
    have : L.filter (t ⊆ ·) = {t} := Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨ht, subset_rfl⟩, fun s hs ↦ (Finset.eq_of_subset_of_card_le
        (Finset.mem_filter.1 hs).2 (by rw [h3 t ht, h3 s (Finset.mem_filter.1 hs).1])).symm⟩
    simp [degree, this]
  have hE : ∀ e ∈ edges L,
      (1 - (degree L e : ℤ)) * ∑ d ∈ M.filter (σ · = e), (-1) ^ d.card = k := by
    intro e he
    obtain ⟨hs, -, hve, -⟩ := hK₀.sideTriangle he
    rw [hfib e hve hs, h.alternatingCount_sideTriangle hK₀ hN he, degree_eq_two
      hK₀.isSurface.degree_le (Finset.mem_sdiff.2 ⟨he, fun hb ↦ by
        simp [hK₀.boundary_eq] at hb⟩)]
    norm_num
  have hV : ∀ w ∈ vertices L, (1 - (degree L {w} : ℤ)) * ∑ d ∈ M.filter (σ · = {w}), (-1) ^ d.card =
      k - (degree L {w} : ℤ) * k := by
    intro w hw
    obtain ⟨hs, hne⟩ := hK₀.segment_mem hw
    rw [hfib {w} (by simpa using hne) hs, alternatingCount,
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun d hd ↦ by
        rw [Finset.mem_filter, mem_carriedBy] at hd
        have h2 := card_le_of_openFace_subset (K.indep hd.1.1) hd.1.2
        rw [Finset.card_pair hne] at h2
        have := hd.2.1.card_pos
        have := hd.2.2.card_pos
        have := card_inter_add_card_sdiff' A d
        rw [show d.card = 2 by omega]
        norm_num]
    simp [hN.segment_card w hw]
    ring
  have hdeg : ∑ w ∈ vertices L, (degree L {w} : ℤ) = (edges L).card * 2 := by
    rw [← Nat.cast_sum, sum_degree_singleton h3,
      Finset.sum_congr rfl fun e he ↦ degree_eq_two hK₀.isSurface.degree_le (Finset.mem_sdiff.2
        ⟨he, fun hb ↦ by simp [hK₀.boundary_eq] at hb⟩), Finset.sum_const, smul_eq_mul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hE, Finset.sum_congr rfl hV,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg] at hdiff
  simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add] at hdiff
  rw [hS]
  linear_combination hdiff

end IsSignedSubdivision

end Canon.Ends
