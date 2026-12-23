import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SplitStar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SplitValues

/-!
# Discs of level at a split saddle

When two values split the changed level at a saddle, the old piece of level in the closed star
capped by the piece of the first new level is a disc with the rim of the second, and the old level
over the star and the nonnegative side of the second values is a disc with the rim of the first.

* `Canon.Ends.IsSplitValues.isPLCell_capped`: the capped piece.
* `Canon.Ends.IsSplitValues.isPLCell_beside`: the disc over the second part.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K : SimplicialComplex ℝ E} {Q P₁ P₂ : E → ℝ} {u : E} {hK : K.faces.Finite}

omit [LinearOrder E] in
/-- The zero on a segment does not depend on the order of its ends, nor on a sign. -/
theorem cutPoint_swap {h h' : E → ℝ} {a b : E} (ha : h' a = -h a) (hb : h' b = -h b)
    (hne : h a ≠ h b) : cutPoint h (a, b) = cutPoint h' (b, a) := by
  have h0 := sub_ne_zero.2 hne
  simp only [cutPoint, ha, hb]
  rw [add_comm]
  congr 2 <;> ring_nf

omit [LinearOrder E] in
/-- The zero on a segment depends on the values at its ends alone. -/
theorem cutPoint_congr {h h' : E → ℝ} {p : E × E} (h₁ : h' p.1 = h p.1) (h₂ : h' p.2 = h p.2) :
    cutPoint h' p = cutPoint h p := by
  simp only [cutPoint, h₁, h₂]

/-- Realised pairs of a grid lie in the hull of their tetrahedron. -/
theorem convexHull_cutPoint_subset {A q : Finset E} {h : E → ℝ} (hA : ∀ a ∈ A, 0 < h a)
    (hB : ∀ b ∈ q, b ∉ A → h b < 0) {Y : Finset (E × E)} (hY : Y ⊆ grid A q) :
    convexHull ℝ (cutPoint h '' Y) ⊆ convexHull ℝ (q : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2, h3⟩ := sub_pos_of_mem hA hB (hY hp)
  obtain ⟨⟨hpa, -⟩, hpb, -⟩ := Canon.mem_grid.1 (hY hp)
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hpa) (subset_convexHull ℝ _ hpb)
    (div_nonneg (by linarith) h3.le) (div_nonneg h1.le h3.le) (by field_simp; ring)

omit [LinearOrder E] in
/-- Two parts of an affinely independent family span the span of their common part only. -/
theorem convexHull_image_inter {α : Type*} [DecidableEq α] {f : α → E} {Z S T : Finset α}
    (hind : AffineIndependent ℝ fun x : Z ↦ f x) (hS : S ⊆ Z) (hT : T ⊆ Z) :
    convexHull ℝ (f '' S) ∩ convexHull ℝ (f '' T) ⊆ convexHull ℝ (f '' ↑(S ∩ T)) := by
  classical
  have hinj := injOn_of_affineIndependent hind
  have hr : AffineIndependent ℝ ((↑) : ↥(↑(Z.image f) : Set E) → E) := by
    rw [Finset.coe_image, image_eq_range]
    exact hind.range
  rw [← Finset.coe_image, ← Finset.coe_image, ← Finset.coe_image,
    Finset.image_inter_of_injOn _ _ (hinj.mono (by
      simpa using union_subset (Finset.coe_subset.2 hS) (Finset.coe_subset.2 hT))),
    Finset.coe_inter, (hr.mono (Finset.coe_subset.2 (Finset.union_subset
      (Finset.image_subset_image hS) (Finset.image_subset_image hT)))).convexHull_inter']

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The rim in an interior star lies over the link triangles. -/
theorem mem_boundary_frontier_star {R : Finset (Finset E)} {A : Finset E} (hR : IsInteriorStar R u)
    {X : Finset (E × E)} :
    X ∈ boundary (frontier R A) ↔ ∃ q ∈ R, IsMixed A (q.erase u) ∧ X = grid A (q.erase u) := by
  rw [mem_boundary_frontier hR.card_eq]
  constructor
  · rintro ⟨t, ht, hm, hd, rfl⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.1
      (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
    obtain ⟨hqR, htq⟩ := Finset.mem_filter.1 hq
    have hut := hR.notMem_of_degree_eq_one ht hd
    obtain rfl : t = q.erase u := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_erase.2 ⟨fun he ↦ hut (he ▸ hx), htq hx⟩)
      (by rw [(hR.degree_erase hqR).1, ht])
    exact ⟨q, hqR, hm, rfl⟩
  · rintro ⟨q, hq, hm, rfl⟩
    exact ⟨_, (hR.degree_erase hq).1, hm, (hR.degree_erase hq).2, rfl⟩

namespace IsSplitValues

section

variable (h : IsSplitValues K Q u P₁ P₂)
include h

/-- The old values vanish at no vertex. -/
theorem ne_zero_left {s : Finset E} (hs : s ∈ K.faces) {w : E} (hw : w ∈ s) : Q w ≠ 0 := by
  classical
  have := h.ne_zero s hs w hw
  rcases eq_or_ne w u with rfl | hwu <;> simpa [changedSign, *] using this

/-- On a face mixed for the first values these are the changed ones. -/
theorem eq_of_isMixed_left {s q : Finset E} (hs : s ∈ K.faces) (hqs : q ⊆ s)
    (hm : IsMixed (posVertices K P₁ hK) q) :
    ∀ w ∈ s, P₁ w = changedSign Q u w ∧ P₂ w < 0 := by
  refine (h.values_cases hs).resolve_left ?_
  rintro ⟨-, hall⟩
  obtain ⟨b, hb⟩ := hm.2
  rw [Finset.mem_sdiff] at hb
  exact hb.2 (mem_posVertices.2 ⟨⟨s, hs, hqs hb.1⟩, (hall b (hqs hb.1)).2⟩)

/-- On a face mixed for the second values these are minus the changed ones. -/
theorem eq_of_isMixed_right {s q : Finset E} (hs : s ∈ K.faces) (hqs : q ⊆ s)
    (hm : IsMixed (posVertices K P₂ hK) q) :
    ∀ w ∈ s, P₂ w = -changedSign Q u w ∧ 0 < P₁ w := by
  obtain ⟨a, ha⟩ := hm.1
  rw [Finset.mem_inter, mem_posVertices] at ha
  exact ((h.values_cases hs).resolve_right fun hall ↦
    (hall a (hqs ha.1)).2.not_gt ha.2.2).2

end

variable (h : IsSplitValues K Q u P₁ P₂)
  (hs : IsSplitSaddle (topFaces hK 3) (starTets hK u) (posVertices K Q hK)
    (posVertices K (changedSign Q u) hK) (posVertices K P₁ hK) (posVertices K P₂ hK) u)
  (hu : Q u < 0) (hpure : ∀ s ∈ K.faces, u ∈ s → ∃ q ∈ starTets hK u, s ⊆ q)
include h hs hu hpure

/-- The piece of level capped by that of the first values is a disc with the rim of the
second. -/
theorem isPLCell_capped :
    IsPLCell 1 (starLevel K Q u ∪ starLevel K P₁ u) (starRim K P₂ u) := by
  classical
  have hQ0 : ∀ s ∈ K.faces, ∀ w ∈ s, Q w ≠ 0 := fun s hs w hw ↦ h.ne_zero_left hs hw
  have h10 : ∀ s ∈ K.faces, ∀ w ∈ s, P₁ w ≠ 0 := fun s hs w hw ↦ (h.ne_zero' hs hw).1
  have h20 : ∀ s ∈ K.faces, ∀ w ∈ s, P₂ w ≠ 0 := fun s hs w hw ↦ (h.ne_zero' hs hw).2
  obtain ⟨hA, hB, hQf⟩ := signs_starTets hK hQ0 (u := u)
  obtain ⟨hA₁, hB₁, -⟩ := signs_starTets hK h10 (u := u)
  obtain ⟨-, hu1, -⟩ := hs.mem_sides
  set R := starTets hK u
  set A := posVertices K Q hK
  set A₁ := posVertices K P₁ hK
  set A₂ := posVertices K P₂ hK
  let g : E × E → E := fun p ↦ if p.1 = u then cutPoint P₁ p else cutPoint Q p
  have hgA : ∀ {q : Finset E}, ∀ p ∈ grid A q, g p = cutPoint Q p := fun p hp ↦
    if_neg fun he : p.1 = u ↦ hs.notMem (he ▸ (Canon.mem_grid.1 hp).1.2)
  have hval : ∀ q ∈ R, IsMixed A₁ q → ∀ w ∈ q, w ≠ u → P₁ w = Q w := fun q hq hm w hw hwu ↦ by
    rw [(h.eq_of_isMixed_left (hQf q hq) subset_rfl hm w hw).1, changedSign,
      Function.update_of_ne hwu]
  have hg1 : ∀ q ∈ R, ∀ p ∈ grid A₁ q, g p = cutPoint P₁ p := fun q hq p hp ↦ by
    obtain ⟨⟨hp1, hp1'⟩, hp2, hp2'⟩ := Canon.mem_grid.1 hp
    by_cases hpu : p.1 = u
    · exact if_pos hpu
    have hm : IsMixed A₁ q :=
      ⟨⟨p.1, Finset.mem_inter.2 ⟨hp1, hp1'⟩⟩, ⟨p.2, Finset.mem_sdiff.2 ⟨hp2, hp2'⟩⟩⟩
    exact (if_neg hpu).trans (cutPoint_congr (hval q hq hm _ hp1 hpu)
      (hval q hq hm _ hp2 fun he ↦ hp2' (he ▸ hu1))).symm
  -- cross intersections
  have hcross : ∀ Y ∈ frontier R A, ∀ Y' ∈ frontier R A₁,
      convexHull ℝ (g '' Y) ∩ convexHull ℝ (g '' Y') ⊆ convexHull ℝ (g '' ↑(Y ∩ Y')) := by
    intro Y hY Y' hY' z hz
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
    have hsub := (mem_cells hYq).1
    have hsub' := (mem_cells hYq').1
    rw [EqOn.image_eq (s := ↑Y) fun p hp ↦ hgA p (hsub hp),
      EqOn.image_eq (s := ↑Y') fun p hp ↦ hg1 q' hq' p (hsub' hp)] at hz
    obtain ⟨hz, hz'⟩ := hz
    obtain ⟨hzK, hzQ⟩ := vertexMap_eq_zero_of_mem hA (hB q hq) (hQf q hq) hYq hz
    obtain ⟨-, hz1⟩ := vertexMap_eq_zero_of_mem hA₁ (hB₁ q' hq') (hQf q' hq') hYq' hz'
    have hzq' := convexHull_cutPoint_subset hA₁ (hB₁ q' hq') hsub' hz'
    have hbu : bary K u z = 0 := by
      have heq : vertexMap K P₁ z = vertexMap K (changedSign Q u) z := by
        rw [vertexMap_eq_sum (hQf q' hq') hzq', vertexMap_eq_sum (hQf q' hq') hzq']
        exact Finset.sum_congr rfl fun w hw ↦ by
          rw [(h.eq_of_isMixed_left (hQf q' hq') subset_rfl (mem_cells hYq').2.2 w hw).1]
      rw [hz1, vertexMap_changedSign Q hzK, hzQ] at heq
      rcases mul_eq_zero.1 (show 2 * Q u * bary K u z = 0 by linarith) with h0 | h0
      · linarith
      · exact h0
    obtain ⟨w, hw, hw1, hwz⟩ :=
      exists_cutPoint_weights hA₁ (hB₁ q' hq') (hQf q' hq') hYq' subset_rfl hz'
    set S := Y'.filter fun p ↦ 0 < w p with hS
    have hzero : ∀ p ∈ Y', p ∉ S → w p = 0 := fun p hp hpS ↦
      le_antisymm (not_lt.1 fun h ↦ hpS (Finset.mem_filter.2 ⟨hp, h⟩)) (hw p hp)
    have hS1 : ∑ p ∈ S, w p = 1 := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) hzero, hw1]
    have hSz : ∑ p ∈ S, w p • cutPoint P₁ p = z := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpS ↦ by
        rw [hzero p hp hpS, zero_smul], hwz]
    have hne : S.Nonempty := Finset.nonempty_of_sum_ne_zero (hS1 ▸ one_ne_zero)
    have hS' : S ⊆ grid A₁ q' := (Finset.filter_subset _ _).trans hsub'
    have huS : u ∉ coords S := fun hu' ↦ by
      have h1 := bary_sum_cutPoint hA₁ (hB₁ q' hq') (hQf q' hq') hS'
        (fun p hp ↦ (Finset.mem_filter.1 hp).2.le) hS1 u
      have h2 := vertexWeight_pos hA₁ (hB₁ q' hq') hS' (fun p hp ↦ (Finset.mem_filter.1 hp).2) u
        hu'
      rw [hSz, hbu] at h1
      linarith
    have hSu : ∀ p ∈ S, p.1 ≠ u ∧ p.2 ≠ u := fun p hp ↦
      ⟨fun he ↦ huS (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
        fun he ↦ huS (he ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩
    have hPQ : ∀ p ∈ S, P₁ p.1 = Q p.1 ∧ P₁ p.2 = Q p.2 := fun p hp ↦ by
      obtain ⟨⟨hp1, -⟩, hp2, -⟩ := Canon.mem_grid.1 (hS' hp)
      exact ⟨hval q' hq' (mem_cells hYq').2.2 _ hp1 (hSu p hp).1,
        hval q' hq' (mem_cells hYq').2.2 _ hp2 (hSu p hp).2⟩
    have hSA : S ⊆ grid A q' := fun p hp ↦ by
      obtain ⟨⟨hp1, hp1'⟩, hp2, hp2'⟩ := Canon.mem_grid.1 (hS' hp)
      refine Canon.mem_grid.2 ⟨⟨hp1, mem_posVertices.2
        ⟨⟨q', hQf q' hq', hp1⟩, (hPQ p hp).1 ▸ hA₁ _ hp1'⟩⟩, hp2, fun hA' ↦ ?_⟩
      exact (hA _ hA').not_gt ((hPQ p hp).2 ▸ hB₁ q' hq' _ hp2 hp2')
    obtain ⟨Z, hZ, hSZ⟩ := exists_cell_superset (hs.star.card_eq q' hq')
      (Finset.nonempty_product.1 (hne.mono hSA)) hSA
      fun p hp p' hp' ↦ (Finset.mem_filter.1 hYq').2 p (Finset.mem_filter.1 hp).1 p'
        (Finset.mem_filter.1 hp').1
    have hzS : z ∈ convexHull ℝ (cutPoint Q '' S) := by
      rw [← hSz]
      refine (convex_convexHull ℝ _).sum_mem (fun p hp ↦ (Finset.mem_filter.1 hp).2.le) hS1
        fun p hp ↦ subset_convexHull ℝ _ ⟨p, hp, ?_⟩
      exact (cutPoint_congr (hPQ p hp).1 (hPQ p hp).2).symm
    have hYZ := cutPoint_inter hA hB hQf hY (mem_frontier.2 ⟨q', hq', hZ⟩)
      ⟨hz, convexHull_mono (image_mono (Finset.coe_subset.2 hSZ)) hzS⟩
    have hfin := convexHull_image_inter (affineIndependent_cutPoint hA (hB q' hq') (hQf q' hq') hZ)
      Finset.inter_subset_right hSZ ⟨hYZ, hzS⟩
    rw [EqOn.image_eq (s := ↑(Y ∩ Y')) fun p hp ↦
      hgA p (hsub (Finset.mem_inter.1 (Finset.mem_coe.1 hp)).1)]
    exact convexHull_mono (image_mono (Finset.coe_subset.2 fun p hp ↦ Finset.mem_inter.2
      ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hp).1).1,
        (Finset.mem_filter.1 (Finset.mem_inter.1 hp).2).1⟩)) hfin
  obtain ⟨hdisc, hbd⟩ := hs.isDisc_capped
  obtain ⟨j, hj, hjr⟩ := hdisc.exists_bijOn_plBall (g := g)
    (fun Y hY ↦ by
      rcases Finset.mem_union.1 hY with hY | hY <;> obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
      · rw [funext fun p : Y ↦ hgA p.1 ((mem_cells hYq).1 p.2)]
        exact affineIndependent_cutPoint hA (hB q hq) (hQf q hq) hYq
      · rw [funext fun p : Y ↦ hg1 q hq p.1 ((mem_cells hYq).1 p.2)]
        exact affineIndependent_cutPoint hA₁ (hB₁ q hq) (hQf q hq) hYq)
    fun Y hY Y' hY' ↦ by
      rcases Finset.mem_union.1 hY with hY | hY <;> rcases Finset.mem_union.1 hY' with hY' | hY'
      · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
        obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
        rw [EqOn.image_eq (s := ↑Y) fun p hp ↦ hgA p ((mem_cells hYq).1 hp),
          EqOn.image_eq (s := ↑Y') fun p hp ↦ hgA p ((mem_cells hYq').1 hp),
          EqOn.image_eq (s := ↑(Y ∩ Y')) fun p hp ↦
            hgA p ((mem_cells hYq).1 (Finset.mem_inter.1 (Finset.mem_coe.1 hp)).1)]
        exact cutPoint_inter hA hB hQf hY hY'
      · exact hcross Y hY Y' hY'
      · rw [inter_comm, Finset.inter_comm]
        exact hcross Y' hY' Y hY
      · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
        obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
        rw [EqOn.image_eq (s := ↑Y) fun p hp ↦ hg1 q hq p ((mem_cells hYq).1 hp),
          EqOn.image_eq (s := ↑Y') fun p hp ↦ hg1 q' hq' p ((mem_cells hYq').1 hp),
          EqOn.image_eq (s := ↑(Y ∩ Y')) fun p hp ↦
            hg1 q hq p ((mem_cells hYq).1 (Finset.mem_inter.1 (Finset.mem_coe.1 hp)).1)]
        exact cutPoint_inter hA₁ hB₁ hQf hY hY'
  refine ⟨j, ?_, ?_⟩
  · convert hj using 1
    rw [starLevel_eq hK hQ0 hpure, starLevel_eq hK h10 hpure, Finset.set_biUnion_union]
    congr 1 <;> refine iUnion₂_congr fun Y hY ↦ ?_ <;> obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    · rw [EqOn.image_eq (s := ↑Y) fun p hp ↦ hgA p ((mem_cells hYq).1 hp)]
    · rw [EqOn.image_eq (s := ↑Y) fun p hp ↦ hg1 q hq p ((mem_cells hYq).1 hp)]
  rw [hjr, hbd, starRim_eq hK h20 hpure hs.star]
  -- a link triangle is cut the same way for the old and the second values
  have hkey : ∀ q ∈ R, IsMixed A₂ (q.erase u) →
      g '' ↑(grid A (q.erase u)) = cutPoint P₂ '' ↑(grid A₂ (q.erase u)) := by
    intro q hq hm
    have hv : ∀ w ∈ q.erase u, P₂ w = -Q w := fun w hw ↦ by
      rw [(h.eq_of_isMixed_right (hQf q hq) (Finset.erase_subset u q) hm w
        (Finset.mem_of_mem_erase hw)).1, changedSign,
        Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    have hiff : ∀ w ∈ q.erase u, (w ∈ A₂ ↔ w ∉ A) := fun w hw ↦ by
      have hwf : ∃ s ∈ K.faces, w ∈ s := ⟨q, hQf q hq, Finset.mem_of_mem_erase hw⟩
      simp only [A, A₂, mem_posVertices, hwf, true_and, hv w hw, neg_pos, not_lt]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hQ0 q (hQf q hq) w
        (Finset.mem_of_mem_erase hw))⟩
    have hne : ∀ {a b : E}, a ∈ A → a ∈ q.erase u → b ∈ q.erase u → b ∉ A → Q a ≠ Q b :=
      fun {a b} ha _ hb hb' he ↦ ((hB q hq b (Finset.mem_of_mem_erase hb) hb').trans (hA a ha)).ne'
        he
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := Canon.mem_grid.1 hp
      refine ⟨(b, a), Canon.mem_grid.2 ⟨⟨hb, (hiff b hb).2 hb'⟩, ha, fun h2 ↦ (hiff a ha).1 h2 ha'⟩,
        ?_⟩
      rw [hgA _ hp, cutPoint_swap (hv a ha) (hv b hb) (hne ha' ha hb hb')]
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := Canon.mem_grid.1 hp
      have hbA : b ∈ A := by_contra fun hn ↦ hb' ((hiff b hb).2 hn)
      have hp' : (b, a) ∈ grid A (q.erase u) :=
        Canon.mem_grid.2 ⟨⟨hb, hbA⟩, ha, (hiff a ha).1 ha'⟩
      refine ⟨(b, a), hp', ?_⟩
      rw [hgA _ hp', cutPoint_swap (hv b hb) (hv a ha) (hne hbA hb ha ((hiff a ha).1 ha'))]
  rw [Finset.set_biUnion_finset_image]
  refine subset_antisymm (iUnion₂_subset fun t ht ↦ ?_) (iUnion₂_subset fun X hX ↦ ?_)
  · obtain ⟨ht, hm⟩ := Finset.mem_filter.1 ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    rw [hkey q hq hm]
    exact subset_iUnion₂_of_subset _
      ((mem_boundary_frontier_star hs.star).2 ⟨q, hq, hm, rfl⟩) subset_rfl
  · obtain ⟨q, hq, hm, rfl⟩ := (mem_boundary_frontier_star hs.star).1 hX
    rw [← hkey q hq hm]
    exact subset_iUnion₂_of_subset _
      (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hq, hm⟩) subset_rfl

omit hu in
/-- The old level over the closed star and the second part is a disc with the rim of the
first. -/
theorem isPLCell_beside (hpure' : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q)
    (hS : IsSurface (levelSurface K Q hK))
    (hχ : eulerChar (levelSurface K P₂ hK) = 2)
    (hclosed : ∀ t : Finset E, t.card = 3 → IsMixed (posVertices K P₂ hK) t →
      degree (topFaces hK 3) t ≠ 1)
    (hreach : ∀ q ∈ topFaces hK 3, IsMixed (posVertices K P₂ hK) q → ∃ r ∈ starTets hK u,
      Relation.ReflTransGen (Linked (topFaces hK 3) (posVertices K (changedSign Q u) hK)) q r) :
    IsPLCell 1 (starLevel K Q u ∪ levelSet K Q ∩ nonnegSet K P₂) (starRim K P₁ u) := by
  classical
  have hQ0 : ∀ s ∈ K.faces, ∀ w ∈ s, Q w ≠ 0 := fun s hs w hw ↦ h.ne_zero_left hs hw
  have h10 : ∀ s ∈ K.faces, ∀ w ∈ s, P₁ w ≠ 0 := fun s hs w hw ↦ (h.ne_zero' hs hw).1
  have h20 : ∀ s ∈ K.faces, ∀ w ∈ s, P₂ w ≠ 0 := fun s hs w hw ↦ (h.ne_zero' hs hw).2
  set A := posVertices K Q hK
  set T := (topFaces hK 3).filter fun q ↦ u ∈ q ∨ IsMixed (posVertices K P₂ hK) q with hT
  have hA : ∀ a ∈ A, 0 < Q a := fun _ ↦ pos_of_mem_posVertices hK
  have hQf : ∀ q ∈ topFaces hK 3, q ∈ K.faces := fun q hq ↦ ((mem_topFaces hK).1 hq).1
  have hB : ∀ q ∈ topFaces hK 3, ∀ b ∈ q, b ∉ A → Q b < 0 :=
    fun q hq b ↦ neg_of_notMem_posVertices hK hQ0 (hQf q hq)
  obtain ⟨hdisc, hbd⟩ := hs.isDisc_beside hS hχ hclosed hreach
  have hcell := isPLCell_one_of_isDisc hK hQ0 (D := frontier T A)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)) hdisc
  -- off the star the second map is minus the old one where the second level is
  have hoff : ∀ z ∈ K.space, z ∉ closedStar K u →
      vertexMap K (changedSign Q u) z = vertexMap K Q z := fun z hz hzs ↦ by
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.1 hz
    have hb : bary K u z = 0 := le_antisymm (not_lt.1 fun hb ↦ hzs (mem_closedStar_of_pos hz hb))
      ((bary_spec ht hzt).1 u)
    rw [vertexMap_changedSign Q hz, hb, mul_zero, sub_zero]
  have hset : (⋃ Y ∈ frontier T A, convexHull ℝ (cutPoint Q '' ↑Y)) =
      starLevel K Q u ∪ levelSet K Q ∩ nonnegSet K P₂ := by
    refine subset_antisymm (iUnion₂_subset fun Y hY z hz ↦ ?_) ?_
    · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
      obtain ⟨hqT, hq'⟩ := Finset.mem_filter.1 hq
      have hzq := convexHull_cutPoint_subset hA (hB q hqT) (mem_cells hYq).1 hz
      have hz0 := vertexMap_eq_zero_of_mem hA (hB q hqT) (hQf q hqT) hYq hz
      by_cases huq : u ∈ q
      · exact .inl ⟨hz0, mem_biUnion (show q ∈ {s ∈ K.faces | u ∈ s} from ⟨hQf q hqT, huq⟩) hzq⟩
      refine .inr ⟨hz0, hz0.1, le_of_eq ?_⟩
      have hv := h.eq_of_isMixed_right (hQf q hqT) subset_rfl (hq'.resolve_left huq)
      rw [← hz0.2, vertexMap_eq_sum (hQf q hqT) hzq, vertexMap_eq_sum (hQf q hqT) hzq, eq_comm,
        ← neg_inj, ← Finset.sum_neg_distrib]
      have h0 : ∑ w ∈ q, bary K w z • Q w = 0 := by
        rw [← vertexMap_eq_sum (hQf q hqT) hzq, hz0.2]
      rw [h0, neg_zero, ← h0]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [(hv w hw).1, changedSign, Function.update_of_ne fun he : w = u ↦ huq (he ▸ hw),
        smul_neg, neg_neg]
    · intro z hz
      by_cases hzs : z ∈ closedStar K u
      · have hzQ : z ∈ starLevel K Q u := hz.elim id fun h' ↦ ⟨h'.1, hzs⟩
        obtain ⟨Y, hY, hzY⟩ := mem_iUnion₂.1 ((starLevel_eq hK hQ0 hpure).le hzQ)
        obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
        obtain ⟨hq1, hq2⟩ := mem_starTets.1 hq
        exact mem_biUnion (mem_frontier.2
          ⟨q, Finset.mem_filter.2 ⟨(mem_topFaces hK).2 hq1, .inl hq2⟩, hYq⟩) hzY
      obtain ⟨⟨hzK, hz0⟩, -, hz2⟩ := hz.resolve_left fun h' ↦ hzs h'.2
      obtain ⟨s, hs', hzo⟩ := exists_face_mem_openFace K hzK
      obtain ⟨Y, hY, hzY⟩ := exists_cell_of_eq_zero (fun q hq ↦ ((mem_topFaces hK).1 hq).2)
        hpure' hA hB hzK hz0
      obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
      have hsq : s ⊆ q := face_subset_of_mem hs' (hQf q hq) hzo
        (convexHull_cutPoint_subset hA (hB q hq) (mem_cells hYq).1 hzY)
      refine mem_biUnion (mem_frontier.2 ⟨q, Finset.mem_filter.2 ⟨hq, .inr ?_⟩, hYq⟩) hzY
      have hz20 : vertexMap K P₂ z = 0 := by
        rcases h.vertexMap_cases hzK with ⟨he, -⟩ | ⟨-, hlt⟩
        · rw [he, hoff z hzK hzs, hz0, neg_zero]
        · exact absurd hz2 hlt.not_ge
      rw [vertexMap_eq_sum hs' (openFace_subset_convexHull s hzo)] at hz20
      have hpos : ∀ w ∈ s, 0 < bary K w z := fun w hw ↦ (bary_pos_iff hs' hzo w).2 hw
      have hne := K.nonempty_of_mem_faces hs'
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw, hw'⟩ : ∃ w ∈ s, 0 < P₂ w := by
          by_contra hno
          push Not at hno
          exact (Finset.sum_neg (fun w hw ↦ smul_neg_of_pos_of_neg (hpos w hw)
            (lt_of_le_of_ne (hno w hw) (h20 s hs' w hw))) hne).ne hz20
        exact ⟨w, Finset.mem_inter.2 ⟨hsq hw, mem_posVertices.2 ⟨⟨s, hs', hw⟩, hw'⟩⟩⟩
      · by_contra hno
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hno
        exact (Finset.sum_pos (fun w hw ↦ smul_pos (hpos w hw)
          (mem_posVertices.1 (hno (hsq hw))).2) hne).ne' hz20
  rw [hset] at hcell
  convert hcell using 1
  rw [hbd, starRim_eq hK h10 hpure hs.star]
  refine iUnion₂_congr fun X hX ↦ ?_
  obtain ⟨q, hq, hm, rfl⟩ := (mem_boundary_frontier_star hs.star).1 hX
  rw [EqOn.image_eq (f₁ := cutPoint P₁) (f₂ := cutPoint Q) fun p hp ↦ ?_]
  obtain ⟨⟨hp1, -⟩, hp2, -⟩ := Canon.mem_grid.1 (Finset.mem_coe.1 hp)
  refine cutPoint_congr ?_ ?_ <;>
    rw [(h.eq_of_isMixed_left (mem_starTets.1 hq).1.1 (Finset.erase_subset u q) hm _
      (Finset.mem_of_mem_erase ‹_›)).1, changedSign,
      Function.update_of_ne (Finset.ne_of_mem_erase ‹_›)]

end IsSplitValues

end Canon.Ends
