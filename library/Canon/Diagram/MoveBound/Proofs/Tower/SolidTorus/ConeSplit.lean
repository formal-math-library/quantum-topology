/-
A simplex split by the cone on a curve of its boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeExtension
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Boxes
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.SphereDiscs

/-!
# A ball split by a cone

A Jordan curve on the boundary of a simplex that is a polyhedron divides the boundary into two
discs, each a union of boundedly many triangles, for in a complex adapted to the curve no triangle
has points in both open sides.  The cones on them from the centre are two balls that make up the
simplex and meet in the cone on the curve, which is a disc.

## Main results

* `LowDimensionalTopology.Tower.exists_sideTriangles`: the two sides as triangles.
* `LowDimensionalTopology.Tower.exists_coneSplit`: **the two balls**.

This file contains auxiliary lemmas only.
-/

open Set Metric Function

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : AffineBasis (Fin 4) ℝ Space3} {Z : Set Space3} {n : ℕ}

/-- The boundary of a simplex is its four faces. -/
theorem frontier_convexHull_eq_iUnion (c : AffineBasis (Fin 4) ℝ Space3) :
    frontier (convexHull ℝ (range c)) =
      ⋃ i : Fin 4, convexHull ℝ (((Finset.univ.erase i).image c : Finset Space3) : Set Space3) := by
  ext x
  rw [← coneLevel_eq_one_iff, mem_iUnion]
  constructor
  · intro h
    have hnn := c.convexHull_eq_nonneg_coord.subset ((coneLevel_le_one_iff c).1 h.le)
    obtain ⟨i, hi⟩ := exists_coneLevel_eq c x
    have h0 : c.coord i x = 0 := by
      rw [h] at hi
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hi
      linarith
    refine ⟨i, ?_⟩
    rw [← c.linear_combination_coord_eq_self x, ← Finset.sum_erase Finset.univ
      (f := fun j => c.coord j x • c j) (a := i) (by simp [h0])]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => hnn j) ?_ fun j hj =>
      subset_convexHull ℝ _ (Finset.mem_image_of_mem c hj)
    rw [Finset.sum_erase (f := fun j => c.coord j x) Finset.univ h0, c.sum_coord_apply_eq_one]
  · rintro ⟨i, hx⟩
    have hC : Convex ℝ {y : Space3 | (∀ j, 0 ≤ c.coord j y) ∧ c.coord i y = 0} := by
      rw [ofPred_and, ofPred_forall]
      exact (convex_iInter fun j => (convex_Ici (0 : ℝ)).affine_preimage (c.coord j)).inter
        ((convex_singleton (0 : ℝ)).affine_preimage (c.coord i))
    have hsub : (((Finset.univ.erase i).image c : Finset Space3) : Set Space3) ⊆
        {y | (∀ j, 0 ≤ c.coord j y) ∧ c.coord i y = 0} := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      refine ⟨fun k => ?_, c.coord_apply_ne (Finset.ne_of_mem_erase hj).symm⟩
      rw [c.coord_apply]
      split_ifs <;> simp
    obtain ⟨hnn, h0⟩ := convexHull_min hsub hC hx
    refine le_antisymm ((coneLevel_le_one_iff c).2 (c.convexHull_eq_nonneg_coord.superset hnn)) ?_
    have := le_coneLevel c x i
    rw [h0] at this
    simpa using this

/-- **The sides of a curve on the boundary of a simplex.**  Each is a union of boundedly many
triangles, and so is the curve. -/
theorem exists_sideTriangles (c : AffineBasis (Fin 4) ℝ Space3) (hZ : IsPolyhedronWith n Z)
    (hZU : Z ⊆ frontier (convexHull ℝ (range c))) (hJ : Jordan.IsJordanCurve Z) :
    ∃ Y Y' : Set Space3, IsDiscWithRim Y Z ∧ IsDiscWithRim Y' Z ∧
      Y ∪ Y' = frontier (convexHull ℝ (range c)) ∧ Y ∩ Y' = Z ∧
      ∀ A ∈ ({Y, Y', Z} : Set (Set Space3)), ∃ T : Finset (Finset Space3),
        T.card ≤ (256 * n + 1024) ^ 12 ∧ (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 3) ∧
        A = ⋃ s ∈ T, convexHull ℝ (s : Set Space3) := by
  classical
  set U := frontier (convexHull ℝ (range c)) with hU
  have hΔ : IsCompact (convexHull ℝ (range c)) := (finite_range c).isCompact_convexHull ℝ
  have hsph : Nonempty (U ≃ₜ sphere (0 : Space3) 1) := nonempty_homeomorph_frontier
    (convex_convexHull ℝ _) hΔ ⟨_, c.centroid_mem_interior_convexHull⟩
  obtain ⟨Y, Y', hY, hY', hun, hmeet⟩ := exists_discs_of_isJordanCurve hsph hZU hJ
  obtain ⟨r, hr, P, hP⟩ := hZ
  let S : Fin 4 ⊕ Fin r → Finset Space3 :=
    Sum.elim (fun i => (Finset.univ.erase i).image c) fun j => Finset.univ.image (P j)
  have hS : ∀ j, (S j).card ≤ 4 := by
    rintro (i | j)
    · exact Finset.card_image_le.trans ((Finset.card_erase_le).trans (Finset.card_fin 4).le)
    · exact Finset.card_image_le.trans (Finset.card_fin 4).le
  choose ψ hψ using fun j : Fin r => exists_hull_coords (hS (.inr j))
  let φ := fun q : Fin r × Fin (2 ^ 4 * (Module.finrank ℝ Space3 + 1)) => ψ q.1 q.2
  obtain ⟨T, hcard, hT, -, hcov, hsub, -⟩ := exists_complex_of_hulls S hS φ
  have hclosed : IsSignClosed φ Z := by
    rw [hP]
    refine isSignClosed_iUnion fun j => ?_
    convert IsSignClosed.of_comp (φ := φ) (e := fun q => (j, q)) (hψ j) using 2
    simp [S]
  have hall : (⋃ j, convexHull ℝ (S j : Set Space3)) = U := by
    rw [hU, frontier_convexHull_eq_iUnion]
    refine subset_antisymm (iUnion_subset ?_) (iUnion_subset fun i =>
      subset_iUnion (fun j => convexHull ℝ (S j : Set Space3)) (.inl i))
    rintro (i | j)
    · exact subset_iUnion_of_subset i subset_rfl
    · rw [← frontier_convexHull_eq_iUnion]
      refine Subset.trans ?_ hZU
      rw [hP]
      exact subset_iUnion_of_subset j (by simp [S])
  have hsU : ∀ s ∈ T, convexHull ℝ (s : Set Space3) ⊆ U := fun s hs =>
    hall ▸ hcov.symm ▸ subset_biUnion_of_mem
      (u := fun s : Finset Space3 => convexHull ℝ (s : Set Space3)) hs
  have hthree : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 3 := fun s hs => by
    obtain ⟨hne, h4, hind, -⟩ := hT s hs
    refine ⟨hne, ?_⟩
    by_contra h
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h4
    have htop := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by simp only [Fintype.card_coe, finrank_euclideanSpace, Fintype.card_fin]; omega)
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem,
      ← interior_convexHull_nonempty_iff_affineSpan_eq_top] at htop
    exact htop.ne_empty (subset_empty_iff.1 ((interior_mono (hsU s hs)).trans
      (interior_frontier hΔ.isClosed).subset))
  -- each simplex lies in one side
  have hside : ∀ s ∈ T, convexHull ℝ (s : Set Space3) ⊆ Y ∨ convexHull ℝ (s : Set Space3) ⊆ Y' := by
    intro s hs
    obtain ⟨-, -, -, -, a, ha, hsign⟩ := hT s hs
    have ha' : a ∈ convexHull ℝ (s : Set Space3) := subset_convexHull ℝ _ ha
    by_cases haZ : a ∈ Z
    · exact .inl fun x hx => hY.rim_subset (hclosed a haZ x (hsign x hx).1)
    set O := {x ∈ convexHull ℝ (s : Set Space3) | signsAt φ x = signsAt φ a}
    have hseg : ∀ x ∈ convexHull ℝ (s : Set Space3), ∀ u ∈ Ico (0 : ℝ) 1,
        AffineMap.lineMap a x u ∈ O := fun x hx u hu =>
      ⟨(convex_convexHull ℝ _).lineMap_mem ha' hx ⟨hu.1, hu.2.le⟩,
        (hsign x hx).2 u hu.1 hu.2⟩
    have hOZ : Disjoint O Z := disjoint_left.2 fun x hx hxZ => haZ (hclosed x hxZ a
      (hx.2 ▸ IsSignFace.refl _))
    have hO : IsPreconnected O := Convex.isPreconnected <| convex_iff_segment_subset.2
      fun x hx y hy => by
        rw [segment_eq_image_lineMap]
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨(convex_convexHull ℝ _).lineMap_mem hx.1 hy.1 hu, ?_⟩
        rcases hu.2.lt_or_eq with hu1 | rfl
        · rw [signsAt_lineMap (by rw [hx.2, hy.2]; exact IsSignFace.refl _) hu.1 hu1, hx.2]
        · rw [AffineMap.lineMap_apply_one, hy.2]
    have hdense : convexHull ℝ (s : Set Space3) ⊆ closure O := fun x hx => by
      refine closure_mono (s := (fun u : ℝ => AffineMap.lineMap a x u) '' Ico 0 1) ?_
        (image_closure_subset_closure_image AffineMap.lineMap_continuous ⟨1, ?_, ?_⟩)
      · rintro _ ⟨u, hu, rfl⟩
        exact hseg x hx u hu
      · rw [closure_Ico zero_ne_one]
        exact right_mem_Icc.2 zero_le_one
      · exact AffineMap.lineMap_apply_one a x
    refine (subset_or_subset_of_discs hY hY' hmeet hO (hun.symm ▸ fun x hx => hsU s hs hx.1)
      hOZ).imp (fun h => ?_) fun h => ?_
    · exact hdense.trans (closure_minimal h hY.isCompact.isClosed)
    · exact hdense.trans (closure_minimal h hY'.isCompact.isClosed)
  have hZcov : ∀ x ∈ Z, ∃ s ∈ T, convexHull ℝ (s : Set Space3) ⊆ Z ∧
      x ∈ convexHull ℝ (s : Set Space3) := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hP.subset hx)
    obtain ⟨s, hs, hsj, hxs⟩ := hsub (.inr j) x (by simpa [S] using hj)
    exact ⟨s, hs, hsj.trans (hP ▸ subset_iUnion_of_subset j (by simp [S])), hxs⟩
  have hcov' : ∀ x ∈ U, ∃ s ∈ T, x ∈ convexHull ℝ (s : Set Space3) := fun x hx => by
    simpa using hcov.subset (hall.superset hx)
  refine ⟨Y, Y', hY, hY', hun, hmeet, fun A hA => ?_⟩
  have hA' : ∀ x ∈ A, ∃ s ∈ T, convexHull ℝ (s : Set Space3) ⊆ A ∧
      x ∈ convexHull ℝ (s : Set Space3) := by
    intro x hx
    rcases hA with rfl | rfl | rfl
    · obtain ⟨s, hs, hxs⟩ := hcov' x (hun ▸ Or.inl hx)
      rcases hside s hs with h | h
      · exact ⟨s, hs, h, hxs⟩
      · obtain ⟨u, hu, hu', hxu⟩ := hZcov x (hmeet ▸ ⟨hx, h hxs⟩)
        exact ⟨u, hu, hu'.trans hY.rim_subset, hxu⟩
    · obtain ⟨s, hs, hxs⟩ := hcov' x (hun ▸ Or.inr hx)
      rcases hside s hs with h | h
      · obtain ⟨u, hu, hu', hxu⟩ := hZcov x (hmeet ▸ ⟨h hxs, hx⟩)
        exact ⟨u, hu, hu'.trans hY'.rim_subset, hxu⟩
      · exact ⟨s, hs, h, hxs⟩
    · exact hZcov x hx
  refine ⟨T.filter fun s : Finset Space3 => convexHull ℝ (s : Set Space3) ⊆ A, ?_,
    fun s hs => hthree s (Finset.mem_filter.1 hs).1, subset_antisymm (fun x hx => ?_)
      (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2)⟩
  · refine (Finset.card_filter_le _ _).trans (hcard.trans ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace]
    rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    refine Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.pow_le_pow_left
      (?_ : _ ≤ 256 * n + 1023) 3) 1).trans
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) three_ne_zero)) 4
    omega
  · obtain ⟨s, hs, hsA, hxs⟩ := hA' x hx
    exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsA⟩, hxs⟩

/-- **The two balls.**  The cones from the centre on the two sides of the curve are balls that
fill the simplex and meet in the cone on the curve. -/
theorem exists_coneSplit (c : AffineBasis (Fin 4) ℝ Space3) (hZ : IsPolyhedronWith n Z)
    (hZU : Z ⊆ frontier (convexHull ℝ (range c))) (hJ : Jordan.IsJordanCurve Z) :
    ∃ Y Y' B B' S : Set Space3, IsDiscWithRim Y Z ∧ IsDiscWithRim Y' Z ∧ IsDiscWithRim S Z ∧
      Y ∪ Y' = frontier (convexHull ℝ (range c)) ∧ Y ∩ Y' = Z ∧
      B ∪ B' = convexHull ℝ (range c) ∧ B ∩ B' = S ∧
      frontier B = Y ∪ S ∧ frontier B' = Y' ∪ S ∧ Y ∩ S = Z ∧ Y' ∩ S = Z ∧
      S ∩ frontier (convexHull ℝ (range c)) = Z ∧
      B ∩ frontier (convexHull ℝ (range c)) = Y ∧ B' ∩ frontier (convexHull ℝ (range c)) = Y' ∧
      (∀ A ∈ ({B, B', S} : Set (Set Space3)),
        IsPolyhedronWith ((256 * n + 1024) ^ 12) A ∧ _root_.IsConnected A) ∧
      (interior B).Nonempty ∧ (interior B').Nonempty := by
  classical
  obtain ⟨Y, Y', hY, hY', hun, hmeet, htri⟩ := exists_sideTriangles c hZ hZU hJ
  set U := frontier (convexHull ℝ (range c)) with hUdef
  set Δ := convexHull ℝ (range c) with hΔdef
  have hΔ : IsCompact Δ := (finite_range c).isCompact_convexHull ℝ
  let f : ℝ × Space3 → Space3 := fun p => coneAt c p.1 p.2
  have hf : Continuous f := continuous_const.add
    (continuous_fst.smul (continuous_snd.sub continuous_const))
  let C : Set Space3 → Set Space3 := fun A => f '' Icc (0 : ℝ) 1 ×ˢ A
  have hl : ∀ y ∈ U, coneLevel c y = 1 := fun y hy => (coneLevel_eq_one_iff c).2 hy
  have hmem : ∀ A, A ⊆ U → A.Nonempty → ∀ y, y ∈ C A ↔ coneLevel c y ≤ 1 ∧
      (coneLevel c y = 0 ∨ coneBase c y ∈ A) := by
    rintro A hA ⟨a, ha⟩ y
    constructor
    · rintro ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
      have he : coneLevel c (f (r, z)) = r := by
        simp only [f]
        rw [coneLevel_coneAt c hr.1, hl z (hA hz), mul_one]
      refine ⟨he.trans_le hr.2, ?_⟩
      rcases hr.1.eq_or_lt with h | h
      · exact .inl (he.trans h.symm)
      · exact .inr ((coneBase_coneAt c h (hl z (hA hz))).symm ▸ hz)
    · rintro ⟨h1, h | h⟩
      · exact ⟨(0, a), ⟨⟨le_rfl, zero_le_one⟩, ha⟩, by simp [f, coneAt, eq_coneCentre c h]⟩
      · by_cases h0 : coneLevel c y = 0
        · exact ⟨(0, a), ⟨⟨le_rfl, zero_le_one⟩, ha⟩, by simp [f, coneAt, eq_coneCentre c h0]⟩
        · exact ⟨(_, _), ⟨⟨coneLevel_nonneg c y, h1⟩, h⟩, coneAt_coneBase c h0⟩
  have hYU : Y ⊆ U := hun ▸ subset_union_left
  have hY'U : Y' ⊆ U := hun ▸ subset_union_right
  have hZne : Z.Nonempty := by
    obtain ⟨γ, -, -, rfl⟩ := hJ
    exact range_nonempty γ
  have hYne : Y.Nonempty := hZne.mono hY.rim_subset
  have hY'ne : Y'.Nonempty := hZne.mono hY'.rim_subset
  have hmY := hmem Y hYU hYne
  have hmY' := hmem Y' hY'U hY'ne
  have hmZ := hmem Z hZU hZne
  have hbase : ∀ y, coneLevel c y ≠ 0 → coneBase c y ∈ U := fun y hy =>
    (coneLevel_eq_one_iff c).1 (coneLevel_coneBase c hy)
  have hCsub : ∀ A, A ⊆ U → A.Nonempty → C A ⊆ Δ := fun A hA hne y hy =>
    (coneLevel_le_one_iff c).1 ((hmem A hA hne y).1 hy).1
  have hCU : ∀ A, A ⊆ U → A.Nonempty → C A ∩ U = A := fun A hA hne => by
    refine subset_antisymm (fun y hy => ?_) fun a ha =>
      ⟨⟨(1, a), ⟨⟨zero_le_one, le_rfl⟩, ha⟩, by simp [f, coneAt]⟩, hA ha⟩
    obtain ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩ := hy.1
    have h := hl _ hy.2
    simp only [f] at h ⊢
    rw [coneLevel_coneAt c hr.1, hl z (hA hz), mul_one] at h
    obtain rfl : r = 1 := h
    simpa [coneAt] using hz
  have hall : C Y ∪ C Y' = Δ := by
    refine subset_antisymm (union_subset (hCsub Y hYU hYne) (hCsub Y' hY'U hY'ne)) fun y hy => ?_
    have h1 := (coneLevel_le_one_iff c).2 hy
    by_cases h0 : coneLevel c y = 0
    · exact .inl ((hmY y).2 ⟨h1, .inl h0⟩)
    · exact (hun.symm.subset (hbase y h0)).imp (fun h => (hmY y).2 ⟨h1, .inr h⟩)
        fun h => (hmY' y).2 ⟨h1, .inr h⟩
  have hint : C Y ∩ C Y' = C Z := by
    ext y
    rw [mem_inter_iff, hmY, hmY', hmZ]
    constructor
    · rintro ⟨⟨h1, h⟩, -, h'⟩
      refine ⟨h1, ?_⟩
      rcases h with h | h
      · exact .inl h
      · exact h'.imp_right fun h' => hmeet ▸ ⟨h, h'⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨h1, h.imp_right fun h => hY.rim_subset h⟩,
        h1, h.imp_right fun h => hY'.rim_subset h⟩
  have hclosed : ∀ A, IsCompact A → IsClosed (C A) := fun A hA =>
    ((isCompact_Icc.prod hA).image hf).isClosed
  -- the frontiers
  have hfr : ∀ A A', IsDiscWithRim A Z → IsDiscWithRim A' Z → A ∪ A' = U → A ∩ A' = Z →
      C A ∪ C A' = Δ → C A ∩ C A' = C Z → frontier (C A) = A ∪ C Z := by
    intro A A' hA hA' hun hmeet hall hint
    have hAU : A ⊆ U := hun ▸ subset_union_left
    have hA'U : A' ⊆ U := hun ▸ subset_union_right
    have hAne : A.Nonempty := hZne.mono hA.rim_subset
    have hA'ne : A'.Nonempty := hZne.mono hA'.rim_subset
    have hcl := hclosed A hA.isCompact
    rw [hcl.frontier_eq]
    refine subset_antisymm ?_ (union_subset (fun y hy => ?_) fun y hy => ?_)
    · rintro y ⟨hy, hni⟩
      by_cases hyU : y ∈ U
      · exact .inl ((hCU A hAU hAne).subset ⟨hy, hyU⟩)
      refine .inr (hint ▸ ⟨hy, ?_⟩)
      by_contra hy'
      refine hni (mem_interior.2 ⟨interior Δ \ C A', ?_,
        isOpen_interior.sdiff (hclosed A' hA'.isCompact), ?_, hy'⟩)
      · exact fun z hz => (hall.symm.subset (interior_subset hz.1)).resolve_right hz.2
      · exact by_contra fun h => hyU ⟨subset_closure (hCsub A hAU hAne hy), h⟩
    · exact ⟨((hCU A hAU hAne).superset hy).1,
        fun h => (hAU hy).2 (interior_mono (hCsub A hAU hAne) h)⟩
    · refine ⟨(hint.superset hy).1, fun h => ?_⟩
      have hcl' : Z ⊆ closure (A' \ Z) := hA'.isConnected_diff.2.symm ▸ hA'.rim_subset
      have hmem' : y ∈ closure (f '' Ioc (0 : ℝ) 1 ×ˢ (A' \ Z)) := by
        refine image_closure_subset_closure_image hf ?_
        obtain ⟨p, hp, rfl⟩ := hy
        refine mem_image_of_mem f ?_
        rw [closure_prod_eq, closure_Ioc zero_ne_one]
        exact ⟨hp.1, hcl' hp.2⟩
      obtain ⟨-, ho, ⟨r, z⟩, ⟨hr, hz⟩, rfl⟩ := mem_closure_iff.1 hmem' _ isOpen_interior h
      have hzl := hl z (hA'U hz.1)
      obtain ⟨-, h0 | hb⟩ := (hmem A hAU hAne _).1 (interior_subset ho)
      · simp only [f] at h0
        rw [coneLevel_coneAt c hr.1.le, hzl, mul_one] at h0
        exact hr.1.ne' h0
      · simp only [f] at hb
        rw [coneBase_coneAt c hr.1 hzl] at hb
        exact hz.2 (hmeet ▸ ⟨hb, hz.1⟩)
  -- the cone on the curve is a disc
  have hS : IsDiscWithRim (C Z) Z := by
    obtain ⟨γ, hγ, hγi, hγZ⟩ := id hJ
    have hγU : ∀ ζ, γ ζ ∈ U := fun ζ => hZU (hγZ ▸ mem_range_self ζ)
    let j : ℂ → Space3 := fun z => f (‖z‖, γ (Jordan.dir z))
    have hj : ∀ (t : ℝ) (ζ : Circle), 0 ≤ t → j ((t : ℂ) * ζ) = f (t, γ ζ) := fun t ζ ht => by
      simp only [j, Jordan.norm_ofReal_mul_circle ht]
      rcases ht.eq_or_lt with rfl | ht
      · simp [f, coneAt]
      · rw [Jordan.dir_ofReal_mul ht]
    refine ⟨j, ?_, fun z hz w hw he => ?_, ?_, ?_⟩
    · obtain ⟨M, hM⟩ := ((isCompact_range hγ).image
        (continuous_id.sub continuous_const : Continuous fun x => x - coneCentre c)).isBounded
        |>.exists_norm_le
      intro z _
      refine ContinuousAt.continuousWithinAt ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [ContinuousAt, show j 0 = coneCentre c by simp [j, f, coneAt],
          tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (g := fun w => ‖w‖ * M) (fun w => ?_) ?_
        · simp only [j, f, coneAt, add_sub_cancel_left, norm_smul, norm_norm]
          exact mul_le_mul_of_nonneg_left (hM _ (mem_image_of_mem _ (mem_range_self _)))
            (norm_nonneg _)
        · simpa using (continuous_norm.tendsto (0 : ℂ)).mul_const M
      · exact hf.continuousAt.comp (f := fun z => (‖z‖, γ (Jordan.dir z)))
          (continuous_norm.continuousAt.prodMk (hγ.continuousAt.comp
            (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hz0))))
    · have hlev : ∀ z, coneLevel c (j z) = ‖z‖ := fun z => by
        simp only [j, f]
        rw [coneLevel_coneAt c (norm_nonneg z), hl _ (hγU _), mul_one]
      have hn : ‖z‖ = ‖w‖ := by rw [← hlev, he, hlev]
      rcases eq_or_ne z 0 with rfl | hz0
      · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
      have hb := congrArg (coneBase c) he
      simp only [j, f] at hb
      rw [coneBase_coneAt c (norm_pos_iff.2 hz0) (hl _ (hγU _)), coneBase_coneAt c
        (hn ▸ norm_pos_iff.2 hz0) (hl _ (hγU _))] at hb
      have hw0 : w ≠ 0 := norm_pos_iff.1 (hn ▸ norm_pos_iff.2 hz0)
      rw [← Jordan.norm_mul_dir hz0, ← Jordan.norm_mul_dir hw0, hn, hγi hb]
    · refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_image_of_mem f
          ⟨⟨norm_nonneg z, mem_closedBall_zero_iff.1 hz⟩, hγZ ▸ mem_range_self _⟩
      · rintro _ ⟨⟨r, _⟩, ⟨hr, hz⟩, rfl⟩
        obtain ⟨ζ, rfl⟩ := hγZ.symm ▸ hz
        exact ⟨(r : ℂ) * ζ, mem_closedBall_zero_iff.2
          ((Jordan.norm_ofReal_mul_circle hr.1 ζ).trans_le hr.2), hj r ζ hr.1⟩
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [j, f, coneAt, mem_sphere_zero_iff_norm.1 hz, one_smul, add_sub_cancel]
        exact hγZ ▸ mem_range_self _
      · intro hy
        obtain ⟨ζ, rfl⟩ := hγZ.symm ▸ hy
        refine ⟨((1 : ℝ) : ℂ) * ζ, ?_, ?_⟩
        · exact mem_sphere_zero_iff_norm.2 (Jordan.norm_ofReal_mul_circle zero_le_one ζ)
        · rw [hj 1 ζ zero_le_one]
          simp [f, coneAt]
  -- the cones as polyhedra
  have hpoly : ∀ A ∈ ({Y, Y', Z} : Set (Set Space3)), A.Nonempty →
      IsPolyhedronWith ((256 * n + 1024) ^ 12) (C A) := fun A hA hne => by
    obtain ⟨T, hTc, hT, rfl⟩ := htri A hA
    rw [show C (⋃ s ∈ T, convexHull ℝ (s : Set Space3)) = ⋃ s ∈ T,
      convexHull ℝ ((insert (coneCentre c) s : Finset Space3) : Set Space3) from ?_]
    · exact ((IsPolyhedronWith.biUnion_finset T (B := 1)) fun s hs =>
        isPolyhedronWith_convexHull_finset (Finset.insert_nonempty _ _)
          ((Finset.card_insert_le _ _).trans (by have := (hT s hs).2; omega))).mono
        ((mul_one _).trans_le hTc)
    ext y
    simp only [C, prod_iUnion, image_iUnion, mem_iUnion]
    refine exists_congr fun s => exists_congr fun hs => ?_
    rw [Finset.coe_insert, convexHull_insert (hT s hs).1, convexJoin_singleton_left,
      mem_iUnion₂]
    simp only [segment_eq_image', mem_image, mem_prod, Prod.exists, f, coneAt]
    exact ⟨fun ⟨r, z, ⟨hr, hz⟩, h⟩ => ⟨z, hz, r, hr, h⟩,
      fun ⟨z, hz, r, hr, h⟩ => ⟨r, z, ⟨hr, hz⟩, h⟩⟩
  have hconn : ∀ A, IsDiscWithRim A Z → _root_.IsConnected (C A) := fun A hA =>
    ((isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).prod
      (hA.isConnected_diff.2 ▸ hA.isConnected_diff.1.closure)).image f hf.continuousOn
  have hZconn : _root_.IsConnected Z := by
    obtain ⟨γ, hγ, -, rfl⟩ := id hJ
    exact isConnected_range hγ
  have hZY : Y ∩ C Z = Z := subset_antisymm
    (fun y hy => (hCU Z hZU hZne).subset ⟨hy.2, hYU hy.1⟩)
    fun y hy => ⟨hY.rim_subset hy, ((hCU Z hZU hZne).superset hy).1⟩
  have hZY' : Y' ∩ C Z = Z := subset_antisymm
    (fun y hy => (hCU Z hZU hZne).subset ⟨hy.2, hY'U hy.1⟩)
    fun y hy => ⟨hY'.rim_subset hy, ((hCU Z hZU hZne).superset hy).1⟩
  have hinner : ∀ A, IsDiscWithRim A Z → A ⊆ U → frontier (C A) = A ∪ C Z →
      (interior (C A)).Nonempty := fun A hA hAU hfA => by
    obtain ⟨p, hp, hpZ⟩ := hA.isConnected_diff.1.nonempty
    have hpl : coneLevel c (f (1 / 2, p)) = 1 / 2 := by
      simp only [f]
      rw [coneLevel_coneAt c (by norm_num), hl p (hAU hp), mul_one]
    refine ⟨f (1 / 2, p), by_contra fun h => ?_⟩
    have hfr' : f (1 / 2, p) ∈ frontier (C A) :=
      ⟨subset_closure (mem_image_of_mem f ⟨⟨by norm_num, by norm_num⟩, hp⟩), h⟩
    rcases hfA.subset hfr' with h | h
    · have := hl _ (hAU h)
      rw [hpl] at this
      norm_num at this
    · obtain ⟨-, h0 | hb⟩ := (hmZ _).1 h
      · rw [hpl] at h0
        norm_num at h0
      · simp only [f] at hb
        rw [coneBase_coneAt c (by norm_num) (hl p (hAU hp))] at hb
        exact hpZ hb
  have hfY := hfr Y Y' hY hY' hun hmeet hall hint
  have hfY' := hfr Y' Y hY' hY ((union_comm _ _).trans hun) ((inter_comm _ _).trans hmeet)
    ((union_comm _ _).trans hall) ((inter_comm _ _).trans hint)
  refine ⟨Y, Y', C Y, C Y', C Z, hY, hY', hS, hun, hmeet, hall, hint, hfY, hfY', hZY, hZY',
    hCU Z hZU hZne, hCU Y hYU hYne, hCU Y' hY'U hY'ne, ?_, hinner Y hY hYU hfY,
    hinner Y' hY' hY'U hfY'⟩
  rintro A (rfl | rfl | rfl)
  · exact ⟨hpoly Y (by simp) hYne, hconn Y hY⟩
  · exact ⟨hpoly Y' (by simp) hY'ne, hconn Y' hY'⟩
  · exact ⟨hpoly Z (by simp) hZne,
      ((isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).prod hZconn).image f hf.continuousOn⟩

end LowDimensionalTopology.Tower
