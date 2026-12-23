/-
The lines of a gluing read from a spine, and their lengths.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingReading
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ReadingSubdivision
import Canon.Topology.ThreeManifold.Moise.Proofs.LocallyFiniteSubdivision

/-!
# Lengths of triple lines

In a reading of a gluing each face has its triple line, that of the partner face is the same line
backwards, and in a special polyhedron every singular edge lies on one of them.  Splitting the
first edge of a line makes it one edge longer, its reverse with it, and leaves the other lines
alone, so any larger lengths alike on partners are those of some subdivision.

## Main definitions and results

* `Canon.GluingSpines.IsLineSystem`: the lines of a reading, with their lengths.
* `Canon.GluingSpines.exists_subdivision_lengths`: larger lengths occur in a subdivision.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} {σ : Type} {g : TetrahedralGluing σ} {η : σ → E}
  {germ : σ → Fin 4 → E}

/-- The triple lines of a reading, one for each face, with their numbers of edges. -/
structure IsLineSystem (hK : L.faces.Finite) (g : TetrahedralGluing σ) (η : σ → E)
    (germ : σ → Fin 4 → E) (k : σ × Fin 4 → ℕ) (v : σ × Fin 4 → ℕ → E) : Prop where
  /-- The gluing is read from the spine. -/
  reading : IsReading hK g η germ
  /-- Each face has a line. -/
  line : ∀ x, IsTripleLine hK (k x) (v x)
  /-- It starts at the node of the tetrahedron. -/
  start : ∀ x, v x 0 = η x.1
  /-- It starts towards the face. -/
  second : ∀ x, v x 1 = germ x.1 x.2

variable (hL : IsSpineComplex L) {k : σ × Fin 4 → ℕ} {v : σ × Fin 4 → ℕ → E}

/-- A reading has lines. -/
theorem exists_isLineSystem (h : IsReading hL.finite g η germ) :
    ∃ k v, IsLineSystem hL.finite g η germ k v := by
  choose k v hv h0 h1 using fun x : σ × Fin 4 ↦ exists_tripleLine hL
    (h.node_bijOn.mapsTo (mem_univ x.1))
    (isSingularEdge_of_numbering hL h.node_bijOn h.germ_bijOn x.1 x.2)
  exact ⟨k, v, h, hv, h0, h1⟩

namespace IsLineSystem

variable (h : IsLineSystem hL.finite g η germ k v)
include h

/-- A line is known by its face. -/
theorem eq_of_start {x y : σ × Fin 4} (e0 : v x 0 = v y 0) (e1 : v x 1 = v y 1) : x = y := by
  rw [h.start, h.start] at e0
  have et := h.reading.node_bijOn.injOn (mem_univ _) (mem_univ _) e0
  rw [h.second, h.second, et] at e1
  exact Prod.ext et ((h.reading.germ_bijOn y.1).injOn (mem_univ _) (mem_univ _) e1)

/-- The line of the partner face is the line backwards. -/
theorem partner (x : σ × Fin 4) : k (g.partner x) = k x ∧
    ∀ m, m ≤ k x → v (g.partner x) m = v x (k x - m) := by
  obtain ⟨t, a⟩ := x
  have hη := h.reading.node_bijOn
  have hg := h.reading.germ_bijOn
  have hv := h.line (t, a)
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨τ, hτ, -⟩ := existsUnique_isWingAt hL hη hg t hb.symm
  obtain ⟨τ', -, hl⟩ := h.reading.wing t a b hb.symm τ hτ
  have h0 : v (t, a) 0 = η t := h.start _
  have h1 : v (t, a) 1 = germ t a := h.second _
  rw [← h0, ← h1] at hl
  rcases hv.eq_or_last hL (by rw [h0, h1]; exact hτ.1) (hη.mapsTo (mem_univ _))
      (Finset.mem_insert_self _ _) hl with ⟨hd, -, hq⟩ | ⟨hd, hq⟩
  · rw [h0] at hq
    have ht := hη.injOn (mem_univ _) (mem_univ _) hq
    rw [h0, h1, ht] at hd
    exact absurd (Prod.ext ht ((hg t).injOn (mem_univ _) (mem_univ _) (eq_of_pair_eq hd)))
      (g.partner_ne (t, a))
  · rw [hq, Finset.pair_comm (v (t, a) (k (t, a) - 1))] at hd
    obtain ⟨e, hm⟩ := (h.line (g.partner (t, a))).eq_of_start hL (hv.rev hL)
      (by rw [h.start, hq]; simp) (by rw [h.second]; exact eq_of_pair_eq hd)
    exact ⟨e, fun m hm' ↦ hm m (e.symm ▸ hm')⟩

/-- An edge passed alike in two lines gives the same face and place. -/
theorem eq_of_dir {x y : σ × Fin 4} {i j : ℕ} (hi : i < k x) (hj : j < k y)
    (e0 : v x i = v y j) (e1 : v x (i + 1) = v y (j + 1)) : x = y ∧ i = j := by
  obtain ⟨hij, -, hall⟩ := (h.line x).eq_of_dir hL (h.line y) hi hj e0 e1
  exact ⟨h.eq_of_start hL (hall 0 (Nat.zero_le _)) (hall 1 (h.line x).pos), hij⟩

/-- An edge passed in opposite senses gives the partner face. -/
theorem eq_of_back {x y : σ × Fin 4} {i j : ℕ} (hi : i < k x) (hj : j < k y)
    (e0 : v x i = v y (j + 1)) (e1 : v x (i + 1) = v y j) :
    y = g.partner x ∧ j + i + 1 = k x := by
  obtain ⟨hk, hm⟩ := h.partner hL x
  have hp0 : v (g.partner x) (k x - (i + 1)) = v x (i + 1) := by
    rw [hm _ (by omega), Nat.sub_sub_self (by omega)]
  have hp1 : v (g.partner x) (k x - (i + 1) + 1) = v x i := by
    rw [hm _ (by omega)]
    exact congrArg (v x) (by omega)
  obtain ⟨hy, hji⟩ := h.eq_of_dir hL hj (show k x - (i + 1) < k (g.partner x) by omega)
    (e1.symm.trans hp0.symm) (e0.symm.trans hp1.symm)
  exact ⟨hy, by omega⟩

/-- Two lines with an edge in common are equal or opposite there. -/
theorem eq_or_back {x y : σ × Fin 4} {i j : ℕ} (hi : i < k x) (hj : j < k y)
    (he : ({v x i, v x (i + 1)} : Finset E) = {v y j, v y (j + 1)}) :
    x = y ∧ i = j ∨ y = g.partner x ∧ j + i + 1 = k x := by
  have hmem : v x i = v y j ∨ v x i = v y (j + 1) := by
    have : v x i ∈ ({v y j, v y (j + 1)} : Finset E) := he ▸ Finset.mem_insert_self _ _
    simpa using this
  rcases hmem with e0 | e0
  · rw [e0] at he
    exact .inl (h.eq_of_dir hL hi hj e0 (eq_of_pair_eq he))
  · rw [e0, Finset.pair_comm (v y j)] at he
    exact .inr (h.eq_of_back hL hi hj e0 (eq_of_pair_eq he))

/-- In a special polyhedron every singular edge is on a line of the system. -/
theorem exists_index [FiniteDimensional ℝ E] (hspec : IsSpecialPolyhedron L.space) {d : Finset E}
    (hd : IsSingularEdge hL.finite d) : ∃ x i, i < k x ∧ d = {v x i, v x (i + 1)} := by
  obtain ⟨l, w, i, hw, hi, rfl⟩ := exists_tripleLine_through hL hspec hd
  obtain ⟨t, -, ht⟩ := h.reading.node_bijOn.surjOn hw.first
  have he := hw.edge 0 hw.pos
  obtain ⟨a, -, ha⟩ := (h.reading.germ_bijOn t).surjOn (Finset.mem_coe.2
    ((mem_branchVertices_iff hL (h.reading.node_bijOn.mapsTo (mem_univ t)).1).2
      ⟨ht.symm ▸ he.ne.symm, ht.symm ▸ he⟩))
  obtain ⟨rfl, hall⟩ := (h.line (t, a)).eq_of_start hL hw (by rw [h.start, ht])
    (by rw [h.second, ha])
  exact ⟨(t, a), i, hi, by rw [hall i hi.le, hall (i + 1) hi]⟩

end IsLineSystem

/-- The inner point of an edge at which it is split gives two edges of the split complex. -/
theorem pair_lineMap_mem_faces_splitEdge {a b u : E} (hab : a ≠ b)
    (he : ({a, b} : Finset E) ∈ L.faces) (hu : u = a ∨ u = b) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    {u, AffineMap.lineMap a b θ} ∈ (L.splitEdge hab h0 h1).faces := by
  have hnone : Finset.eraseNone ({some u, none} : Finset (Option E)) = {u} := by
    ext z
    simp
  refine ⟨_, ⟨{some u, none}, ⟨Finset.insert_nonempty _ _, ?_, fun _ ↦ ?_, fun hn ↦ ?_⟩, rfl⟩, ?_⟩
  · rw [hnone]
    intro hsub
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton] at hsub
    exact hab (hsub.1.trans hsub.2.symm)
  · rw [hnone, Finset.union_eq_right.2 (by
      rcases hu with rfl | rfl <;> simp)]
    exact he
  · simp at hn
  · simp only [Finset.image_insert, Finset.image_singleton, LinearMap.comp_apply,
      SimplicialComplex.weightedSum_splitMap_single_some,
      SimplicialComplex.weightedSum_splitMap_single_none]

variable [FiniteDimensional ℝ E]

/-- Splitting the first edge of a line lengthens it and its reverse by one edge. -/
theorem exists_split_line (h : IsLineSystem hL.finite g η germ k v)
    (hfull : IsFullSingular hL.finite) (hspec : IsSpecialPolyhedron L.space) (x : σ × Fin 4) :
    ∃ (L₁ : SimplicialComplex ℝ E) (hL₁ : IsSpineComplex L₁), L₁.space = L.space ∧
      IsFullSingular hL₁.finite ∧ ∃ germ₁ k₁ v₁, IsLineSystem hL₁.finite g η germ₁ k₁ v₁ ∧
        k₁ x = k x + 1 ∧ k₁ (g.partner x) = k x + 1 ∧
        ∀ y, y ≠ x → y ≠ g.partner x → k₁ y = k y := by
  classical
  have hx := h.line x
  set a := v x 0 with ha
  set b := v x 1 with hb
  have he : IsSingularEdge hL.finite {a, b} := hx.edge 0 hx.pos
  have hab : a ≠ b := he.ne
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  set m := AffineMap.lineMap a b (1 / 2 : ℝ) with hm
  set L₁ := L.splitEdge hab h0 h1
  have hsub : IsSubdivision L₁ L := ⟨SimplicialComplex.space_splitEdge hab h0 h1, fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ :=
      SimplicialComplex.exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hs
    exact ⟨t, ht, (subset_convexHull ℝ _).trans hst⟩⟩
  have hfin : L₁.faces.Finite := SimplicialComplex.finite_faces_splitEdge hL.finite hab h0 h1
  have hL₁ := isSpineComplex_of_isSubdivision hfin hsub hspec.1
  refine ⟨L₁, hL₁, hsub.space_eq, ?_⟩
  have hS := singularSet_eq_of_isSubdivision hL.finite hL₁.finite hsub hspec.1
  have hN := nodes_eq_of_isSubdivision hL.finite hL₁.finite hsub hspec.1
  have hmseg : m ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨1 / 2, ⟨h0.le, h1.le⟩, rfl⟩
  have hhull : convexHull ℝ (({a, b} : Finset E) : Set E) = segment ℝ a b := by
    rw [Finset.coe_pair, convexHull_pair]
  have hmS : m ∈ singularSet hL.finite :=
    mem_biUnion (x := ({a, b} : Finset E)) he (hhull.symm ▸ hmseg)
  -- the singular set is still full
  have hfull₁ : IsFullSingular hL₁.finite := fun s hs hsA ↦ by
    rw [hS] at hsA ⊢
    obtain ⟨r, hr, t, htr, -, rfl | ⟨rfl, har, hbr⟩⟩ :=
      SimplicialComplex.exists_of_mem_faces_splitEdge hab h0 h1 hs
    · exact hfull s (L.down_closed hr htr (L₁.nonempty_of_mem_faces hs)) hsA
    · have hu : t ∪ {a, b} ∈ L.faces := L.down_closed hr
        (Finset.union_subset htr (by simp [Finset.insert_subset_iff, har, hbr]))
        ((Finset.insert_nonempty a _).mono Finset.subset_union_right)
      obtain ⟨e, hee, hue⟩ := exists_singularEdge_of_subset hL hfull hu fun z hz ↦ by
        rcases Finset.mem_union.1 hz with hz | hz
        exacts [hsA z (Finset.mem_insert_of_mem hz), he.coe_subset hz]
      obtain rfl : ({a, b} : Finset E) = e := Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans hue) (by rw [hee.2.1, he.2.1])
      refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans
        fun z hz ↦ mem_biUnion (x := ({a, b} : Finset E)) he hz
      rw [Finset.coe_insert]
      exact insert_subset (hhull.symm ▸ hmseg) ((Finset.coe_subset.2
        (Finset.subset_union_left.trans hue)).trans (subset_convexHull ℝ _))
  refine ⟨hfull₁, ?_⟩
  -- singular edges of the finer complex
  have hkeep : ∀ {p q : E}, IsSingularEdge hL.finite {p, q} → ({p, q} : Finset E) ≠ {a, b} →
      IsSingularEdge hL₁.finite {p, q} := fun {p q} hpq hne ↦ by
    refine isSingularEdge_of_subset hL₁ hfull₁ (SimplicialComplex.mem_faces_splitEdge_of_not_subset
      hab h0 h1 hpq.1 fun hs ↦ hne ?_) hpq.2.1 (by rw [hS]; exact hpq.coe_subset)
    exact (Finset.eq_of_subset_of_card_le hs (by rw [hpq.2.1, he.2.1])).symm
  have hmL : ({m} : Finset E) ∉ L.faces := fun hm' ↦ by
    have hmo : m ∈ openFace ({a, b} : Finset E) := by
      refine ⟨fun _ ↦ 1 / 2, fun _ _ ↦ h0, by rw [Finset.sum_pair hab]; norm_num, ?_⟩
      rw [Finset.sum_pair hab, hm, AffineMap.lineMap_apply_module]
      norm_num
    have := congrArg Finset.card (face_eq_of_mem_openFace he.1 hm' hmo
      (show m ∈ openFace ({m} : Finset E) by rw [openFace_singleton]; rfl))
    rw [he.2.1, Finset.card_singleton] at this
    omega
  have hnem : ∀ y i, i ≤ k y → v y i ≠ m := fun y i hi e ↦ hmL (e ▸ by
    rcases hi.eq_or_lt with rfl | hi
    exacts [(h.line y).last.1, L.down_closed ((h.line y).edge i hi).1 (by simp)
      (Finset.singleton_nonempty _)])
  have hsplit : ∀ u, u = a ∨ u = b → IsSingularEdge hL₁.finite {u, m} := fun u hu ↦ by
    have hum : u ≠ m := by
      rcases hu with rfl | rfl
      exacts [hnem x 0 (Nat.zero_le _), hnem x 1 hx.pos]
    refine isSingularEdge_of_subset hL₁ hfull₁
      (pair_lineMap_mem_faces_splitEdge hab he.1 hu h0 h1) (Finset.card_pair hum) ?_
    rw [hS, Finset.coe_pair]
    refine insert_subset (he.coe_subset ?_) (singleton_subset_iff.2 hmS)
    rcases hu with rfl | rfl <;> simp
  -- the longer line
  let w : ℕ → E := fun j ↦ if j = 0 then a else if j = 1 then m else v x (j - 1)
  have hw2 : ∀ j, w (j + 2) = v x (j + 1) := fun j ↦ by simp [w]
  have hw : IsTripleLine hL₁.finite (k x + 1) w := by
    refine ⟨Nat.succ_pos _, ?_, ?_, fun j h0j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hN]
      exact hx.first
    · obtain ⟨l, hl⟩ : ∃ l, k x = l + 1 := ⟨k x - 1, by have := hx.pos; omega⟩
      rw [hN, hl, hw2, ← hl]
      exact hx.last
    · rw [hN]
      obtain rfl | ⟨l, rfl⟩ : j = 1 ∨ ∃ l, j = l + 2 := by
        rcases Nat.lt_or_ge j 2 with h2 | h2
        exacts [.inl (by omega), .inr ⟨j - 2, by omega⟩]
      · exact fun hn ↦ hmL hn.1
      · rw [hw2]
        exact hx.inner _ (Nat.succ_pos _) (by omega)
    · obtain rfl | rfl | ⟨l, rfl⟩ : j = 0 ∨ j = 1 ∨ ∃ l, j = l + 2 := by
        rcases Nat.lt_or_ge j 2 with h2 | h2
        exacts [by omega, .inr (.inr ⟨j - 2, by omega⟩)]
      · exact hsplit a (.inl rfl)
      · rw [hw2 0, show w 1 = m from rfl, Finset.pair_comm]
        exact hsplit b (.inr rfl)
      · rw [hw2, show l + 2 + 1 = l + 1 + 2 by omega, hw2]
        exact hkeep (hx.edge (l + 1) (by omega)) fun e ↦
          absurd (hx.edge_inj hL (by omega) hx.pos e) (by omega)
    · obtain rfl | rfl | ⟨l, rfl⟩ : j = 0 ∨ j = 1 ∨ ∃ l, j = l + 2 := by
        rcases Nat.lt_or_ge j 2 with h2 | h2
        exacts [by omega, .inr (.inr ⟨j - 2, by omega⟩)]
      · rw [hw2]
        exact hab
      · rw [show 1 + 2 = 1 + 2 from rfl, hw2]
        exact (hnem x 2 (by omega)).symm
      · rw [hw2, show l + 2 + 2 = l + 2 + 2 from rfl, hw2]
        exact hx.turn (l + 1) (by omega)
  -- the other lines
  have hold : ∀ y, y ≠ x → y ≠ g.partner x → IsTripleLine hL₁.finite (k y) (v y) := fun y hy hy' ↦
    ⟨(h.line y).pos, hN ▸ (h.line y).first, hN ▸ (h.line y).last,
      fun j h0j hj ↦ hN ▸ (h.line y).inner j h0j hj,
      fun j hj ↦ hkeep ((h.line y).edge j hj) fun e ↦ by
        rcases h.eq_or_back hL hx.pos hj (e.symm : ({v x 0, v x (0 + 1)} : Finset E) = _) with
          ⟨e', -⟩ | ⟨e', -⟩
        exacts [hy e'.symm, hy' e'],
      (h.line y).turn⟩
  -- their first edges
  obtain ⟨germ₁, hread, hseg⟩ :=
    exists_isReading_of_isSubdivision hL.finite hL₁.finite hsub hspec.1 h.reading
  have hgerm : ∀ (y : σ × Fin 4) (l : ℕ) (u : ℕ → E), IsTripleLine hL₁.finite l u →
      u 0 = η y.1 → u 1 ∈ segment ℝ (η y.1) (germ y.1 y.2) → u 1 = germ₁ y.1 y.2 := by
    intro y l u hu hu0 hu1
    have hye := (isSingularEdge_of_numbering hL h.reading.node_bijOn h.reading.germ_bijOn y.1 y.2)
    have hge := isSingularEdge_of_numbering hL₁ hread.node_bijOn hread.germ_bijOn y.1 y.2
    have hue := hu.edge 0 hu.pos
    rw [hu0] at hue
    have hc : convexHull ℝ (({η y.1, germ y.1 y.2} : Finset E) : Set E) =
        segment ℝ (η y.1) (germ y.1 y.2) := by
      rw [Finset.coe_pair, convexHull_pair]
    rw [← hc] at hu1
    have hg1 : germ₁ y.1 y.2 ∈ convexHull ℝ (({η y.1, germ y.1 y.2} : Finset E) : Set E) :=
      hc.symm ▸ hseg y.1 y.2
    exact eq_of_same_side hye.ne hye.1 (subset_convexHull ℝ _ (by simp)) hu1 hg1 hue.1 hge.1
      hue.ne.symm (mul_pos_of_neg_of_neg (sub_neg.2 (bary_lt_bary_self hye.ne hye.1 hu1
        hue.ne.symm)) (sub_neg.2 (bary_lt_bary_self hye.ne hye.1 hg1 hge.ne.symm)))
  obtain ⟨k₁, v₁, h₁⟩ := exists_isLineSystem hL₁ hread
  have hkx : k₁ x = k x + 1 := ((h₁.line x).eq_of_start hL₁ hw (by rw [h₁.start, ← h.start x]; rfl)
    (by rw [h₁.second, hgerm x _ w hw (h.start x) (by rw [← h.start x, ← h.second x]; exact hmseg)]
    )).1
  refine ⟨germ₁, k₁, v₁, h₁, hkx, by rw [(h₁.partner hL₁ x).1, hkx], fun y hy hy' ↦ ?_⟩
  exact ((h₁.line y).eq_of_start hL₁ (hold y hy hy') (by rw [h₁.start, h.start])
    (by rw [h₁.second, hgerm y _ _ (hold y hy hy') (h.start y)
      (by rw [h.second]; exact right_mem_segment ℝ _ _)])).1

/-- Larger lengths alike on partner faces are those of the lines of a subdivision. -/
theorem exists_subdivision_lengths (h : IsLineSystem hL.finite g η germ k v)
    (hfull : IsFullSingular hL.finite) (hspec : IsSpecialPolyhedron L.space) {N : σ × Fin 4 → ℕ}
    (hN : ∀ x, k x ≤ N x) (hNp : ∀ x, N (g.partner x) = N x) :
    ∃ (L₁ : SimplicialComplex ℝ E) (hL₁ : IsSpineComplex L₁), L₁.space = L.space ∧
      IsFullSingular hL₁.finite ∧ ∃ germ₁ v₁, IsLineSystem hL₁.finite g η germ₁ N v₁ := by
  classical
  have : Finite σ := by
    refine Finite.of_finite_univ (Set.Finite.of_finite_image ?_ h.reading.node_bijOn.injOn)
    refine ((hL.finite.preimage (f := fun q : E ↦ ({q} : Finset E))
      Finset.singleton_injective.injOn)).subset ?_
    rintro _ ⟨t, -, rfl⟩
    exact (h.reading.node_bijOn.mapsTo (mem_univ t)).1
  have := Fintype.ofFinite σ
  obtain ⟨d, hd⟩ : ∃ d, ∑ x, (N x - k x) ≤ d := ⟨_, le_rfl⟩
  induction d generalizing L germ k v with
  | zero =>
    obtain rfl : k = N := funext fun x ↦ by
      have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hd)) x (Finset.mem_univ x)
      have := hN x
      omega
    exact ⟨L, hL, rfl, hfull, germ, v, h⟩
  | succ d ih =>
    by_cases hall : ∀ x, N x ≤ k x
    · exact ih hL h hfull hspec hN
        ((Finset.sum_eq_zero fun x _ ↦ Nat.sub_eq_zero_of_le (hall x)).trans_le (Nat.zero_le d))
    push Not at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨L₁, hL₁, hsp, hfull₁, germ₁, k₁, v₁, h₁, hk1, hk2, hk3⟩ :=
      exists_split_line hL h hfull hspec x
    have hkp := (h.partner hL x).1
    have hN₁ : ∀ y, k y ≤ k₁ y ∧ k₁ y ≤ N y := fun y ↦ by
      have := hN y
      by_cases hy : y = x
      · subst hy
        omega
      by_cases hy' : y = g.partner x
      · subst hy'
        have := hNp x
        omega
      have := hk3 y hy hy'
      omega
    obtain ⟨L₂, hL₂, hsp₂, hfull₂, hrest⟩ := ih hL₁ h₁ hfull₁ (hsp.symm ▸ hspec) (fun y ↦ (hN₁ y).2)
      (by
        have := Finset.sum_lt_sum (s := Finset.univ) (f := fun y ↦ N y - k₁ y)
          (g := fun y ↦ N y - k y)
          (fun y _ ↦ Nat.sub_le_sub_left (hN₁ y).1 _) ⟨x, Finset.mem_univ x, by omega⟩
        omega)
    exact ⟨L₂, hL₂, hsp₂.trans hsp, hfull₂, hrest⟩

end Canon.GluingSpines
