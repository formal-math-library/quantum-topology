/-
At most two triangles round a slab at an edge of the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Pairs

/-!
# Triangles round a slab

A triangle of the exterior that lies in a page, or in the boundary and in a slab, has three pairs
whose two numbers of vertices follow one of six patterns.  So an edge of such triangles has one of
eight patterns, and for each the third pair has at most two possible values.

## Main definitions

* `LowDimensionalTopology.GridJoin.IsSphereTriple`: the triangles round a slab, by pairs.

## Main results

* `LowDimensionalTopology.GridJoin.exists_thirds`: at most two of them at an edge.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {j : Fin n}
  {p q r x y z : Finset (Vertex n) × Finset (Vertex n)}

/-- The numbers of vertices of the two members of a pair. -/
def pairDims (p : Finset (Vertex n) × Finset (Vertex n)) : ℕ × ℕ := (p.1.card, p.2.card)

omit [NeZero n] in
/-- A greater pair has more vertices. -/
theorem pairDims_lt (h : p < q) : p.1.card + p.2.card < q.1.card + q.2.card := by
  have h₁ := card_le_card h.le.1
  have h₂ := card_le_card h.le.2
  refine lt_of_le_of_ne (Nat.add_le_add h₁ h₂) fun e => h.ne ?_
  exact Prod.ext (eq_of_subset_of_card_le h.le.1 (by omega))
    (eq_of_subset_of_card_le h.le.2 (by omega))

/-- A triangle round a slab, by its pairs in order: it is in one of the two pages or it is in the
boundary and in the slab. -/
structure IsSphereTriple (G : Grid.Diagram n) (j : Fin n)
    (p q r : Finset (Vertex n) × Finset (Vertex n)) : Prop where
  pair₁ : IsPair G p
  pair₂ : IsPair G q
  pair₃ : IsPair G r
  lt₁ : p < q
  lt₂ : q < r
  cross : r.1 ⊆ p.2
  side : (∃ k, (k = j ∨ k = j + 1) ∧ r.2.toRight ⊆ {k}) ∨
    (p.1 ≠ ∅ ∧ r.2.toRight ⊆ {j, j + 1})

/-- The six patterns of the numbers of vertices, three in a page and three in the boundary. -/
theorem IsSphereTriple.dims (h : IsSphereTriple G j p q r) :
    ((∃ k, (k = j ∨ k = j + 1) ∧ r.2.toRight ⊆ {k}) ∧
        (pairDims p = (0, 2) ∧ (pairDims q = (0, 3) ∨ pairDims q = (1, 2)) ∧ pairDims r = (1, 3) ∨
          pairDims p = (0, 3) ∧ pairDims q = (1, 3) ∧ pairDims r = (2, 3))) ∨
      (r.2.toRight ⊆ {j, j + 1} ∧
        (pairDims p = (1, 2) ∧ pairDims q = (1, 3) ∧ pairDims r = (1, 4) ∨
          pairDims p = (1, 3) ∧ (pairDims q = (1, 4) ∨ pairDims q = (2, 3)) ∧
            pairDims r = (2, 4))) := by
  have h₁ := pairDims_lt h.lt₁
  have h₂ := pairDims_lt h.lt₂
  have b₁ := h.pair₁.card_snd
  have b₂ := h.pair₃.card_fst_le
  have b₃ := h.pair₃.card_snd
  have c := h.pair₁.three_le_of_card_fst h.pair₃ h.cross
  have c' := h.pair₂.three_le_of_card_fst h.pair₂ h.pair₂.2.2.2
  have m₁ := card_le_card h.lt₁.le.1
  have m₂ := card_le_card h.lt₁.le.2
  have m₃ := card_le_card h.lt₂.le.1
  have m₄ := card_le_card h.lt₂.le.2
  simp only [pairDims, Prod.mk.injEq]
  rcases h.side with hk | ⟨hne, hk⟩
  · have : r.2.card ≤ 3 := by
      obtain ⟨k, -, hk⟩ := hk
      exact card_le_three_of_page h.pair₃.2.1 hk
    exact .inl ⟨hk, by omega⟩
  · have hne' := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    exact .inr ⟨hk, by omega⟩

variable (G j x y) in
/-- A third pair at an edge. -/
def IsThird (z : Finset (Vertex n) × Finset (Vertex n)) : Prop :=
  IsSphereTriple G j z x y ∨ IsSphereTriple G j x z y ∨ IsSphereTriple G j x y z

omit [NeZero n] in
/-- An edge at a vertex, in a set, is given by its other end. -/
theorem exists_pair_eq {v : Vertex n} {A T : Finset (Vertex n)} (hv : v ∈ A) (hA : A.card = 2)
    (hAT : A ⊆ T) : ∃ w ∈ T.erase v, A = {v, w} := by
  obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < A.card) v
  refine ⟨w, mem_erase.2 ⟨hwv, hAT hw⟩, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp [insert_subset_iff, hv, hw]
  · rw [hA, card_pair hwv.symm]

omit [NeZero n] in
/-- A set with one more member is got by adding it. -/
theorem exists_eq_insert {A B : Finset (Vertex n)} (hAB : A ⊆ B) (hc : B.card = A.card + 1) :
    ∃ e ∈ B \ A, B = insert e A := by
  obtain ⟨e, he, heA⟩ := exists_of_ssubset
    (hAB.ssubset_of_ne fun e => by rw [e] at hc; omega : A ⊂ B)
  refine ⟨e, mem_sdiff.2 ⟨he, heA⟩, (eq_of_subset_of_card_le (insert_subset he hAB) ?_).symm⟩
  rw [card_insert_of_notMem heA, hc]

/-- The third pair at an edge from the first pair to the last is between them. -/
theorem exists_thirds_between (hd : y.1.card + y.2.card = x.1.card + x.2.card + 2)
    (hxy : x ≤ y) :
    ∃ D : Finset (Finset (Vertex n) × Finset (Vertex n)), D.card ≤ 2 ∧
      ∀ z, IsThird G j x y z → z ∈ D := by
  refine ⟨(y.1 \ x.1).image (fun e => (insert e x.1, x.2)) ∪
    (y.2 \ x.2).image (fun e => (x.1, insert e x.2)), ?_, fun z hz => ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_sdiff_of_subset hxy.1, card_sdiff_of_subset hxy.2]
    have h₁ := card_le_card hxy.1
    have h₂ := card_le_card hxy.2
    omega
  · rcases hz with h | h | h <;> have hs := h.dims <;>
      simp only [pairDims, Prod.mk.injEq] at hs
    · omega
    · have h₁ := h.lt₁.le
      have h₂ := h.lt₂.le
      have m₁ := card_le_card h₁.1
      have m₂ := card_le_card h₁.2
      rcases (show z.1.card = x.1.card + 1 ∧ z.2.card = x.2.card ∨
          z.1.card = x.1.card ∧ z.2.card = x.2.card + 1 by omega) with ⟨ha, hu⟩ | ⟨ha, hu⟩
      · obtain ⟨e, he, heq⟩ := exists_eq_insert h₁.1 ha
        exact mem_union_left _ (mem_image.2 ⟨e, sdiff_subset_sdiff h₂.1 subset_rfl he,
          Prod.ext heq.symm (eq_of_subset_of_card_le h₁.2 hu.le)⟩)
      · obtain ⟨e, he, heq⟩ := exists_eq_insert h₁.2 hu
        exact mem_union_right _ (mem_image.2 ⟨e, sdiff_subset_sdiff h₂.2 subset_rfl he,
          Prod.ext (eq_of_subset_of_card_le h₁.1 ha.le) heq.symm⟩)
    · omega

/-- The face with four vertices over one with three: one, or one for each neighbouring gap. -/
theorem exists_above (hn : 3 ≤ n) {T : Finset (Vertex n)} (hT : T ∈ joinFaces n)
    (hc : T.card = 3) :
    ∃ D : Finset (Finset (Vertex n)), D.card ≤ 2 ∧ (∀ r, T.toRight ⊆ {r} → D.card ≤ 1) ∧
      ∀ Q ∈ joinFaces n, Q.card = 4 → T ⊆ Q → Q.toRight ⊆ {j, j + 1} → Q ∈ D := by
  by_cases hr : ∃ r, T.toRight ⊆ {r}
  · obtain ⟨r, hr⟩ := hr
    refine ⟨{T ∪ slabFace j}, by simp, fun _ _ => by simp, fun Q hQ hQc hsub hk => ?_⟩
    exact mem_singleton.2 (eq_union_slabFace hn hT hc hsub hQ hQc hr hk)
  · obtain ⟨c, hl⟩ : ∃ c, T.toLeft = {c} := by
      refine card_eq_one.1 ?_
      obtain ⟨s, k, hL, hR⟩ := exists_subset_of_mem_joinFaces hT
      have := card_toLeft_add_card_toRight (u := T)
      have h1 : 2 ≤ T.toRight.card := by
        by_contra h
        refine hr ?_
        rcases Finset.eq_empty_or_nonempty T.toRight with h' | ⟨x, hx⟩
        · exact ⟨0, by simp [h']⟩
        · exact ⟨x, fun y hy => by simpa using card_le_one.1 (by omega) y hy x hx⟩
      have := (card_le_card hR).trans card_le_two
      have := (card_le_card hL).trans card_le_two
      omega
    exact ⟨{insert (.inl (c + 1)) T, insert (.inl (c - 1)) T}, card_le_two,
      fun r h => absurd ⟨r, h⟩ hr, fun Q hQ hQc hsub _ => by
        rcases eq_insert_neighbour hn hsub hQ hQc hc hl with h | h <;> simp [h]⟩

/-- Over the middle of a page triangle, or below the middle of a triangle in the boundary. -/
theorem exists_thirds_side (hn : 3 ≤ n) (hy : IsPair G y)
    (hxy : pairDims x = (1, 2) ∧ pairDims y = (1, 3) ∨
      pairDims x = (1, 3) ∧ pairDims y = (2, 3)) :
    ∃ D : Finset (Finset (Vertex n) × Finset (Vertex n)), D.card ≤ 2 ∧
      ∀ z, IsThird G j x y z → z ∈ D := by
  simp only [pairDims, Prod.mk.injEq] at hxy
  obtain ⟨D, hD, hD1, hDQ⟩ := exists_above (j := j) hn hy.2.1 (by omega)
  have hmid : ∀ z, ¬ IsSphereTriple G j x z y := fun z h => by
    have hs := h.dims
    simp only [pairDims, Prod.mk.injEq] at hs
    omega
  have habove : ∀ z, IsSphereTriple G j x y z → z ∈ D.image fun Q => (y.1, Q) := fun z h => by
    have hs := h.dims
    simp only [pairDims, Prod.mk.injEq] at hs
    have e : y.1 = z.1 := eq_of_subset_of_card_le h.lt₂.le.1 (by omega)
    rcases hs with hs | ⟨hk, hs⟩
    · omega
    · exact mem_image.2 ⟨z.2, hDQ _ h.pair₃.2.1 (by omega) h.lt₂.le.2 hk, Prod.ext e rfl⟩
  have hbelow : ∀ z, IsSphereTriple G j z x y →
      (∃ r, y.2.toRight ⊆ {r}) ∧ z = (∅, x.2) := fun z h => by
    have hs := h.dims
    simp only [pairDims, Prod.mk.injEq] at hs
    rcases hs with ⟨⟨k, -, hk⟩, hs⟩ | hs
    · have e : z.2 = x.2 := eq_of_subset_of_card_le h.lt₁.le.2 (by omega)
      exact ⟨⟨k, hk⟩, Prod.ext (card_eq_zero.1 (by omega)) e⟩
    · omega
  by_cases hr : ∃ r, y.2.toRight ⊆ {r}
  · obtain ⟨r, hr⟩ := hr
    refine ⟨insert (∅, x.2) (D.image fun Q => (y.1, Q)), ?_, fun z hz => ?_⟩
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (hD1 r hr)) 1)
    · rcases hz with h | h | h
      · exact mem_insert.2 (.inl (hbelow z h).2)
      · exact absurd h (hmid z)
      · exact mem_insert_of_mem (habove z h)
  · refine ⟨D.image fun Q => (y.1, Q), card_image_le.trans hD, fun z hz => ?_⟩
    rcases hz with h | h | h
    · exact absurd (hbelow z h).1 hr
    · exact absurd h (hmid z)
    · exact habove z h

/-- A page triangle over an edge of the join and one of its ends. -/
theorem exists_thirds_page (hn : 3 ≤ n) (hxd : pairDims x = (0, 2)) (hyd : pairDims y = (1, 2)) :
    ∃ D : Finset (Finset (Vertex n) × Finset (Vertex n)), D.card ≤ 2 ∧
      ∀ z, IsThird G j x y z → z ∈ D := by
  simp only [pairDims, Prod.mk.injEq] at hxd hyd
  have key : ∀ z, IsThird G j x y z → IsSphereTriple G j x y z ∧ z.1 = y.1 ∧ x.2 ⊆ z.2 ∧
      z.2.card = 3 ∧ ∃ k, (k = j ∨ k = j + 1) ∧ z.2.toRight ⊆ {k} := fun z hz => by
    rcases hz with h | h | h <;> have hs := h.dims <;>
      simp only [pairDims, Prod.mk.injEq] at hs
    · omega
    · omega
    · rcases hs with ⟨hk, hs⟩ | hs
      · exact ⟨h, (eq_of_subset_of_card_le h.lt₂.le.1 (by omega)).symm,
          h.lt₁.le.2.trans h.lt₂.le.2, by omega, hk⟩
      · omega
  by_cases hR : x.2.toRight = ∅
  · refine ⟨{(y.1, insert (.inr j) x.2), (y.1, insert (.inr (j + 1)) x.2)}, card_le_two,
      fun z hz => ?_⟩
    obtain ⟨h, h1, hsub, h3, k, hk, hk'⟩ := key z hz
    have hkz : z.2 = insert (.inr k) x.2 := by
      refine (eq_of_subset_of_card_le (insert_subset ?_ hsub) ?_).symm
      · exact mem_toRight.1 (toRight_eq_of_card_three h.pair₃.2.1 h3 hk' ▸ mem_singleton_self k)
      · rw [card_insert_of_notMem (fun hk => by simpa [hR] using mem_toRight.2 hk)]
        omega
    rcases hk with rfl | rfl <;> simp [Prod.ext_iff, h1, hkz]
  · obtain ⟨k', hk''⟩ := nonempty_iff_ne_empty.2 hR
    obtain ⟨w, hw, hwe⟩ := exists_pair_eq (mem_toRight.1 hk'') hxd.2 (subset_refl x.2)
    cases w with
    | inr d =>
      refine ⟨∅, by simp, fun z hz => ?_⟩
      obtain ⟨h, -, hsub, -, k, -, hk'⟩ := key z hz
      have e₁ : k' = k := by simpa using hk' (toRight_subset_toRight hsub hk'')
      have e₂ : d = k := by
        simpa using hk' (toRight_subset_toRight hsub (mem_toRight.2 (mem_of_mem_erase hw)))
      exact absurd (by rw [e₁, e₂]) (mem_erase.1 hw).1
    | inl d =>
      refine ⟨{(y.1, insert (.inl (d + 1)) x.2), (y.1, insert (.inl (d - 1)) x.2)},
        card_le_two, fun z hz => ?_⟩
      obtain ⟨h, h1, hsub, h3, k, -, hk'⟩ := key z hz
      obtain ⟨s, hs⟩ := eq_gap_insert_of_card_three h.pair₃.2.1 h3 hk'
      have hds : d ∈ ({s, s + 1} : Finset (Fin n)) := by
        simpa [hs] using hsub (mem_of_mem_erase hw)
      have hz2 : ∀ e : Fin n, (e = s ∨ e = s + 1) → e ≠ d →
          z.2 = insert (.inl e) x.2 := fun e he hed => by
        refine (eq_of_subset_of_card_le (insert_subset (by simp [hs, he]) hsub) ?_).symm
        rw [card_insert_of_notMem (by simp [hwe, hed]), h3, hxd.2]
      rcases eq_or_eq_of_mem_gap hds with rfl | rfl
      · simp [Prod.ext_iff, h1, hz2 _ (.inr rfl) (add_one_ne hn _)]
      · simp [Prod.ext_iff, h1, hz2 _ (.inl rfl) (sub_one_ne hn _)]

/-- An edge of a face at a vertex of it: one pair for each other vertex. -/
theorem exists_thirds_vertex (hx : IsPair G x) (hy : IsPair G y) (hxy : x < y)
    (h : pairDims x = (0, 3) ∧ pairDims y = (1, 3) ∨
      pairDims x = (1, 3) ∧ pairDims y = (1, 4)) :
    ∃ D : Finset (Finset (Vertex n) × Finset (Vertex n)), D.card ≤ 2 ∧
      ∀ z, IsThird G j x y z → z ∈ D := by
  simp only [pairDims, Prod.mk.injEq] at h
  obtain ⟨v, hv⟩ := card_eq_one.1 (show y.1.card = 1 by omega)
  have hvy : v ∈ y.1 := hv ▸ mem_singleton_self v
  refine ⟨(x.2.erase v).image fun w =>
    if ({v, w} : Finset (Vertex n)) ∈ arcFaces G then ({v, w}, y.2) else (x.1, {v, w}),
    ?_, fun z hz => ?_⟩
  · refine card_image_le.trans ?_
    have hvx : v ∈ x.2 := by
      rcases h with h | h
      · exact (eq_of_subset_of_card_le hxy.le.2 (by omega)).ge (hy.2.2.2 hvy)
      · exact hx.2.2.2 ((eq_of_subset_of_card_le hxy.le.1 (by omega)).ge hvy)
    rw [card_erase_of_mem hvx]
    omega
  · rcases hz with hz | hz | hz <;> have hs := hz.dims <;>
      simp only [pairDims, Prod.mk.injEq] at hs
    · obtain ⟨w, hw, hwe⟩ := exists_pair_eq (hz.cross hvy) (by omega) hz.lt₁.le.2
      refine mem_image.2 ⟨w, hw, ?_⟩
      rw [if_neg (hwe ▸ hz.pair₁.2.2.1)]
      exact Prod.ext (eq_of_subset_of_card_le hz.lt₁.le.1 (by omega)).symm hwe.symm
    · omega
    · obtain ⟨w, hw, hwe⟩ := exists_pair_eq (hz.lt₂.le.1 hvy) (by omega) hz.cross
      refine mem_image.2 ⟨w, hw, ?_⟩
      rw [if_pos (hwe ▸ hz.pair₃.1.resolve_left fun e => by simp [e] at hs)]
      have e : y.2 = z.2 := eq_of_subset_of_card_le hz.lt₂.le.2 (by omega)
      exact Prod.ext hwe.symm e

/-- **At most two triangles round a slab at an edge.** -/
theorem exists_thirds (hn : 3 ≤ n) (hx : IsPair G x) (hy : IsPair G y) (hxy : x < y) :
    ∃ D : Finset (Finset (Vertex n) × Finset (Vertex n)), D.card ≤ 2 ∧
      ∀ z, IsThird G j x y z → z ∈ D := by
  by_cases hT : ∃ z, IsThird G j x y z
  swap
  · exact ⟨∅, by simp, fun z hz => absurd ⟨z, hz⟩ hT⟩
  obtain ⟨z₀, hz₀⟩ := hT
  have cases8 : (pairDims y).1 + (pairDims y).2 = (pairDims x).1 + (pairDims x).2 + 2 ∨
      (pairDims x = (0, 2) ∧ pairDims y = (0, 3)) ∨ (pairDims x = (0, 2) ∧ pairDims y = (1, 2)) ∨
      (pairDims x = (0, 3) ∧ pairDims y = (1, 3) ∨ pairDims x = (1, 3) ∧ pairDims y = (1, 4)) ∨
      (pairDims x = (1, 2) ∧ pairDims y = (1, 3) ∨ pairDims x = (1, 3) ∧ pairDims y = (2, 3)) ∨
      (pairDims x = (1, 4) ∧ pairDims y = (2, 4)) ∨
      (pairDims x = (2, 3) ∧ pairDims y = (2, 4)) := by
    rcases hz₀ with h | h | h <;>
      rcases h.dims with ⟨-, ⟨hp, hq | hq, hr⟩ | ⟨hp, hq, hr⟩⟩ |
        ⟨-, ⟨hp, hq, hr⟩ | ⟨hp, hq | hq, hr⟩⟩ <;>
      simp [hp, hq, hr]
  rcases cases8 with h | h | h | h | h | h | h
  · exact exists_thirds_between h hxy.le
  · -- both on the barycentres
    simp only [pairDims, Prod.mk.injEq] at h
    refine ⟨x.2.image fun v => ({v}, y.2), card_image_le.trans h.1.2.le, fun z hz => ?_⟩
    rcases hz with hz | hz | hz <;> have hs := hz.dims <;>
      simp only [pairDims, Prod.mk.injEq] at hs
    · omega
    · omega
    · obtain ⟨v, hv⟩ := card_eq_one.1 (show z.1.card = 1 by omega)
      have e : y.2 = z.2 := eq_of_subset_of_card_le hz.lt₂.le.2 (by omega)
      exact mem_image.2 ⟨v, hz.cross (hv ▸ mem_singleton_self v), Prod.ext hv.symm e⟩
  · exact exists_thirds_page hn h.1 h.2
  · exact exists_thirds_vertex hx hy hxy h
  · exact exists_thirds_side hn hy h
  · -- between an arc and the greatest face
    simp only [pairDims, Prod.mk.injEq] at h
    refine ⟨(x.2 \ y.1).image fun w => (x.1, insert w y.1), ?_, fun z hz => ?_⟩
    · refine card_image_le.trans ?_
      rw [card_sdiff_of_subset]
      · omega
      · exact hy.2.2.2.trans (eq_of_subset_of_card_le hxy.le.2 (by omega)).ge
    · rcases hz with hz | hz | hz <;> have hs := hz.dims <;>
        simp only [pairDims, Prod.mk.injEq] at hs
      · have e : z.1 = x.1 := eq_of_subset_of_card_le hz.lt₁.le.1 (by omega)
        obtain ⟨w, hw, heq⟩ := exists_eq_insert hz.cross (by omega)
        obtain ⟨hw, hwy⟩ := mem_sdiff.1 hw
        exact mem_image.2 ⟨w, mem_sdiff.2 ⟨hz.lt₁.le.2 hw, hwy⟩,
          Prod.ext e.symm heq.symm⟩
      · omega
      · omega
  · -- from the arc down to one of its ends
    simp only [pairDims, Prod.mk.injEq] at h
    refine ⟨x.1.image fun v => ({v}, x.2), card_image_le.trans h.1.1.le, fun z hz => ?_⟩
    rcases hz with hz | hz | hz <;> have hs := hz.dims <;>
      simp only [pairDims, Prod.mk.injEq] at hs
    · obtain ⟨v, hv⟩ := card_eq_one.1 (show z.1.card = 1 by omega)
      have e : z.2 = x.2 := eq_of_subset_of_card_le hz.lt₁.le.2 (by omega)
      exact mem_image.2 ⟨v, hz.lt₁.le.1 (hv ▸ mem_singleton_self v), Prod.ext hv.symm e.symm⟩
    · omega
    · omega

end LowDimensionalTopology.GridJoin
