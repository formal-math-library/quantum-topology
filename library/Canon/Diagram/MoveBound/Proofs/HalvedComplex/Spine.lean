/-
The longitude of the standard rim of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Rim

/-!
# The longitude of the standard rim

Every pair of the longitude is a vertex of the exterior and lies below its neighbours at the
right, none of which is on the longitude: each edge crossed by the standard rim has one end on the
longitude and one off it.

## Main results

* `LowDimensionalTopology.GridJoin.IsSpine.not_isRightOf`: no vertex at the right is on the longitude.
* `LowDimensionalTopology.GridJoin.IsSpine.exists_vertex_gap`: the least vertex at the right in each gap.
* `LowDimensionalTopology.GridJoin.IsSpine.mem_rimEdges`: a neighbour at the right gives an edge crossed by
  the rim.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n}

/-- A grid diagram with a column has two. -/
theorem two_le (G : Grid.Diagram n) : 2 ≤ n := by
  by_contra h
  have : n = 1 := by have := Nat.pos_of_neZero n; omega
  subst this
  exact G.O_ne_X 0 (Subsingleton.elim _ _)

/-- The residue of the row of a level. -/
theorem cast_rowOfLevel (l : ℤ) : (((rowOfLevel l : Fin n).val : ℕ) : ZMod n) = (l : ZMod n) := by
  have h₀ : (0 : ℤ) < n := Int.natCast_pos.2 (Nat.pos_of_neZero n)
  rw [← Int.cast_natCast, rowOfLevel, Int.toNat_of_nonneg (Int.emod_nonneg l h₀.ne'),
    ZMod.intCast_mod]

/-- Two levels have one row when they agree modulo the size. -/
theorem rowOfLevel_eq_iff {a b : ℤ} :
    (rowOfLevel a : Fin n) = rowOfLevel b ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [← cast_rowOfLevel (n := n) a, ← cast_rowOfLevel (n := n) b]
  exact ⟨fun e => by rw [e], fun h => Matching.Rim.natCast_val_injective h⟩

/-- Start and stop of a column are the rows of its decorations. -/
theorem rows_rim (h : R.IsRimOf G) (s : Fin n) :
    (rowOfLevel (R.lo s) = G.O s ∧ rowOfLevel (R.hi s) = G.X s) ∨
      (rowOfLevel (R.lo s) = G.X s ∧ rowOfLevel (R.hi s) = G.O s) := by
  have key : ∀ {l : ℤ} {r : Fin n}, (l : ZMod n) = ((r.val : ℕ) : ZMod n) → rowOfLevel l = r :=
    fun {l r} e => Matching.Rim.natCast_val_injective ((cast_rowOfLevel l).trans e)
  exact (h.rows s).imp (And.imp key key) (And.imp key key)

/-- The two columns of a gap differ. -/
theorem gap_ne (G : Grid.Diagram n) (h : Fin n) : h ≠ h + 1 := by
  have := two_le G
  intro e
  have : (1 : Fin n) = 0 := by simpa using e.symm
  rw [Fin.ext_iff, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The start of an interval of gaps is in it. -/
theorem self_mem_arcGaps {a b : Fin n} (h : a ≠ b) : a ∈ arcGaps a b := by
  have h0 : b - a ≠ 0 := sub_ne_zero.2 h.symm
  simp only [arcGaps, mem_filter, mem_univ, true_and, sub_self, Fin.val_zero]
  exact Nat.pos_of_ne_zero fun e => h0 (Fin.ext (by simpa using e))

/-- The gap before the end of an interval of gaps is in it. -/
theorem sub_one_mem_arcGaps (G : Grid.Diagram n) {a b : Fin n} (h : a ≠ b) :
    b - 1 ∈ arcGaps a b := by
  have h0 : b - a ≠ 0 := sub_ne_zero.2 h.symm
  simp only [arcGaps, mem_filter, mem_univ, true_and, sub_right_comm b 1 a]
  have := two_le G
  have hp : 0 < (b - a).val := Nat.pos_of_ne_zero fun e => h0 (Fin.ext (by simpa using e))
  rw [Fin.val_sub_one_of_ne_zero h0]
  omega

/-- A column between two gaps of an interval is no end of it. -/
theorem ne_of_inner (G : Grid.Diagram n) {a b c : Fin n} (hc : c ∈ arcGaps a b)
    (hc' : c - 1 ∈ arcGaps a b) : c ≠ a ∧ c ≠ b := by
  have := two_le G
  simp only [arcGaps, mem_filter, mem_univ, true_and] at hc hc'
  refine ⟨?_, fun e => hc.ne (by rw [e])⟩
  rintro rfl
  have h1 : ((0 : Fin n) - 1).val = n - 1 := by
    rw [Fin.val_sub, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < n by omega),
      add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [sub_right_comm c 1 c, sub_self, h1] at hc'
  have := (b - c).isLt
  omega

/-- Rows of a slab are in it. -/
theorem rows_mem_slabFace (k : Fin n) :
    (.inr k : Vertex n) ∈ slabFace k ∧ (.inr (k + 1) : Vertex n) ∈ slabFace k := by
  simp [slabFace]

/-- The columns of a gap are in it. -/
theorem inl_mem_gapFace {h c : Fin n} : (.inl c : Vertex n) ∈ gapFace h ↔ c = h ∨ c = h + 1 := by
  simp [gapFace]

/-- A slab has no column. -/
theorem inl_notMem_slabFace {k c : Fin n} : (.inl c : Vertex n) ∉ slabFace k := by
  simp [slabFace]

/-- A gap with more is no face of an arc, nor are two rows with more. -/
theorem notMem_arcFaces_of_two (G : Grid.Diagram n) {σ : Finset (Vertex n)} {h : Fin n}
    (hσ : gapFace h ⊆ σ ∨ slabFace h ⊆ σ) : σ ∉ arcFaces G := by
  intro hL
  obtain ⟨-, s, r, -, hs⟩ := mem_arcFaces.1 hL
  rcases hσ with hσ | hσ
  · have h₁ : h = s := by simpa using hs (hσ (inl_mem_gapFace.2 (.inl rfl)))
    have h₂ : h + 1 = s := by simpa using hs (hσ (inl_mem_gapFace.2 (.inr rfl)))
    exact gap_ne G h (h₁.trans h₂.symm)
  · have h₁ : h = r := by simpa using hs (hσ (rows_mem_slabFace h).1)
    have h₂ : h + 1 = r := by simpa using hs (hσ (rows_mem_slabFace h).2)
    exact gap_ne G h (h₁.trans h₂.symm)

/-- What the pairs of the longitude satisfy. -/
theorem IsSpine.spec (hR : R.IsRimOf G) {p : Finset (Vertex n) × Finset (Vertex n)}
    {C : Finset (Fin n)} (h : IsSpine G R p C) :
    p.1 ∈ arcFaces G ∧ p.1 ⊆ p.2 ∧ p.2 ∉ arcFaces G ∧
      (∀ c d : Fin n, .inl c ∈ p.2 → .inl d ∈ p.2 → c = d) ∧
      ∀ g ∈ C, ∃ k, p.2 ⊆ gapFace g ∪ slabFace k := by
  have hside : ∀ s : Fin n, (.inl s : Vertex n) ∈ gapFace (sideGap G R s) := fun s => by
    unfold sideGap
    split_ifs <;> simp [inl_mem_gapFace]
  have hone : ∀ s k : Fin n, ∀ c d : Fin n, (.inl c : Vertex n) ∈ insert (.inl s) (slabFace k) →
      .inl d ∈ insert (.inl s : Vertex n) (slabFace k) → c = d := fun s k c d hc hd => by
    simp [inl_notMem_slabFace] at hc hd
    rw [hc, hd]
  have hle : ∀ s k : Fin n,
      ∀ g ∈ ({sideGap G R s} : Finset (Fin n)), ∃ j,
        insert (.inl s : Vertex n) (slabFace k) ⊆ gapFace g ∪ slabFace j := fun s k g hg => by
    refine ⟨k, insert_subset ?_ subset_union_right⟩
    rw [mem_singleton.1 hg]
    exact subset_union_left (hside s)
  have harc : ∀ (s r : Fin n), r = G.O s ∨ r = G.X s →
      ({.inl s, .inr r} : Finset (Vertex n)) ∈ arcFaces G := fun s r hr =>
    mem_arcFaces.2 ⟨insert_nonempty _ _, s, r, hr, subset_rfl⟩
  have hlast : ∀ l : ℤ, (.inr (rowOfLevel l) : Vertex n) ∈ slabFace (rowOfLevel (l - 1)) :=
    fun l => by
      have h := (rows_mem_slabFace (rowOfLevel (l - 1) : Fin n)).2
      rwa [← rowOfLevel_add_one, sub_add_cancel] at h
  have hlo : ∀ s, rowOfLevel (R.lo s) = G.O s ∨ rowOfLevel (R.lo s) = G.X s := fun s =>
    (rows_rim hR s).imp And.left And.left
  have hhi : ∀ s, rowOfLevel (R.hi s) = G.O s ∨ rowOfLevel (R.hi s) = G.X s := fun s =>
    (rows_rim hR s).symm.imp And.right And.right
  cases h with
  | page s l h₁ h₂ =>
    refine ⟨singleton_mem_arcFaces G _, by simp, fun hL => ?_, fun c d hc hd => ?_, fun g hg => ?_⟩
    · obtain ⟨-, t, r, hr, hsub⟩ := mem_arcFaces.1 hL
      have ht : s = t := by simpa using hsub (mem_insert_self _ _)
      have hl : rowOfLevel l = r := by simpa using hsub (mem_insert_of_mem (mem_singleton_self _))
      subst ht hl
      have hlt := hR.hi_lt s
      have key : ∀ b : ℤ, b = R.lo s ∨ b = R.hi s → rowOfLevel b ≠ (rowOfLevel l : Fin n) := by
        intro b hb e
        obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b l n).1 (rowOfLevel_eq_iff.1 e)
        rcases hb with rfl | rfl
        · rcases le_or_gt j 0 with hj' | hj' <;> nlinarith
        · rcases le_or_gt 0 j with hj' | hj' <;> nlinarith
      rcases rows_rim hR s with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hr with hr | hr
      exacts [key _ (.inl rfl) (e₁.trans hr.symm), key _ (.inr rfl) (e₂.trans hr.symm),
        key _ (.inr rfl) (e₂.trans hr.symm), key _ (.inl rfl) (e₁.trans hr.symm)]
    · simp at hc hd
      rw [hc, hd]
    · refine ⟨rowOfLevel l, insert_subset ?_ (singleton_subset_iff.2 ?_)⟩
      · rw [mem_singleton.1 hg]
        exact subset_union_left (hside s)
      · exact subset_union_right (rows_mem_slabFace _).1
  | slab s l h₁ h₂ =>
    exact ⟨singleton_mem_arcFaces G _, by simp, notMem_arcFaces_of_two G
      (.inr (subset_insert _ _)), hone _ _, hle _ _⟩
  | startArc s =>
    exact ⟨harc _ _ (hlo s), insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.2 (mem_insert_of_mem (rows_mem_slabFace _).1)),
      notMem_arcFaces_of_two G (.inr (subset_insert _ _)), hone _ _, hle _ _⟩
  | startRow s =>
    exact ⟨singleton_mem_arcFaces G _,
      singleton_subset_iff.2
        (mem_insert_of_mem (rows_mem_slabFace (rowOfLevel (R.lo s) : Fin n)).1),
      notMem_arcFaces_of_two G (.inr (subset_insert _ _)), hone _ _, hle _ _⟩
  | stopArc s =>
    refine ⟨harc _ _ (hhi s), insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.2 (mem_insert_of_mem ?_)),
      notMem_arcFaces_of_two G (.inr (subset_insert _ _)), hone _ _, hle _ _⟩
    exact hlast _
  | stopRow s =>
    refine ⟨singleton_mem_arcFaces G _, singleton_subset_iff.2 (mem_insert_of_mem ?_),
      notMem_arcFaces_of_two G (.inr (subset_insert _ _)), hone _ _, hle _ _⟩
    exact hlast _
  | startMiddle s hs =>
    exact ⟨singleton_mem_arcFaces G _, singleton_subset_iff.2 (rows_mem_slabFace _).1,
      notMem_arcFaces_of_two G (.inr subset_rfl),
      fun c d hc => absurd hc inl_notMem_slabFace, fun g _ => ⟨_, subset_union_right⟩⟩
  | stopMiddle s hs =>
    refine ⟨singleton_mem_arcFaces G _, singleton_subset_iff.2 ?_,
      notMem_arcFaces_of_two G (.inr subset_rfl),
      fun c d hc => absurd hc inl_notMem_slabFace, fun g _ => ⟨_, subset_union_right⟩⟩
    exact hlast _

/-- A pair of the longitude comes before every neighbour with gaps at its right. -/
theorem IsSpine.le_of_isInGaps (hR : R.IsRimOf G) {p q : Finset (Vertex n) × Finset (Vertex n)}
    {C : Finset (Fin n)} (h : IsSpine G R p C) (hg : IsInGaps C q.2) (hle : p ≤ q ∨ q ≤ p) :
    p ≤ q := by
  refine hle.resolve_right fun hq => ?_
  have hsub : q.2 ⊆ p.2 := hq.2
  rcases hg with ⟨g, -, e⟩ | ⟨c, hc, hc', e⟩
  · refine gap_ne G g ((h.spec hR).2.2.2.1 g (g + 1) (hsub (mem_toLeft.1 ?_))
      (hsub (mem_toLeft.1 ?_))) <;> rw [e] <;> simp
  · have hmem : (.inl c : Vertex n) ∈ p.2 := hsub (mem_toLeft.1 (e ▸ mem_singleton_self c))
    cases h with
    | startMiddle s hs => exact inl_notMem_slabFace hmem
    | stopMiddle s hs => exact inl_notMem_slabFace hmem
    | _ =>
      simp only [mem_singleton] at hc hc'
      exact gap_ne G (c - 1) (by rw [sub_add_cancel, hc', hc])

/-- No neighbour at the right of the longitude is on it. -/
theorem IsSpine.not_isInGaps (hR : R.IsRimOf G) {p q : Finset (Vertex n) × Finset (Vertex n)}
    {C C' : Finset (Fin n)} (h : IsSpine G R p C) (h' : IsSpine G R q C')
    (hle : p ≤ q ∨ q ≤ p) (hsub : q.1 ⊆ p.2) : ¬IsInGaps C q.2 := by
  intro hg
  have hpq := h.le_of_isInGaps hR hg hle
  rcases hg with ⟨g, -, e⟩ | ⟨c, hc, hc', e⟩
  · refine gap_ne G g ((h'.spec hR).2.2.2.1 g (g + 1) (mem_toLeft.1 ?_) (mem_toLeft.1 ?_)) <;>
      rw [e] <;> simp
  · have hmem : (.inl c : Vertex n) ∈ q.2 := mem_toLeft.1 (e ▸ mem_singleton_self c)
    -- the neighbour is an end of an arc at the row of the middle
    have hend : ∀ {r : Fin n} {k : Fin n}, p = ({.inr r}, slabFace k) →
        (r = rowOfLevel (R.lo c) ∨ r = rowOfLevel (R.hi c)) := by
      intro r k hp
      subst hp
      have hr : (.inr r : Vertex n) ∈ q.1 := hpq.1 (mem_singleton_self _)
      cases h' with
      | page s l h₁ h₂ => simp at hr
      | slab s l h₁ h₂ => simp at hr
      | startArc s => exact absurd (hsub (mem_insert_self _ _)) inl_notMem_slabFace
      | stopArc s => exact absurd (hsub (mem_insert_self _ _)) inl_notMem_slabFace
      | startRow s =>
        obtain rfl : c = s := by simpa [inl_notMem_slabFace] using hmem
        exact .inl (by simpa using hr)
      | stopRow s =>
        obtain rfl : c = s := by simpa [inl_notMem_slabFace] using hmem
        exact .inr (by simpa using hr)
      | startMiddle s hs => exact absurd hmem inl_notMem_slabFace
      | stopMiddle s hs => exact absurd hmem inl_notMem_slabFace
    cases h with
    | startMiddle s hs =>
      obtain ⟨n₁, n₂⟩ := ne_of_inner G hc hc'
      rcases hend rfl with e | e <;> rw [rowOfLevel_eq_iff] at e
      exacts [(R.eq_or_eq_of_lo s c e.symm).elim n₁ n₂, R.lo_ne_hi _ _ e]
    | stopMiddle s hs =>
      obtain ⟨n₁, n₂⟩ := ne_of_inner G hc hc'
      rcases hend rfl with e | e <;> rw [rowOfLevel_eq_iff] at e
      exacts [R.lo_ne_hi _ _ e.symm, (R.eq_or_eq_of_hi s c e.symm).elim n₁ n₂]
    | _ =>
      simp only [mem_singleton] at hc hc'
      exact gap_ne G (c - 1) (by rw [sub_add_cancel, hc', hc])

/-- Two vertices joined by an edge. -/
theorem le_or_le_of_face {v w : Fin (exterior G).numVertices}
    (h : ({v, w} : Finset _) ∈ (exterior G).complex.faces) :
    (vertexPair G v ≤ vertexPair G w ∨ vertexPair G w ≤ vertexPair G v) ∧
      (vertexPair G v).1 ⊆ (vertexPair G w).2 ∧ (vertexPair G w).1 ⊆ (vertexPair G v).2 := by
  obtain ⟨-, hchain, hsub⟩ := h
  exact ⟨hchain.total ⟨v, mem_insert_self v {w}, rfl⟩
    ⟨w, mem_insert_of_mem (mem_singleton_self w), rfl⟩,
    hsub v (mem_insert_self v {w}) w (mem_insert_of_mem (mem_singleton_self w)),
    hsub w (mem_insert_of_mem (mem_singleton_self w)) v (mem_insert_self v {w})⟩

/-- The left end of an edge crossed by the rim is not at the right of the longitude. -/
theorem IsSpine.not_isRightOf (hR : R.IsRimOf G) {v w : Fin (exterior G).numVertices}
    {C : Finset (Fin n)} (hv : IsSpine G R (vertexPair G v) C) : ¬IsRightOf G R w v := by
  rintro ⟨hf, -, C', hw, hg⟩
  obtain ⟨hle, -, hsub⟩ := le_or_le_of_face hf
  exact hw.not_isInGaps hR hv hle hsub hg

/-- Every pair of the longitude is a vertex. -/
theorem IsSpine.exists_vertex (hR : R.IsRimOf G) {p : Finset (Vertex n) × Finset (Vertex n)}
    {C : Finset (Fin n)} (h : IsSpine G R p C) : ∃ v, vertexPair G v = p := by
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := h.spec hR
  have hC : C.Nonempty := by
    cases h with
    | startMiddle s hs => exact ⟨s, self_mem_arcGaps (R.loMate_ne s).symm⟩
    | stopMiddle s hs => exact ⟨s, self_mem_arcGaps (R.hiMate_ne s).symm⟩
    | _ => exact singleton_nonempty _
  obtain ⟨g, hg⟩ := hC
  obtain ⟨k, hk⟩ := h₅ g hg
  exact exists_halvedPair_eq (.inr h₁)
    (mem_joinFaces.2 ⟨(mem_arcFaces.1 h₁).1.mono h₂, g, k, hk⟩) h₃ h₂

/-- The least vertex at the right of a pair of the longitude in a gap there. -/
theorem IsSpine.exists_vertex_gap (hR : R.IsRimOf G) {p : Finset (Vertex n) × Finset (Vertex n)}
    {C : Finset (Fin n)} (h : IsSpine G R p C) {g : Fin n} (hg : g ∈ C) :
    (∃ v, vertexPair G v = (p.1, gapFace g ∪ p.2)) ∧ (gapFace g ∪ p.2).toLeft = {g, g + 1} := by
  obtain ⟨h₁, h₂, -, -, h₅⟩ := h.spec hR
  obtain ⟨k, hk⟩ := h₅ g hg
  refine ⟨exists_halvedPair_eq (.inr h₁) (mem_joinFaces.2 ⟨?_, g, k, ?_⟩)
    (notMem_arcFaces_of_two G (.inl subset_union_left)) (h₂.trans subset_union_right), ?_⟩
  · exact ((mem_arcFaces.1 h₁).1.mono h₂).mono subset_union_right
  · exact union_subset subset_union_left hk
  · ext c
    simp only [mem_toLeft, mem_union, inl_mem_gapFace, mem_insert, mem_singleton]
    refine ⟨fun hc => hc.elim id fun hc => ?_, .inl⟩
    rcases mem_union.1 (hk hc) with e | e
    exacts [inl_mem_gapFace.1 e, absurd e inl_notMem_slabFace]

/-- A pair of the longitude and a later neighbour at its right span an edge crossed by the rim. -/
theorem IsSpine.mem_rimEdges (hR : R.IsRimOf G) {v w : Fin (exterior G).numVertices}
    {C : Finset (Fin n)} (hv : IsSpine G R (vertexPair G v) C)
    (hle : vertexPair G v ≤ vertexPair G w) (hsub : (vertexPair G w).1 ⊆ (vertexPair G v).2)
    (hg : IsInGaps C (vertexPair G w).2) :
    ({v, w} : Finset _) ∈ rimEdges G R ∧ v ≠ w ∧ (vertexPair G w).1.Nonempty := by
  classical
  have hne : v ≠ w := fun e => by
    subst e
    exact hv.not_isInGaps hR hv (.inl le_rfl) hsub hg
  have hwne : (vertexPair G w).1.Nonempty := (mem_arcFaces.1 (hv.spec hR).1).1.mono hle.1
  refine ⟨GridJoin.mem_rimEdges.2 ⟨v, w, rfl, hne, ?_, hwne, C, hv, hg⟩, hne, hwne⟩
  simpa using mem_faces_of_le le_rfl hle hsub

end LowDimensionalTopology.GridJoin
