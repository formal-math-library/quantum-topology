/-
Walks through the band at the right of the longitude of a rim.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Linking
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Spine

/-!
# Walks in the band of the standard rim

A walk goes from an edge crossed by the standard rim to the next through a boundary triangle.  It
collects the linking cocycle and the station cochain along its ends on the longitude.  Two pairs of
the longitude, one after the other, are joined through the least vertices at their right in a
common gap, and along the middle of an arc a walk turns from gap to gap with both values zero.

## Main definitions

* `LowDimensionalTopology.GridJoin.BandWalk`: walks in the band with their two values.
* `LowDimensionalTopology.GridJoin.gapEdge`: the edge from a pair to the least vertex at its right in a gap.

## Main results

* `LowDimensionalTopology.GridJoin.BandWalk.symm`, `bandWalk_move`, `bandWalk_arc`.
* `LowDimensionalTopology.GridJoin.BandWalk.exists_seq`: a walk as two sequences.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n} {c : Fin n}

/-- A walk in the band at the right of the longitude, with the linking cocycle and the station
cochain collected along the left ends. -/
inductive BandWalk (G : Grid.Diagram n) (R : Matching.Rim n) (c : Fin n) :
    Fin (exterior G).numVertices × Fin (exterior G).numVertices →
      Fin (exterior G).numVertices × Fin (exterior G).numVertices → ℤ → ℤ → Prop
  | refl (a : Fin (exterior G).numVertices × Fin (exterior G).numVertices) : BandWalk G R c a a 0 0
  | tail {a b b' : Fin (exterior G).numVertices × Fin (exterior G).numVertices} {x y : ℤ}
      (h : BandWalk G R c a b x y) (hb : ({b.1, b.2} : Finset _) ∈ rimEdges G R)
      (hb' : ({b'.1, b'.2} : Finset _) ∈ rimEdges G R)
      (hF : ({b.1, b.2, b'.1, b'.2} : Finset _) ∈ (exterior G).complex.faces) :
      BandWalk G R c a b' (x + linkValue G b.1 b'.1) (y + stationValue G c b.1 b'.1)

/-- One step is a walk. -/
theorem BandWalk.single {b b' : Fin (exterior G).numVertices × Fin (exterior G).numVertices}
    (hb : ({b.1, b.2} : Finset _) ∈ rimEdges G R) (hb' : ({b'.1, b'.2} : Finset _) ∈ rimEdges G R)
    (hF : ({b.1, b.2, b'.1, b'.2} : Finset _) ∈ (exterior G).complex.faces) :
    BandWalk G R c b b' (linkValue G b.1 b'.1) (stationValue G c b.1 b'.1) := by
  simpa using (BandWalk.refl b).tail hb hb' hF

/-- Walks compose. -/
theorem BandWalk.trans {a b d : Fin (exterior G).numVertices × Fin (exterior G).numVertices}
    {x y x' y' : ℤ} (h : BandWalk G R c a b x y) (h' : BandWalk G R c b d x' y') :
    BandWalk G R c a d (x + x') (y + y') := by
  induction h' with
  | refl => simpa using h
  | tail _ hb hb' hF ih => simpa [add_assoc] using ih.tail hb hb' hF

/-- The station cochain is antisymmetric. -/
theorem stationValue_swap (v w : Fin (exterior G).numVertices) :
    stationValue G c w v = -stationValue G c v w := by
  simp [stationValue]

/-- The station cochain vanishes between alike first members. -/
theorem stationValue_of_eq {v w : Fin (exterior G).numVertices}
    (h : (vertexPair G v).1 = (vertexPair G w).1) : stationValue G c v w = 0 := by
  simp [stationValue, h]

/-- Walks turn back. -/
theorem BandWalk.symm (hn : 3 ≤ n)
    {a b : Fin (exterior G).numVertices × Fin (exterior G).numVertices} {x y : ℤ}
    (h : BandWalk G R c a b x y) : BandWalk G R c b a (-x) (-y) := by
  induction h with
  | refl => simpa using BandWalk.refl a
  | @tail b b' x y _ hb hb' hF ih =>
    have hF' : ({b'.1, b'.2, b.1, b.2} : Finset _) ∈ (exterior G).complex.faces := by
      convert hF using 1
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    have hl := linkValue_add hn hF (a := b.1) (b := b'.1) (c := b.1) (by simp) (by simp) (by simp)
    rw [linkValue_self] at hl
    convert (BandWalk.single hb' hb hF').trans ih using 1
    · omega
    · rw [stationValue_swap b.1 b'.1]
      ring

/-- A walk as two sequences of vertices. -/
theorem BandWalk.exists_seq {a b : Fin (exterior G).numVertices × Fin (exterior G).numVertices}
    {x y : ℤ} (h : BandWalk G R c a b x y) :
    ∃ N : ℕ, ∃ v w : ℕ → Fin (exterior G).numVertices, (v 0, w 0) = a ∧ (v N, w N) = b ∧
      (∀ i < N, ({v i, w i} : Finset _) ∈ rimEdges G R ∧
        ({v (i + 1), w (i + 1)} : Finset _) ∈ rimEdges G R ∧
        ({v i, w i, v (i + 1), w (i + 1)} : Finset _) ∈ (exterior G).complex.faces) ∧
      ∑ i ∈ range N, linkValue G (v i) (v (i + 1)) = x ∧
      ∑ i ∈ range N, stationValue G c (v i) (v (i + 1)) = y := by
  induction h with
  | refl => exact ⟨0, fun _ => a.1, fun _ => a.2, rfl, rfl, by simp, by simp, by simp⟩
  | @tail b b' x y _ hb hb' hF ih =>
    obtain ⟨N, v, w, h₀, hN, hstep, hx, hy⟩ := ih
    have e₁ : v N = b.1 := congrArg Prod.fst hN
    have e₂ : w N = b.2 := congrArg Prod.snd hN
    rw [← e₁, ← e₂] at hb hF
    rw [← e₁]
    let v' : ℕ → Fin (exterior G).numVertices := fun i => if i ≤ N then v i else b'.1
    let w' : ℕ → Fin (exterior G).numVertices := fun i => if i ≤ N then w i else b'.2
    have hlow : ∀ i ≤ N, v' i = v i ∧ w' i = w i := fun i hi =>
      ⟨if_pos hi, if_pos hi⟩
    have htop : v' (N + 1) = b'.1 ∧ w' (N + 1) = b'.2 :=
      ⟨if_neg (by omega), if_neg (by omega)⟩
    refine ⟨N + 1, v', w', ?_, ?_, fun i hi => ?_, ?_, ?_⟩
    · rw [(hlow 0 (Nat.zero_le _)).1, (hlow 0 (Nat.zero_le _)).2, h₀]
    · rw [htop.1, htop.2]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [(hlow i hi.le).1, (hlow i hi.le).2, (hlow _ hi).1, (hlow _ hi).2]
        exact hstep i hi
      · rw [(hlow i le_rfl).1, (hlow i le_rfl).2, htop.1, htop.2]
        exact ⟨hb, hb', hF⟩
    · rw [sum_range_succ, (hlow N le_rfl).1, htop.1, ← hx]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [(hlow i (mem_range.1 hi).le).1, (hlow _ (mem_range.1 hi)).1]
    · rw [sum_range_succ, (hlow N le_rfl).1, htop.1, ← hy]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [(hlow i (mem_range.1 hi).le).1, (hlow _ (mem_range.1 hi)).1]

/-- Both ends of an edge crossed by the rim are on the boundary. -/
theorem nonempty_of_mem_rimEdges (hR : R.IsRimOf G)
    {v w : Fin (exterior G).numVertices} (h : ({v, w} : Finset _) ∈ rimEdges G R) :
    (vertexPair G v).1.Nonempty ∧ (vertexPair G w).1.Nonempty := by
  obtain ⟨a, b, hab, -, -, hb, C, ha, -⟩ := mem_rimEdges.1 h
  have key : ∀ z ∈ ({v, w} : Finset _), (vertexPair G z).1.Nonempty := fun z hz => by
    rw [hab, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [(mem_arcFaces.1 (ha.spec hR).1).1, hb]
  exact ⟨key v (by simp), key w (by simp)⟩

variable [Nonempty (Fin (exterior G).numVertices)]

/-- The vertex with a pair. -/
noncomputable def pairVertex (G : Grid.Diagram n) [Nonempty (Fin (exterior G).numVertices)]
    (p : Finset (Vertex n) × Finset (Vertex n)) : Fin (exterior G).numVertices :=
  Function.invFun (vertexPair G) p

/-- The edge from a pair to the least vertex at its right in a gap. -/
noncomputable def gapEdge (G : Grid.Diagram n) [Nonempty (Fin (exterior G).numVertices)]
    (p : Finset (Vertex n) × Finset (Vertex n)) (g : Fin n) :
    Fin (exterior G).numVertices × Fin (exterior G).numVertices :=
  (pairVertex G p, pairVertex G (p.1, gapFace g ∪ p.2))

/-- The pair of the vertex of a pair of the longitude. -/
theorem IsSpine.vertexPair_pairVertex (hR : R.IsRimOf G)
    {p : Finset (Vertex n) × Finset (Vertex n)} {C : Finset (Fin n)} (h : IsSpine G R p C) :
    vertexPair G (pairVertex G p) = p :=
  Function.invFun_eq (h.exists_vertex hR)

/-- The edge from a pair of the longitude to a gap at its right is crossed by the rim. -/
theorem IsSpine.gapEdge_spec (hR : R.IsRimOf G) {p : Finset (Vertex n) × Finset (Vertex n)}
    {C : Finset (Fin n)} (h : IsSpine G R p C) {g : Fin n} (hg : g ∈ C) :
    vertexPair G (gapEdge G p g).2 = (p.1, gapFace g ∪ p.2) ∧
      IsInGaps C (gapFace g ∪ p.2) ∧
      ({(gapEdge G p g).1, (gapEdge G p g).2} : Finset _) ∈ rimEdges G R := by
  obtain ⟨hv, hgap⟩ := h.exists_vertex_gap hR hg
  have h₁ := h.vertexPair_pairVertex hR
  have h₂ : vertexPair G (gapEdge G p g).2 = (p.1, gapFace g ∪ p.2) := Function.invFun_eq hv
  refine ⟨h₂, .inl ⟨g, hg, hgap⟩, (IsSpine.mem_rimEdges hR (h₁.symm ▸ h) ?_ ?_ ?_).1⟩
  · rw [show (gapEdge G p g).1 = pairVertex G p from rfl, h₁, h₂]
    exact ⟨subset_rfl, subset_union_right⟩
  · rw [show (gapEdge G p g).1 = pairVertex G p from rfl, h₁, h₂]
    exact (h.spec hR).2.1
  · rw [h₂]
    exact .inl ⟨g, hg, hgap⟩

/-- Two pairs of the longitude, one after the other, are joined in a common gap. -/
theorem bandWalk_move (hR : R.IsRimOf G) {p p' : Finset (Vertex n) × Finset (Vertex n)}
    {C C' : Finset (Fin n)} (hp : IsSpine G R p C) (hp' : IsSpine G R p' C') (hle : p ≤ p')
    (hsub : p'.1 ⊆ p.2) {g : Fin n} (hg : g ∈ C) (hg' : g ∈ C') :
    BandWalk G R c (gapEdge G p g) (gapEdge G p' g)
      (linkValue G (pairVertex G p) (pairVertex G p'))
      (stationValue G c (pairVertex G p) (pairVertex G p')) := by
  have hv := hp.vertexPair_pairVertex hR
  have hv' := hp'.vertexPair_pairVertex hR
  obtain ⟨hb, -, he⟩ := hp.gapEdge_spec hR hg
  obtain ⟨hb', -, he'⟩ := hp'.gapEdge_spec hR hg'
  set v := pairVertex G p
  set v' := pairVertex G p'
  set b := (gapEdge G p g).2
  set b' := (gapEdge G p' g).2
  have hmid : ({v, b'} : Finset _) ∈ rimEdges G R := by
    refine (IsSpine.mem_rimEdges hR (hv.symm ▸ hp) ?_ ?_ ?_).1 <;> rw [hb']
    · rw [hv]
      exact hle.trans ⟨subset_rfl, subset_union_right⟩
    · rw [hv]
      exact hsub
    · exact .inl ⟨g, hg, (hp'.exists_vertex_gap hR hg').2⟩
  have h₁ : ({v, b, v, b'} : Finset _) ∈ (exterior G).complex.faces := by
    convert mem_faces_of_le (a := v) (b := b) (c := b')
      (by rw [hv, hb]; exact ⟨subset_rfl, subset_union_right⟩)
      (by rw [hb, hb']; exact ⟨hle.1, union_subset_union subset_rfl hle.2⟩)
      (by rw [hv, hb']; exact hsub) using 1
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  have h₂ : ({v, b', v', b'} : Finset _) ∈ (exterior G).complex.faces := by
    convert mem_faces_of_le (a := v) (b := v') (c := b') (by rwa [hv, hv'])
      (by rw [hv', hb']; exact ⟨subset_rfl, subset_union_right⟩)
      (by rw [hv, hb']; exact hsub) using 1
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  have := (BandWalk.single (c := c) (b := (v, b)) (b' := (v, b')) he hmid h₁).trans
    (BandWalk.single (b' := (v', b')) hmid he' h₂)
  show BandWalk G R c (v, b) (v', b') _ _
  simpa [linkValue_self, stationValue_of_eq] using this

/-- Along the middle of an arc a walk turns from its first gap to every other one. -/
theorem bandWalk_fan (hn : 3 ≤ n) (hR : R.IsRimOf G) {r k a b : Fin n}
    (hp : IsSpine G R ({.inr r}, slabFace k) (arcGaps a b)) {g : Fin n} (hg : g ∈ arcGaps a b) :
    BandWalk G R c (gapEdge G ({.inr r}, slabFace k) a) (gapEdge G ({.inr r}, slabFace k) g)
      0 0 := by
  suffices h : ∀ i : ℕ, ∀ g ∈ arcGaps a b, (g - a).val = i →
      BandWalk G R c (gapEdge G ({.inr r}, slabFace k) a) (gapEdge G ({.inr r}, slabFace k) g)
        0 0 from h _ g hg rfl
  intro i
  induction i with
  | zero =>
    intro g _ e
    rw [sub_eq_zero.1 (Fin.ext (by simpa using e) : g - a = 0)]
    exact .refl _
  | succ i ih =>
    intro d hg e
    have h0 : d - a ≠ 0 := fun h => by simp [h] at e
    have he : (d - 1 - a).val = i := by
      rw [sub_right_comm, Fin.val_sub_one_of_ne_zero h0]
      omega
    have hd : d - 1 ∈ arcGaps a b := by
      simp only [arcGaps, mem_filter, mem_univ, true_and] at hg ⊢
      omega
    -- the vertex at the column between the two gaps
    obtain ⟨u₀, hu₀⟩ := exists_halvedPair_eq (J := joinFaces n) (L := arcFaces G)
      (p := (({.inr r} : Finset (Vertex n)), insert (.inl d) (slabFace k)))
      (.inr (singleton_mem_arcFaces G _))
      (mem_joinFaces.2 ⟨insert_nonempty _ _, d, k, insert_subset
        (subset_union_left (inl_mem_gapFace.2 (.inl rfl))) subset_union_right⟩)
      (notMem_arcFaces_of_two G (.inr (subset_insert _ _)))
      ((hp.spec hR).2.1.trans (subset_insert _ _))
    obtain ⟨u, hu⟩ : ∃ u : Fin (exterior G).numVertices,
        vertexPair G u = ({.inr r}, insert (.inl d) (slabFace k)) := ⟨u₀, hu₀⟩
    set v := pairVertex G (({.inr r} : Finset (Vertex n)), slabFace k)
    have hv : vertexPair G v = ({.inr r}, slabFace k) := hp.vertexPair_pairVertex hR
    have hgap : IsInGaps (arcGaps a b) (vertexPair G u).2 := by
      rw [hu]
      refine .inr ⟨d, hg, hd, ?_⟩
      ext x
      simp [inl_notMem_slabFace]
    have hvu : vertexPair G v ≤ vertexPair G u := by
      rw [hv, hu]
      exact ⟨subset_rfl, subset_insert _ _⟩
    have hside : ({v, u} : Finset _) ∈ rimEdges G R :=
      (IsSpine.mem_rimEdges hR (hv.symm ▸ hp) hvu
        (by rw [hv, hu]; exact (hp.spec hR).2.1) hgap).1
    have hlow : ∀ h ∈ arcGaps a b, d = h ∨ d = h + 1 →
        BandWalk G R c (v, u) (gapEdge G ({.inr r}, slabFace k) h) 0 0 := by
      intro h hh hdh
      obtain ⟨hB, -, hE⟩ := hp.gapEdge_spec hR hh
      set w := (gapEdge G (({.inr r} : Finset (Vertex n)), slabFace k) h).2
      have hF : ({v, u, v, w} : Finset _) ∈ (exterior G).complex.faces := by
        convert mem_faces_of_le (a := v) (b := u) (c := w) hvu
          (by rw [hu, hB]; exact ⟨subset_rfl, insert_subset
            (subset_union_left (inl_mem_gapFace.2 hdh)) subset_union_right⟩)
          (by rw [hv, hB]; exact (hp.spec hR).2.1) using 1
        ext z
        simp only [mem_insert, mem_singleton]
        tauto
      have := BandWalk.single (c := c) (b := (v, u)) (b' := (v, w)) hside hE hF
      show BandWalk G R c (v, u) (v, w) 0 0
      simpa [linkValue_self, stationValue_of_eq] using this
    have h₁ := (hlow _ hd (.inr (sub_add_cancel d 1).symm)).symm hn
    simpa using ((ih _ hd he).trans h₁).trans (hlow d hg (.inl rfl))

omit [Nonempty (Fin (exterior G).numVertices)] in
/-- The crossings vanish between faces of one slab. -/
theorem linkValue_of_faceSlab {v w : Fin (exterior G).numVertices}
    (h : faceSlab (vertexPair G v).2 = faceSlab (vertexPair G w).2) : linkValue G v w = 0 := by
  unfold linkValue crossings
  rw [h]
  split_ifs <;> simp

/-- The slab of a slab with columns. -/
theorem faceSlab_insert_slabFace (hn : 3 ≤ n) (s k : Fin n) :
    faceSlab (insert (.inl s) (slabFace k)) = k ∧ faceSlab (slabFace k) = k := by
  constructor <;> refine faceSlab_of_slab hn ?_ <;> ext x <;> simp [slabFace]

/-- The two ends of an arc are joined round its middle with both values zero. -/
theorem bandWalk_arc (hn : 3 ≤ n) (hR : R.IsRimOf G) {r k a b : Fin n} (hab : a ≠ b)
    {C C' : Finset (Fin n)} (hm : IsSpine G R ({.inr r}, slabFace k) (arcGaps a b))
    (ha : IsSpine G R ({.inr r}, insert (.inl a) (slabFace k)) C)
    (hb : IsSpine G R ({.inr r}, insert (.inl b) (slabFace k)) C') (haC : a ∈ C)
    (hbC : b - 1 ∈ C') :
    BandWalk G R c (gapEdge G ({.inr r}, insert (.inl a) (slabFace k)) a)
      (gapEdge G ({.inr r}, insert (.inl b) (slabFace k)) (b - 1)) 0 0 := by
  have hz : ∀ {s : Fin n} {D : Finset (Fin n)},
      IsSpine G R ({.inr r}, insert (.inl s) (slabFace k)) D → ∀ g ∈ arcGaps a b, g ∈ D →
      BandWalk G R c (gapEdge G ({.inr r}, slabFace k) g)
        (gapEdge G ({.inr r}, insert (.inl s) (slabFace k)) g) 0 0 := by
    intro s D hs g hg hgD
    have := bandWalk_move (c := c) hR hm hs ⟨subset_rfl, subset_insert _ _⟩ (hm.spec hR).2.1 hg hgD
    rwa [linkValue_of_faceSlab (by
        rw [hm.vertexPair_pairVertex hR, hs.vertexPair_pairVertex hR,
          (faceSlab_insert_slabFace hn s k).1, (faceSlab_insert_slabFace hn s k).2]),
      stationValue_of_eq (by
        rw [hm.vertexPair_pairVertex hR, hs.vertexPair_pairVertex hR])] at this
  have hlast := sub_one_mem_arcGaps G hab
  simpa using (((hz ha a (self_mem_arcGaps hab) haC).symm hn).trans
    (bandWalk_fan hn hR hm hlast)).trans (hz hb _ hlast hbC)

end LowDimensionalTopology.GridJoin
