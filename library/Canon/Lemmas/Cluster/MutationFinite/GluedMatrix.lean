import Canon.Lemmas.Cluster.MutationFinite.GluedFaces
import Canon.Lemmas.Cluster.MutationFinite.SideLabelling

/-!
# The signed adjacency matrix of the glued triangles

The signed adjacency matrix of the triangles glued from a block decomposition is the decomposed
matrix.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

-- the edges of the glued triangles are a nested sum of subtypes
set_option synthInstance.maxSize 512

variable {V : Type} [Fintype V] [DecidableEq V] {L : List (Block V)} {A : Matrix V V ℤ}

/-- An index never folded stands for itself, and a folded one for the loop of its block. -/
theorem standIn_inl {S : Type*} [TopologicalSpace S] (hL : IsDecomposition L A)
    (T : Surface.IdealTriangulation S (GluedFace L) (GluedEdge L)) (hT : T.side = gluedSide L)
    (i : Fin L.length) {n : ℕ} (hn : n < (L.get i).vert.length) :
    T.standIn (.inl (L.get i).vert[n]) =
      .inl ((L.get i).vert[enclosingLabel (L.get i).kind n]'((hL.valid _ (List.get_mem L i)).1 ▸
        ((blockFacesOK (L.get i).kind).1 n ((hL.valid _ (List.get_mem L i)).1 ▸ hn)).1)) := by
  symm
  rw [T.eq_standIn_iff, hT]
  have hb := hL.valid _ (List.get_mem L i)
  obtain ⟨he, hcase⟩ := (blockFacesOK (L.get i).kind).1 n (hb.1 ▸ hn)
  rcases hcase with heq | ⟨-, f, k, h1, h2, h3⟩
  · right
    refine ⟨fun f k h1 h2 => ?_, by simp only [heq]⟩
    rw [gluedSide_eq_inl_iff] at h1 h2
    rcases f with ⟨j, f⟩ | c
    · rw [sideIndex_inl] at h1 h2
      obtain ⟨a, ha, hal, hae⟩ := h1
      obtain ⟨b, hb', hbl, hbe⟩ := h2
      have hjb := hL.valid _ (List.get_mem L j)
      obtain rfl : a = b := hjb.2.getElem_inj_iff.1 (hae.trans hbe.symm)
      have hne := (blockFacesOK (L.get j).kind).2.1 f k a (hjb.1 ▸ hal) ha hb'
      rcases ((blockFacesOK (L.get j).kind).1 a (hjb.1 ▸ hal)).2 with h | ⟨hd, -⟩
      · exact hne h
      · obtain rfl := eq_of_dead_end hL hal hd (i := j) (j := i) (hae ▸ List.getElem_mem hn)
        exact hne (hjb.2.getElem_inj_iff.1 hae ▸ heq)
    · have h3 : ∀ k : Fin 3, k = 0 → k + 1 ≠ 0 := by decide
      simp only [sideIndex] at h1 h2
      by_cases hk : k = 0
      · rw [if_neg (h3 k hk)] at h2
        simp at h2
      · rw [if_neg hk] at h1
        simp at h1
  · left
    refine ⟨.inl ⟨i, f⟩, k, ?_, ?_, ?_⟩ <;> rw [gluedSide_eq_inl_iff, sideIndex_inl]
    exacts [⟨n, h1, hn, rfl⟩, ⟨n, h2, hn, rfl⟩, ⟨_, h3, hb.1 ▸ he, rfl⟩]

/-- The signed adjacency matrix of the glued triangles is the decomposed matrix. -/
theorem signedAdjacency_gluedSide {S : Type*} [TopologicalSpace S] (hL : IsDecomposition L A)
    (hpos : ∀ v, slotSum L v ≠ 0)
    (T : Surface.IdealTriangulation S (GluedFace L) (GluedEdge L)) (hT : T.side = gluedSide L)
    (v w : V) (a b : {e : GluedEdge L // ¬ T.IsBoundaryEdge e}) (ha : a.1 = .inl v)
    (hb : b.1 = .inl w) : T.signedAdjacency a b = A v w := by
  classical
  rw [T.signedAdjacency_eq_sum, ha, hb, Fintype.sum_sum_type, Fintype.sum_sigma, hL.sum_eq,
    blockSum_eq_sum_fin]
  -- where an index stands
  have hloc : ∀ x : V, ∃ y, T.standIn (.inl x) = .inl y ∧
      ∀ i : Fin L.length, y ∈ (L.get i).vert ↔ x ∈ (L.get i).vert := by
    intro x
    have hx := hpos x
    rw [slotSum_eq_sum_fin] at hx
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨n, hn, rfl⟩ :=
      List.getElem_of_mem (by_contra fun h => hi ((L.get i).slots_eq_zero h) : x ∈ (L.get i).vert)
    refine ⟨_, standIn_inl hL T hT i hn, fun j => ?_⟩
    have hbi := hL.valid _ (List.get_mem L i)
    obtain ⟨he, hcase⟩ := (blockFacesOK (L.get i).kind).1 n (hbi.1 ▸ hn)
    rcases hcase with heq | ⟨hd, -⟩
    · simp only [heq]
    · constructor
      · intro hj
        by_cases hlo : (L.get i).kind.numOutlets ≤ enclosingLabel (L.get i).kind n
        · obtain rfl := eq_of_dead_end hL (hbi.1 ▸ he) hlo hj
          exact List.getElem_mem _
        · have : ∀ t : BlockType, ∀ n < t.card, t.numOutlets ≤ n →
              t.numOutlets ≤ enclosingLabel t n := by
            intro t
            cases t <;> decide +kernel
          exact absurd (this _ n (hbi.1 ▸ hn) hd) hlo
      · intro hj
        obtain rfl := eq_of_dead_end hL hn hd hj
        exact List.getElem_mem _
  have hblock : ∀ i : Fin L.length,
      (∑ f : Fin (blockFaces (L.get i).kind).length,
        T.faceTerm (.inl ⟨i, f⟩) (T.standIn (.inl v)) (T.standIn (.inl w))) =
      (L.get i).entry v w := by
    intro i
    have hbi := hL.valid _ (List.get_mem L i)
    have hzero : ∀ x, x ∉ (L.get i).vert → ∀ f k,
        T.side (.inl ⟨i, f⟩) k ≠ T.standIn (.inl x) := by
      intro x hx f k h
      obtain ⟨y, hy, hiff⟩ := hloc x
      rw [hy, hT, gluedSide_eq_inl_iff, sideIndex_inl] at h
      obtain ⟨m, -, hm, hmy⟩ := h
      exact hx ((hiff i).1 (hmy ▸ List.getElem_mem hm))
    by_cases hv : v ∈ (L.get i).vert
    · by_cases hw : w ∈ (L.get i).vert
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
        have key := (blockFacesOK (L.get i).kind).2.2.2.2.1 n (hbi.1 ▸ hn) m (hbi.1 ▸ hm)
        have hent : (L.get i).entry (L.get i).vert[n] (L.get i).vert[m] =
            (singleBlock (L.get i).kind).entry n m := by
          have hinj : ∀ q, (hq : q < (L.get i).vert.length) →
              ∀ x ∈ (singleBlock (L.get i).kind).vert,
              pick (L.get i).vert (L.get i).vert[n] x = pick (L.get i).vert (L.get i).vert[n] q →
                x = q := by
            intro q hq x hx h
            simp only [singleBlock, List.mem_range] at hx
            rw [pick_eq _ _ (hbi.1 ▸ hx), pick_eq _ _ hq] at h
            exact hbi.2.getElem_inj_iff.1 h
          have h := (singleBlock (L.get i).kind).entry_map (hinj n hn) (hinj m hm)
          rw [singleBlock_map hbi _ List.prefix_rfl, pick_eq _ _ hn, pick_eq _ _ hm] at h
          exact h
        rw [hent, key, standIn_inl hL T hT i hn, standIn_inl hL T hT i hm]
        refine Finset.sum_congr rfl fun f _ => congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
        have hiff : ∀ (k : Fin 3) (q : ℕ) (hq : q < (L.get i).vert.length),
            T.side (.inl ⟨i, f⟩) k = .inl (L.get i).vert[q] ↔
              (blockFaces (L.get i).kind).get f k = some q := by
          intro k q hq
          rw [hT, gluedSide_eq_inl_iff, sideIndex_inl]
          exact ⟨fun ⟨p, h1, h2, h3⟩ => hbi.2.getElem_inj_iff.1 h3 ▸ h1, fun h => ⟨q, h, hq, rfl⟩⟩
        simp only [hiff]
      · rw [(L.get i).entry_eq_zero_right hw]
        exact Finset.sum_eq_zero fun f _ => by
          simp [Surface.IdealTriangulation.faceTerm, hzero w hw]
    · rw [(L.get i).entry_eq_zero_left hv]
      exact Finset.sum_eq_zero fun f _ => by simp [Surface.IdealTriangulation.faceTerm, hzero v hv]
  have hcap : (∑ c : {v : V // slotSum L v = 1},
      T.faceTerm (.inr c) (T.standIn (.inl v)) (T.standIn (.inl w))) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    obtain ⟨y, hy, -⟩ := hloc v
    obtain ⟨z, hz, -⟩ := hloc w
    have hcorner : ∀ (k : Fin 3) (x x' : V), ¬ (T.side (.inr c) k = Sum.inl x ∧
        T.side (.inr c) (k + 1) = Sum.inl x') := by
      intro k x x' ⟨h1, h2⟩
      rw [hT, gluedSide_eq_inl_iff, sideIndex] at h1 h2
      have hk : ∀ k : Fin 3, k = 0 → k + 1 ≠ 0 := by decide
      by_cases h0 : k = 0
      · rw [if_neg (hk k h0)] at h2
        simp at h2
      · rw [if_neg h0] at h1
        simp at h1
    rw [hy, hz, Surface.IdealTriangulation.faceTerm, neg_eq_zero]
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg (hcorner k y z), if_neg (hcorner k z y),
      sub_zero]
  rw [Finset.sum_congr rfl fun i _ => hblock i, hcap, add_zero]

end Cluster.Quiv
