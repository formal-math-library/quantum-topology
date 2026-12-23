/-
The edges that leave a tree on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Basic

/-!
# The contour of a tree

The edges that leave an induced tree on a decorated sphere form one cycle.  If the tree gets a new
leaf, the edge to the leaf is replaced by the other edges at the leaf.

## Main results

* `DefectTQFT.RTDefect.IsInducedTree.exists_isContour`: the cycle of edges around a tree.
-/

open DefectTQFT.StratifiedComplex FurtherNotions.RTDefect

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1} {T : List ℕ}

/-- The edges from an induced tree to other vertices form one cycle. -/
theorem IsInducedTree.exists_isContour (hS : IsDefectSphere D.adjacency (i := 0) S)
    (hT : IsInducedTree S T) : ∃ c, IsContour S T c := by
  have star {v : ℕ} (hv : v ∈ S.vertices) : ∃ l, IsStar S v l := by
    obtain ⟨Q⟩ := nonempty_cyclicOrder hS hv
    obtain ⟨l, -, h⟩ := Q.exists_star (Q.vertex_mem 0) (Q.vertex_mem 1) (Q.vertex_ne_succ 0) 1
    exact ⟨l, h⟩
  have third {a b x y : ℕ} (h : IsTri S 1 a b x) (h' : IsTri S 1 a b y) : x = y := by
    obtain ⟨Q⟩ := nonempty_cyclicOrder hS
      (mem_vertices_of_mem h.2.1 (Finset.mem_insert_self a _))
    have hab : a ≠ b := by
      rintro rfl
      simpa using h.1
    obtain ⟨i, rfl⟩ := exists_vertex_eq Q
      (mem_vertices_link.2 ⟨hab, S.isSome_of_subset h.2.1 (by simp) (by simp)⟩)
    exact h.eq_vertex.trans h'.eq_vertex.symm
  induction hT with
  | @single v hv =>
    obtain ⟨l, hl⟩ := star hv
    refine ⟨l.map (v, ·), hl.1.map (Prod.mk_right_injective v), fun e => ?_, ?_⟩
    · rw [hl.mem_map, List.mem_singleton, List.mem_singleton, eq_comm]
      exact and_congr_right fun h => by rw [h, ne_comm]
    · rw [← Cycle.map_coe, Cycle.chain_map]
      exact (hl.chain_isTri hS hv).imp fun _ _ h => .inl ⟨rfl, h⟩
  | @cons w a T hT hw ha haw hu ih =>
    obtain ⟨c, hn, hc, hch⟩ := ih
    have hwS : w ∈ S.vertices := mem_vertices_of_mem haw (by simp)
    obtain ⟨l, hl⟩ := star hwS
    have hne : a ≠ w := ne_of_mem_of_not_mem ha hw
    -- Both lists begin at the edge to the new leaf.
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((hc (a, w)).2 ⟨ha, hw, haw⟩)
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hl.2.1 a).2 ⟨hne, Finset.pair_comm a w ▸ haw⟩)
    have hr : s ++ (a, w) :: t ~r (a, w) :: (t ++ s) := List.isRotated_append
    replace hl := hl.of_isRotated (show p ++ a :: q ~r a :: (q ++ p) from List.isRotated_append)
    rw [hr.nodup_iff] at hn
    simp only [hr.mem_iff] at hc
    rw [Cycle.coe_eq_coe.2 hr] at hch
    generalize t ++ s = c at *
    generalize q ++ p = l at *
    have hlc := hl.chain_isTri hS hwS
    rw [chain_coe_iff] at hch hlc
    refine ⟨l.map (w, ·) ++ c, List.nodup_append.2 ⟨hl.1.of_cons.map (Prod.mk_right_injective w),
      hn.of_cons, ?_⟩, fun e => ?_, ?_⟩
    · rintro _ he e he' rfl
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
      exact hw ((hc _).1 (List.mem_cons_of_mem _ he')).1
    · obtain ⟨x, y⟩ := e
      have h₂ := hc (x, y)
      simp only [List.mem_cons, Prod.mk.injEq] at h₂
      simp only [List.mem_append, List.mem_map, List.mem_cons, Prod.mk.injEq, not_or]
      rcases eq_or_ne x w with rfl | hx
      · have h₁ := hl.2.1 y
        rw [List.mem_cons] at h₁
        rw [or_iff_left fun h => hw (h₂.1 (.inr h)).1]
        refine ⟨?_, fun ⟨_, ⟨h, h'⟩, hf⟩ => ⟨y, (h₁.2 ⟨h, hf⟩).resolve_left ?_, rfl, rfl⟩⟩
        · rintro ⟨_, hy, -, rfl⟩
          refine ⟨.inl rfl, ⟨(h₁.1 (.inr hy)).1, fun h => (List.nodup_cons.1 hl.1).1 ?_⟩,
            (h₁.1 (.inr hy)).2⟩
          rwa [← hu _ h (Finset.pair_comm x _ ▸ (h₁.1 (.inr hy)).2)]
        · rintro rfl
          exact h' ha
      · refine ⟨?_, fun ⟨h, ⟨hy, h'⟩, hf⟩ => .inr ((h₂.2 ⟨h.resolve_left hx, h', hf⟩).resolve_left
          fun e => hy e.2)⟩
        rintro (⟨_, -, rfl, -⟩ | h)
        · exact absurd rfl hx
        · obtain ⟨hxT, hy, hf⟩ := h₂.1 (.inr h)
          refine ⟨.inr hxT, ⟨?_, hy⟩, hf⟩
          rintro rfl
          obtain rfl := hu x hxT hf
          exact (List.nodup_cons.1 hn).1 h
    · have hd {a b c : ℕ} (h : IsTri S 1 a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        simpa [and_assoc] using h.1
      -- The edges before and after the edge to the new leaf.
      obtain ⟨e₁, c', rfl⟩ : ∃ e c', c = e :: c' := by
        refine List.exists_cons_of_ne_nil ?_
        rintro rfl
        rcases hch.2 (a, w) rfl (a, w) rfl with h | h
        · exact (hd h.2).2.2 rfl
        · exact (hd h.2).2.1 rfl
      obtain ⟨u₁, l', rfl⟩ : ∃ u l', l = u :: l' := by
        refine List.exists_cons_of_ne_nil ?_
        rintro rfl
        exact (hd (hlc.2 a rfl a rfl)).2.2 rfl
      have hw' {e : ℕ × ℕ} (he : e ∈ e₁ :: c') (h : e.2 = w) : False := by
        obtain ⟨hT, -, hf⟩ := (hc e).1 (List.mem_cons_of_mem _ he)
        obtain ⟨x, y⟩ := e
        obtain rfl : y = w := h
        obtain rfl := hu x hT hf
        exact (List.nodup_cons.1 hn).1 he
      rw [List.isChain_cons_cons] at hch hlc
      obtain ⟨h₁, h₁'⟩ := hch.1.1.resolve_right fun h => hw' (List.mem_cons_self ..) h.1.symm
      rw [chain_coe_iff, List.isChain_append, List.isChain_map]
      refine ⟨⟨hlc.1.2.imp fun _ _ h => .inl ⟨rfl, h⟩, hch.1.2, ?_⟩, ?_⟩
      · intro x hx y hy
        obtain rfl : e₁ = y := by simpa using hy
        rw [List.getLast?_map] at hx
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hx
        have h := hlc.2 u (by rwa [List.getLast?_cons_cons]) a rfl
        exact .inr ⟨third h.rotate h₁', h₁ ▸ h⟩
      · intro x hx y hy
        obtain rfl : (w, u₁) = y := by simpa using hy
        rw [List.getLast?_append_cons] at hx
        obtain ⟨h, h'⟩ := (hch.2 x (by rwa [List.getLast?_cons_cons]) (a, w) rfl).resolve_right
          fun h => hw' (List.mem_of_mem_getLast? hx) h.1
        exact .inr ⟨third (h ▸ h').rotate hlc.1.1, h'⟩

end DefectTQFT.RTDefect
