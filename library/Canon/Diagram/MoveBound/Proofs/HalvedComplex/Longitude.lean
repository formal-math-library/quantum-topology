/-
The longitude of a rim as a closed walk in the band at its right.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridStart
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.BandWalk
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Connected

/-!
# The longitude of a rim

Oriented from the `X` to the `O` at each column, the columns of a knot follow one another as the
next column of the grid diagram.  Along a column the linking cocycle adds up the rows passed, with
the sign of the direction, and the station cochain counts the arrival at the `O` of the chosen
column; round the arcs both vanish.  So the longitude is a closed walk in the band with linking sum
the twist and station sum one.

## Main results

* `LowDimensionalTopology.GridJoin.sameCycle_next`: the columns of a rim of a knot form one cycle.
* `LowDimensionalTopology.GridJoin.exists_longitude`: the longitude.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n} {c : Fin n}

/-- After a column going up comes the other end of the arc at its stop, going down. -/
theorem next_eq_hiMate (hR : R.IsRimOf G) {s : Fin n} (hs : rowOfLevel (R.lo s) = G.X s) :
    G.next s = R.hiMate s ∧ rowOfLevel (R.lo (G.next s)) ≠ G.X (G.next s) := by
  have ht : G.X (G.next s) = G.O s := by simp [Grid.Diagram.next]
  have hne : G.next s ≠ s := fun e => G.O_ne_X s (by rw [← ht, e])
  have hhi : rowOfLevel (R.hi s) = G.O s := by
    rcases rows_rim hR s with ⟨e₁, -⟩ | ⟨-, e₂⟩
    exacts [absurd (e₁.symm.trans hs) (G.O_ne_X s), e₂]
  have hdown : rowOfLevel (R.lo (G.next s)) ≠ G.X (G.next s) := fun e =>
    R.lo_ne_hi (G.next s) s (rowOfLevel_eq_iff.1 (e.trans (ht.trans hhi.symm)))
  refine ⟨?_, hdown⟩
  rcases rows_rim hR (G.next s) with ⟨-, e⟩ | ⟨e, -⟩
  · exact (R.eq_or_eq_of_hi s _
      (rowOfLevel_eq_iff.1 (e.trans (ht.trans hhi.symm)))).resolve_left hne
  · exact absurd e hdown

/-- After a column going down comes the other end of the arc at its start, going up. -/
theorem next_eq_loMate (hR : R.IsRimOf G) {s : Fin n} (hs : rowOfLevel (R.lo s) ≠ G.X s) :
    G.next s = R.loMate s ∧ rowOfLevel (R.lo (G.next s)) = G.X (G.next s) := by
  have ht : G.X (G.next s) = G.O s := by simp [Grid.Diagram.next]
  have hne : G.next s ≠ s := fun e => G.O_ne_X s (by rw [← ht, e])
  have hlo : rowOfLevel (R.lo s) = G.O s := by
    rcases rows_rim hR s with ⟨e₁, -⟩ | ⟨e₁, -⟩
    exacts [e₁, absurd e₁ hs]
  rcases rows_rim hR (G.next s) with ⟨-, e⟩ | ⟨e, -⟩
  · exact absurd (rowOfLevel_eq_iff.1 (hlo.trans (ht.symm.trans e.symm))) (R.lo_ne_hi _ _)
  · exact ⟨(R.eq_or_eq_of_lo s _
      (rowOfLevel_eq_iff.1 (e.trans (ht.trans hlo.symm)))).resolve_left hne, e⟩

/-- The columns of a rim of a knot form one cycle. -/
theorem sameCycle_next (hR : R.IsRimOf G) (hknot : R.IsKnot) (a b : Fin n) :
    G.next.SameCycle a b := by
  have hnext : ∀ u, G.next.SameCycle u (G.next u) := fun u => ⟨1, by simp⟩
  induction hknot a b with
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | @tail u v _ huv ih =>
    refine ih.trans ?_
    by_cases hu : rowOfLevel (R.lo u) = G.X u
    · rcases huv with rfl | rfl
      · have hv : rowOfLevel (R.lo (R.loMate u)) ≠ G.X (R.loMate u) := fun e =>
          R.loMate_ne u (G.X.injective
            (e.symm.trans ((rowOfLevel_eq_iff.2 (R.lo_loMate u)).trans hu)))
        have h := hnext (R.loMate u)
        rw [(next_eq_loMate hR hv).1, R.loMate_loMate] at h
        exact h.symm
      · exact (next_eq_hiMate hR hu).1 ▸ hnext u
    · rcases huv with rfl | rfl
      · exact (next_eq_loMate hR hu).1 ▸ hnext u
      · have hv : rowOfLevel (R.lo (R.hiMate u)) = G.X (R.hiMate u) := by
          rcases rows_rim hR (R.hiMate u) with ⟨-, e⟩ | ⟨e, -⟩
          · rcases rows_rim hR u with ⟨-, e'⟩ | ⟨e', -⟩
            · exact absurd (G.X.injective (e.symm.trans ((rowOfLevel_eq_iff.2
                (R.hi_hiMate u)).trans e'))) (R.hiMate_ne u)
            · exact absurd e' hu
          · exact e
        have h := hnext (R.hiMate u)
        rw [(next_eq_hiMate hR hv).1, R.hiMate_hiMate] at h
        exact h.symm

/-- The station cochain from a column into one of its arcs. -/
theorem stationValue_arc {v w : Fin (exterior G).numVertices} {s r : Fin n}
    (hv : (vertexPair G v).1 = {.inl s}) (hw : (vertexPair G w).1 = {.inl s, .inr r}) :
    stationValue G c v w = if c = s ∧ r = G.O s then 1 else 0 := by
  have h₁ : ({.inl s, .inr r} : Finset (Vertex n)) ≠ {.inl c} := fun e => by
    simpa using (Finset.ext_iff.1 e (.inr r)).1 (by simp)
  have h₂ : (({.inl s} : Finset (Vertex n)) = {.inl c} ∧
      ({.inl s, .inr r} : Finset (Vertex n)) = {.inl c, .inr (G.O c)}) ↔ c = s ∧ r = G.O s := by
    refine ⟨fun ⟨e, e'⟩ => ?_, fun ⟨e, e'⟩ => by subst e e'; simp⟩
    have hs : s = c := by simpa using e
    subst hs
    exact ⟨rfl, by simpa using (Finset.ext_iff.1 e' (.inr r)).1 (by simp)⟩
  simp only [stationValue, hv, hw, h₁, false_and, if_false, sub_zero, h₂]

variable [Nonempty (Fin (exterior G).numVertices)]

/-- Up a column the linking cocycle adds the rows passed. -/
theorem bandWalk_levels (hn : 3 ≤ n) (hR : R.IsRimOf G) (s : Fin n) {l : ℤ} (h₁ : R.lo s ≤ l) :
    l < R.hi s → BandWalk G R c
      (gapEdge G ({.inl s}, insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) (sideGap G R s))
      (gapEdge G ({.inl s}, insert (.inl s) (slabFace (rowOfLevel l))) (sideGap G R s))
      (∑ i ∈ Ioc (R.lo s) l, rowCross G s (rowOfLevel i))
      0 := by
  induction l, h₁ using Int.leInduction with
  | base => exact fun _ => by simpa using BandWalk.refl _
  | succ l hl ih =>
    intro h₂
    have hpg := IsSpine.page (G := G) (R := R) s (l + 1) (by omega) h₂
    have hlow := IsSpine.slab (G := G) (R := R) s l hl (by omega)
    have hupp := IsSpine.slab (G := G) (R := R) s (l + 1) (by omega) h₂
    set k := (rowOfLevel l : Fin n)
    set k' := (rowOfLevel (l + 1) : Fin n)
    have hk : k' = k + 1 := rowOfLevel_add_one l
    have hle : ∀ j : Fin n, k' = j ∨ k' = j + 1 →
        (({.inl s}, {.inl s, .inr k'}) : Finset (Vertex n) × Finset (Vertex n)) ≤
          ({.inl s}, insert (.inl s) (slabFace j)) := fun j hj =>
      ⟨subset_rfl, insert_subset_insert _ (singleton_subset_iff.2 (by
        rcases hj with e | e <;> rw [e]
        exacts [(rows_mem_slabFace j).1, (rows_mem_slabFace j).2]))⟩
    have hcr : ∀ {j : Fin n} {C}, IsSpine G R ({.inl s}, insert (.inl s) (slabFace j)) C →
        (k' = j ∨ k' = j + 1) →
        linkValue G (pairVertex G ({.inl s}, {.inl s, .inr k'}))
            (pairVertex G ({.inl s}, insert (.inl s) (slabFace j))) =
          squareWinding G s j - squareWinding G s k' := by
      intro j C hj hkj
      rw [linkValue, hpg.vertexPair_pairVertex hR, hj.vertexPair_pairVertex hR,
        if_pos (hle j hkj).2, crossings, (faceSlab_insert_slabFace hn s j).1,
        faceGap_of_column hn (show (insert (.inl s) (slabFace j) : Finset (Vertex n)).toLeft = {s}
          by ext x; simp [inl_notMem_slabFace]),
        faceSlab_of_row hn (show ({.inl s, .inr k'} : Finset (Vertex n)).toRight = {k'}
          by ext x; simp)]
    have a := (bandWalk_move (c := c) hR hpg hlow (hle k (.inr hk)) (by simp)
      (mem_singleton_self _) (mem_singleton_self _)).symm hn
    have b := bandWalk_move (c := c) hR hpg hupp (hle k' (.inl rfl)) (by simp)
      (mem_singleton_self _) (mem_singleton_self _)
    rw [hcr hlow (.inr hk), stationValue_of_eq (by
      rw [hpg.vertexPair_pairVertex hR, hlow.vertexPair_pairVertex hR])] at a
    rw [hcr hupp (.inl rfl), stationValue_of_eq (by
      rw [hpg.vertexPair_pairVertex hR, hupp.vertexPair_pairVertex hR])] at b
    convert ((ih (by omega)).trans a).trans b using 1
    · rw [show Ioc (R.lo s) (l + 1) = insert (l + 1) (Ioc (R.lo s) l) by
        ext i; simp only [mem_Ioc, mem_insert]; omega, sum_insert (by simp)]
      rw [hk, squareWinding_succ, ← hk]
      ring
    · simp

/-- Along a column from the row of its start to that of its stop. -/
theorem bandWalk_column (hn : 3 ≤ n) (hR : R.IsRimOf G) (s : Fin n) :
    BandWalk G R c
      (gapEdge G ({.inr (rowOfLevel (R.lo s))},
        insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) (sideGap G R s))
      (gapEdge G ({.inr (rowOfLevel (R.hi s))},
        insert (.inl s) (slabFace (rowOfLevel (R.hi s - 1)))) (sideGap G R s))
      (∑ l ∈ Ioo (R.lo s) (R.hi s), rowCross G s (rowOfLevel l))
      ((if c = s ∧ rowOfLevel (R.hi s) = G.O s then 1 else 0) -
        if c = s ∧ rowOfLevel (R.lo s) = G.O s then 1 else 0) := by
  have hlt := R.lo_lt_hi s
  have step : ∀ {p q : Finset (Vertex n) × Finset (Vertex n)},
      IsSpine G R p {sideGap G R s} → IsSpine G R q {sideGap G R s} → p.1 ⊆ q.1 → p.2 = q.2 →
      BandWalk G R c (gapEdge G p (sideGap G R s)) (gapEdge G q (sideGap G R s)) 0
        (stationValue G c (pairVertex G p) (pairVertex G q)) := by
    intro p q hp hq h₁ h₂
    have := bandWalk_move (c := c) hR hp hq ⟨h₁, h₂.subset⟩
      (h₂.symm ▸ (hq.spec hR).2.1) (mem_singleton_self _) (mem_singleton_self _)
    rwa [linkValue_of_faceSlab (by
      rw [hp.vertexPair_pairVertex hR, hq.vertexPair_pairVertex hR, h₂])] at this
  have hz : ∀ {p q : Finset (Vertex n) × Finset (Vertex n)} {r : Fin n},
      IsSpine G R p {sideGap G R s} → IsSpine G R q {sideGap G R s} → p.1 = {.inr r} →
      q.1 = {.inl s, .inr r} → stationValue G c (pairVertex G p) (pairVertex G q) = 0 := by
    intro p q r hp hq e e'
    have h₁ : ({.inr r} : Finset (Vertex n)) ≠ {.inl c} := by simp
    have h₂ : ({.inl s, .inr r} : Finset (Vertex n)) ≠ {.inl c} := fun h => by
      simpa using (Finset.ext_iff.1 h (.inr r)).1 (by simp)
    simp [stationValue, hp.vertexPair_pairVertex hR, hq.vertexPair_pairVertex hR, e, e', h₁, h₂]
  have A := IsSpine.startArc (G := G) (R := R) s
  have B := IsSpine.startRow (G := G) (R := R) s
  have S := IsSpine.slab (G := G) (R := R) s (R.lo s) le_rfl hlt
  have A' := IsSpine.stopArc (G := G) (R := R) s
  have B' := IsSpine.stopRow (G := G) (R := R) s
  have S' := IsSpine.slab (G := G) (R := R) s (R.hi s - 1) (by omega) (by omega)
  have a₁ := step B A (by simp) rfl
  rw [hz B A rfl rfl] at a₁
  have a₂ := (step S A (by simp) rfl).symm hn
  rw [stationValue_arc (s := s) (r := rowOfLevel (R.lo s)) (by rw [S.vertexPair_pairVertex hR])
    (by rw [A.vertexPair_pairVertex hR])] at a₂
  have a₃ := bandWalk_levels (c := c) hn hR s (l := R.hi s - 1) (by omega) (by omega)
  have a₄ := step S' A' (by simp) rfl
  rw [stationValue_arc (s := s) (r := rowOfLevel (R.hi s)) (by rw [S'.vertexPair_pairVertex hR])
    (by rw [A'.vertexPair_pairVertex hR])] at a₄
  have a₅ := (step B' A' (by simp) rfl).symm hn
  rw [hz B' A' rfl rfl] at a₅
  convert (((a₁.trans a₂).trans a₃).trans a₄).trans a₅ using 1
  · rw [show Ioc (R.lo s) (R.hi s - 1) = Ioo (R.lo s) (R.hi s) by
      ext i; simp only [mem_Ioc, mem_Ioo]; omega]
    ring
  · ring

/-- From the `X` end of a column to that of the next. -/
theorem bandWalk_next (hn : 3 ≤ n) (hR : R.IsRimOf G) (s : Fin n) :
    let st : Fin n → Fin (exterior G).numVertices × Fin (exterior G).numVertices := fun u =>
      gapEdge G (if rowOfLevel (R.lo u) = G.X u then ({.inr (rowOfLevel (R.lo u))},
          insert (.inl u) (slabFace (rowOfLevel (R.lo u))))
        else ({.inr (rowOfLevel (R.hi u))}, insert (.inl u) (slabFace (rowOfLevel (R.hi u - 1)))))
        (sideGap G R u)
    BandWalk G R c (st s) (st (G.next s))
      ((if rowOfLevel (R.lo s) = G.X s then 1 else -1) *
        ∑ l ∈ Ioo (R.lo s) (R.hi s), rowCross G s (rowOfLevel l))
      (if c = s then 1 else 0) := by
  intro st
  have hcol := bandWalk_column (c := c) hn hR s
  by_cases hs : rowOfLevel (R.lo s) = G.X s
  · obtain ⟨ht, htd⟩ := next_eq_hiMate hR hs
    have hside : sideGap G R s = s := if_pos hs
    have hsideT : sideGap G R (G.next s) = G.next s - 1 := if_neg htd
    have hhi : rowOfLevel (R.hi s) = G.O s := by
      rcases rows_rim hR s with ⟨e₁, -⟩ | ⟨-, e₂⟩
      exacts [absurd (e₁.symm.trans hs) (G.O_ne_X s), e₂]
    have hrow : (rowOfLevel (R.hi (G.next s)) : Fin n) = rowOfLevel (R.hi s) := by
      rw [ht]
      exact rowOfLevel_eq_iff.2 (R.hi_hiMate s)
    have hrow' : (rowOfLevel (R.hi (G.next s) - 1) : Fin n) = rowOfLevel (R.hi s - 1) := by
      rw [ht, rowOfLevel_eq_iff]
      push_cast
      rw [R.hi_hiMate s]
    have T := IsSpine.stopRow (G := G) (R := R) (G.next s)
    rw [hrow, hrow', hsideT] at T
    have S := IsSpine.stopRow (G := G) (R := R) s
    have M := IsSpine.stopMiddle (G := G) (R := R) s hs
    rw [← ht] at M
    have harc := bandWalk_arc (c := c) hn hR (by rw [ht]; exact (R.hiMate_ne s).symm) M S T
      (by simp [hside]) (by simp)
    simp only [st, if_pos hs, if_neg htd, hrow, hrow', hsideT]
    rw [hside] at hcol ⊢
    have hlo : rowOfLevel (R.lo s) ≠ G.O s := fun e => G.O_ne_X s (e.symm.trans hs)
    convert hcol.trans harc using 1
    · ring
    · simp [hhi, hlo]
  · obtain ⟨ht, htu⟩ := next_eq_loMate hR hs
    have hside : sideGap G R s = s - 1 := if_neg hs
    have hsideT : sideGap G R (G.next s) = G.next s := if_pos htu
    have hrows : rowOfLevel (R.lo s) = G.O s ∧ rowOfLevel (R.hi s) = G.X s := by
      rcases rows_rim hR s with h | ⟨e₁, -⟩
      exacts [h, absurd e₁ hs]
    have hrow : (rowOfLevel (R.lo s) : Fin n) = rowOfLevel (R.lo (G.next s)) := by
      rw [ht]
      exact (rowOfLevel_eq_iff.2 (R.lo_loMate s)).symm
    have S := IsSpine.startRow (G := G) (R := R) s
    have T := IsSpine.startRow (G := G) (R := R) (G.next s)
    have M := IsSpine.startMiddle (G := G) (R := R) (G.next s) htu
    rw [show R.loMate (G.next s) = s by rw [ht, R.loMate_loMate]] at M
    rw [hrow, hside] at S
    have harc := (bandWalk_arc (c := c) hn hR (by rw [ht]; exact R.loMate_ne s) M T S
      (by simp [hsideT]) (by simp)).symm hn
    simp only [st, if_neg hs, if_pos htu, hsideT]
    rw [hside, hrow] at hcol
    rw [hside]
    convert (hcol.symm hn).trans harc using 1
    · ring
    · have hO : rowOfLevel (R.hi s) ≠ G.O s := fun e => G.O_ne_X s (e.symm.trans hrows.2)
      simp [← hrow, hrows.1, hO]

omit [Nonempty (Fin (exterior G).numVertices)] in
/-- **The longitude**: a closed walk in the band at the right of the rim with linking sum the twist
and one passage through the station of a column. -/
theorem exists_longitude (hn : 3 ≤ n) (hR : R.IsRimOf G) (hknot : R.IsKnot) (c : Fin n) :
    ∃ N, 0 < N ∧ ∃ v w : ℕ → Fin (exterior G).numVertices, v N = v 0 ∧ w N = w 0 ∧
      (∀ i ≤ N, ({v i, w i} : Finset _) ∈ rimEdges G R ∧ (vertexPair G (v i)).1.Nonempty ∧
        (vertexPair G (w i)).1.Nonempty) ∧
      (∀ i < N, ({v i, w i, v (i + 1), w (i + 1)} : Finset _) ∈ (exterior G).complex.faces) ∧
      ∑ i ∈ range N, linkValue G (v i) (v (i + 1)) = twist G R ∧
      ∑ i ∈ range N, stationValue G c (v i) (v (i + 1)) = 1 := by
  obtain ⟨z, -⟩ := (IsSpine.startRow (G := G) (R := R) c).exists_vertex hR
  have : Nonempty (Fin (exterior G).numVertices) := ⟨z⟩
  let st : Fin n → Fin (exterior G).numVertices × Fin (exterior G).numVertices := fun u =>
    gapEdge G (if rowOfLevel (R.lo u) = G.X u then ({.inr (rowOfLevel (R.lo u))},
        insert (.inl u) (slabFace (rowOfLevel (R.lo u))))
      else ({.inr (rowOfLevel (R.hi u))}, insert (.inl u) (slabFace (rowOfLevel (R.hi u - 1)))))
      (sideGap G R u)
  let τ : Fin n → ℤ := fun s => (if rowOfLevel (R.lo s) = G.X s then 1 else -1) *
    ∑ l ∈ Ioo (R.lo s) (R.hi s), rowCross G s (rowOfLevel l)
  have hwalk : ∀ k : ℕ, BandWalk G R c (st c) (st (G.next^[k] c))
      (∑ i ∈ range k, τ (G.next^[i] c))
      (∑ i ∈ range k, if c = G.next^[i] c then 1 else 0) := by
    intro k
    induction k with
    | zero => simpa using BandWalk.refl (st c)
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, Function.iterate_succ_apply']
      exact ih.trans (bandWalk_next hn hR _)
  have hper : Function.minimalPeriod G.next c = n :=
    GridStart.minimalPeriod_of_sameCycle (sameCycle_next hR hknot) c
  have hbij : Function.Bijective fun m : Fin n => G.next^[m.val] c :=
    Finite.injective_iff_bijective.1 fun a b hab => Fin.ext
      ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hper]; exact a.isLt)
        (by rw [hper]; exact b.isLt)).1 hab)
  have hsum : ∀ f : Fin n → ℤ, ∑ i ∈ range n, f (G.next^[i] c) = ∑ s, f s := fun f => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (G.next^[i] c)) n]
    exact hbij.sum_comp f
  have hend : G.next^[n] c = c := by
    simpa [hper] using Function.iterate_minimalPeriod (f := G.next) (x := c)
  have h := hwalk n
  rw [hend, hsum τ, hsum (fun u => if c = u then (1 : ℤ) else 0), sum_ite_eq univ c,
    if_pos (mem_univ c)] at h
  obtain ⟨N, v, w, h₀, hN, hstep, hlink, hstat⟩ := h.exists_seq
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hstat
  refine ⟨N, hN0, v, w, congrArg Prod.fst (hN.trans h₀.symm),
    congrArg Prod.snd (hN.trans h₀.symm), fun i hi => ?_, fun i hi => (hstep i hi).2.2,
    hlink, hstat⟩
  have he : ({v i, w i} : Finset _) ∈ rimEdges G R := by
    rcases hi.lt_or_eq with hi | rfl
    · exact (hstep i hi).1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
      exact (hstep j (Nat.lt_succ_self j)).2.1
  exact ⟨he, nonempty_of_mem_rimEdges hR he⟩

end LowDimensionalTopology.GridJoin
