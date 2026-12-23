/-
The potential of a chain on the page of a row, read from the ends of the chain along the binding.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PageWeight

/-!
# The potential of a chain on a page

A chain in a page has two ends on the binding or at caps.  Its potential on each sector begins at
the lower end of the gap with the number of ends before it along the binding.  Then it has the
number of ends before the upper end there, and neighbouring sectors agree, as the two edges at a
column hold exactly the ends at that column.

## Main definitions

* `LowDimensionalTopology.GridJoin.keyCount`: the ends before a place along the binding.

## Main results

* `LowDimensionalTopology.GridJoin.exists_chainPotential`: the potential with its values on the binding.
* `LowDimensionalTopology.GridJoin.keyCount_eq_of_arc`: the two columns of an arc have as many ends before
  them.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern LowDimensionalTopology.Matching Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {P : (exterior G).tetraComplex.Pattern} {k : ZMod n} {e p q : Point n}
  {c : Finset (Fin (exterior G).numVertices) → Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2}

/-- The number mod 2 of two points before a place along the binding. -/
def keyCount (R : Rim n) (p q : Point n) (j : ℤ) : ZMod 2 :=
  (if (ofLex (R.key p)).1 < j then 1 else 0) + if (ofLex (R.key q)).1 < j then 1 else 0

omit [NeZero n] in
/-- The places along the binding. -/
theorem key_fst_mem (e : Point n) :
    0 ≤ (ofLex (R.key e)).1 ∧ (ofLex (R.key e)).1 < 2 * (n : ℤ) := by
  rcases e with ⟨g, i⟩ | ⟨g, i⟩ <;> (have := g.isLt; simp only [Rim.key, ofLex_toLex]; omega)

/-- After the last gap one is again before the first column. -/
theorem keyCount_add_one (g : Fin n) :
    keyCount R p q (2 * (g + 1 : Fin n).val) = keyCount R p q (2 * (g.val : ℤ) + 2) := by
  by_cases h : g.val + 1 < n
  · rw [show ((g + 1 : Fin n).val : ℤ) = (g.val : ℤ) + 1 by
      simp [Fin.val_add, Nat.mod_eq_of_lt h], mul_add, mul_one]
  · have hg : g.val + 1 = n := by have := g.isLt; omega
    have h0 : (g + 1 : Fin n).val = 0 := by simp [Fin.val_add, hg]
    obtain ⟨p₁, p₂⟩ := key_fst_mem (R := R) p
    obtain ⟨q₁, q₂⟩ := key_fst_mem (R := R) q
    have hn' : (g.val : ℤ) + 1 = n := by exact_mod_cast hg
    rw [keyCount, keyCount, h0, if_neg (by simp; omega), if_neg (by simp; omega),
      if_pos (by omega), if_pos (by omega)]
    decide

/-- A point at a cap is on no half of a gap. -/
theorem capEdge_ne_seg (hn : 3 ≤ n) (g : Fin n) (b : Bool) (r s : Fin n) :
    capEdge G R r s ≠ vertexSet G {segFst g b, segSnd g b} := fun h => by
  obtain ⟨v, hv⟩ := exists_vertexPair_eq (isPair_gap hn G g)
  have hmem : v ∈ vertexSet G {segFst g b, segSnd g b} := by
    cases b <;> simp [segFst, segSnd, hv]
  rw [← h, capEdge, mem_vertexSet, hv] at hmem
  simp [Prod.ext_iff] at hmem

section End

variable (hn : 3 ≤ n) (hR : R.IsRimOf G) (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)
  (he : e ∈ R.levelPts (sheetPts P) k) (hi : ¬ R.IsStart e ∧ ¬ R.IsEnd e)

include hn hR hrim he hi

/-- An end of a path of a page is on an edge in one triangle of the page. -/
theorem card_pageTris_end_le
    (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
      F ∈ (exterior G).complex.faces ∧ F.card = 3) :
    ((pageTris G k).filter ((sheetPos R P e).1 ⊆ ·)).card ≤ 1 := by
  obtain ⟨-, ⟨g, b, x, hx, -, hpos⟩ | ⟨s, l, -, h₁, h₂, hl, hcap, -⟩⟩ :=
    pageEnd_cases hn hR hrim he hi
  · rw [hpos, (mem_filter.1 hx).2]
    exact (binding_filter htri hn g b).le
  · obtain ⟨a₁, a₂, -⟩ := isPair_rim hn hR (p := (s, l)) h₁.le h₂.le
    obtain ⟨e₁, e₂⟩ := rim_eq_cap (G := G) h₁ h₂ (congrArg rowOf hl)
    rw [hcap]
    exact card_pageTris_cap_le htri hn (e₁ ▸ a₁) (e₂ ▸ a₂)

/-- An end adds up over the two halves of a gap. -/
theorem ite_seg_add (g : Fin n) :
    (if (ofLex (R.key e)).1 < 2 * (g.val : ℤ) + 1 then (1 : ZMod 2) else 0) +
        ((if (sheetPos R P e).1 = vertexSet G {segFst g false, segSnd g false} then 1 else 0) +
          if (sheetPos R P e).1 = vertexSet G {segFst g true, segSnd g true} then 1 else 0) =
      if (ofLex (R.key e)).1 < 2 * (g.val : ℤ) + 2 then 1 else 0 := by
  obtain ⟨-, ⟨g', b', x, hx, rfl, hpos⟩ | ⟨s, l, rfl, -, -, -, hcap, -⟩⟩ :=
    pageEnd_cases hn hR hrim he hi
  · have hon : ∀ b, x.1 = vertexSet G {segFst g b, segSnd g b} ↔ g' = g ∧ b' = b := fun b => by
      rw [(mem_filter.1 hx).2]
      exact ⟨seg_inj hn, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    simp only [hpos, hon, Rim.key, ofLex_toLex]
    by_cases hg : g' = g
    · subst hg
      cases b' <;> simp
    · have : g'.val ≠ g.val := fun e => hg (Fin.ext e)
      simp only [hg, false_and, if_false, add_zero]
      exact if_congr (by omega) rfl rfl
  · have hne : ∀ b, ¬ (sheetPos R P (.inr (s, l))).1 = vertexSet G {segFst g b, segSnd g b} :=
      fun b => hcap ▸ capEdge_ne_seg hn g b _ _
    simp only [hne, if_false, add_zero, Rim.key, ofLex_toLex]
    exact if_congr (by omega) rfl rfl

/-- An end adds up over the two edges at a column. -/
theorem ite_cap_add {d : Fin n}
    (hU : IsPair G ({.inl d}, {.inl d, .inr (rowOf k)}))
    (hT : ∀ g, g = d ∨ g = d - 1 → IsPair G ({.inl d}, pageFace (rowOf k) g)) :
    (if (ofLex (R.key e)).1 < 2 * (d.val : ℤ) then (1 : ZMod 2) else 0) +
        ((if (sheetPos R P e).1 = vertexSet G {({.inl d}, {.inl d, .inr (rowOf k)}),
            ({.inl d}, pageFace (rowOf k) (d - 1))} then 1 else 0) +
          if (sheetPos R P e).1 = vertexSet G {({.inl d}, {.inl d, .inr (rowOf k)}),
            ({.inl d}, pageFace (rowOf k) d)} then 1 else 0) =
      if (ofLex (R.key e)).1 < 2 * (d.val : ℤ) + 1 then 1 else 0 := by
  have hlt : ∀ g, g = d ∨ g = d - 1 →
      (({.inl d} : Finset (Vertex n)), ({.inl d, .inr (rowOf k)} : Finset (Vertex n))) <
        ({.inl d}, pageFace (rowOf k) g) := fun g hg => by
    refine lt_of_le_of_ne ⟨subset_rfl, ?_⟩ fun h => ?_
    · rcases hg with rfl | rfl <;> simp [pageFace, insert_subset_iff]
    · have := congrArg (fun u => (Prod.snd u).card) h
      simp only [card_pageFace hn, card_pair Sum.inl_ne_inr] at this
      omega
  obtain ⟨-, ⟨g', b', x, hx, rfl, hpos⟩ | ⟨s, l, rfl, h₁, h₂, hl, hcap, -⟩⟩ :=
    pageEnd_cases hn hR hrim he hi
  · have hne : ∀ g, (g = d ∨ g = d - 1) → ¬ x.1 = vertexSet G
          {({.inl d}, {.inl d, .inr (rowOf k)}), ({.inl d}, pageFace (rowOf k) g)} := by
      intro g hg e'
      rw [(mem_filter.1 hx).2] at e'
      obtain ⟨v, hv⟩ := exists_vertexPair_eq (isPair_gap hn G g')
      have hmem : v ∈ vertexSet G {segFst g' b', segSnd g' b'} := by
        cases b' <;> simp [segFst, segSnd, hv]
      rw [e', mem_vertexSet, hv] at hmem
      simp [Prod.ext_iff] at hmem
    simp only [hpos, hne _ (.inl rfl), hne _ (.inr rfl), if_false, add_zero, Rim.key, ofLex_toLex]
    exact if_congr (by omega) rfl rfl
  · obtain ⟨a₁, a₂, a₃⟩ := isPair_rim hn hR (p := (s, l)) h₁.le h₂.le
    obtain ⟨e₁, e₂⟩ := rim_eq_cap (G := G) h₁ h₂ (congrArg rowOf hl)
    rw [e₁] at a₁ a₃
    rw [e₂] at a₂ a₃
    have hon : ∀ g, (g = d ∨ g = d - 1) → ((sheetPos R P (.inr (s, l))).1 = vertexSet G
        {({.inl d}, {.inl d, .inr (rowOf k)}), ({.inl d}, pageFace (rowOf k) g)} ↔
          s = d ∧ sideGap G R s = g) := fun g hg => by
      rw [hcap]
      refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by subst h; rw [capEdge, h']⟩
      obtain ⟨hx, hy⟩ := vertexSet_pair_inj a₁ a₂ hU (hT g hg) a₃ (hlt g hg) h
      refine ⟨by simpa using congrArg Prod.fst hx, eq_of_pair_eq hn ?_⟩
      ext i
      simpa [pageFace] using Finset.ext_iff.1 (congrArg Prod.snd hy) (.inl i)
    simp only [hon _ (.inl rfl), hon _ (.inr rfl), Rim.key, ofLex_toLex]
    by_cases hs : s = d
    · subst hs
      have hside : sideGap G R s = s ∨ sideGap G R s = s - 1 :=
        eq_or_eq_of_mem_gap (by simpa using mem_gapFace_sideGap G R s)
      have hne := sub_one_ne hn s
      rcases hside with h | h <;> simp [h, hne, hne.symm]
    · have : s.val ≠ d.val := fun e => hs (Fin.ext e)
      simp only [hs, false_and, if_false, add_zero]
      exact if_congr (by omega) rfl rfl

/-- No end is at the column of an arc of the row. -/
theorem key_fst_ne_of_arc {d : Fin n}
    (hd : ({.inl d, .inr (rowOf k)} : Finset (Vertex n)) ∈ arcFaces G) :
    (ofLex (R.key e)).1 ≠ 2 * (d.val : ℤ) := fun h => by
  obtain ⟨-, ⟨g, b, x, -, rfl, -⟩ | ⟨s, l, rfl, h₁, h₂, hl, -, -⟩⟩ :=
    pageEnd_cases hn hR hrim he hi
  · simp only [Rim.key, ofLex_toLex] at h
    omega
  · simp only [Rim.key, ofLex_toLex] at h
    obtain rfl : s = d := Fin.ext (by omega)
    obtain ⟨e₁, -⟩ := rim_eq_cap (G := G) h₁ h₂ (congrArg rowOf hl)
    exact (e₁ ▸ (isPair_rim hn hR (p := (s, l)) h₁.le h₂.le).1).2.2.1 hd

end End

section Chain

variable (hn : 3 ≤ n) (hR : R.IsRimOf G)
  (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
    F ∈ (exterior G).complex.faces ∧ F.card = 3)
  (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)
  (hout : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ v ∈ e, (vertexPair G v).1 ≠ ∅) →
    e ∉ rimEdges G R → P.count e = 0)
  (hp : p ∈ R.levelPts (sheetPts P) k) (hp' : ¬ R.IsStart p ∧ ¬ R.IsEnd p)
  (hq : q ∈ R.levelPts (sheetPts P) k) (hq' : ¬ R.IsStart q ∧ ¬ R.IsEnd q)
  (hc : c ∈ P.chains) (hcs : ∀ F, F ∉ pageTris G k → ∀ z, c F z = 0)
  (hb : boundary (K := (exterior G).tetraComplex) c =
    Pi.single (sheetPos R P p) 1 + Pi.single (sheetPos R P q) 1)

include hn hR htri hrim hp hp' hq hq' hb in
/-- The boundary of the chain is on edges in one triangle of the page. -/
theorem card_le_one_of_boundary {z : Finset (Fin (exterior G).numVertices) × ℤ}
    (hz : boundary (K := (exterior G).tetraComplex) c z ≠ 0) :
    ((pageTris G k).filter (z.1 ⊆ ·)).card ≤ 1 := by
  classical
  rw [hb, Pi.add_apply, Pi.single_apply, Pi.single_apply] at hz
  by_cases h₁ : z = sheetPos R P p
  · rw [h₁]
    exact card_pageTris_end_le hn hR hrim hp hp' htri
  · by_cases h₂ : z = sheetPos R P q
    · rw [h₂]
      exact card_pageTris_end_le hn hR hrim hq hq' htri
    · simp [h₁, h₂] at hz

include hn hR htri hrim hout hp hp' hq hq' hc hcs hb in
/-- **The potential of a chain on a page**, with the ends before the places on the binding. -/
theorem exists_chainPotential :
    ∃ f : Finset (Vertex n) × Finset (Vertex n) → ZMod 2,
      (∀ x y, IsPair G x → IsPair G y → x < y → y.1 ⊆ x.2 → y.2.toRight ⊆ {rowOf k} →
        f y = f x + pageSum P k c x y) ∧
      (∀ g : Fin n, f ({.inl g}, gapFace g) = keyCount R p q (2 * (g.val : ℤ) + 1)) ∧
      ∀ g : Fin n, f ({.inl g}, pageFace (rowOf k) g) = keyCount R p q (2 * (g.val : ℤ) + 1) ∧
        f ({.inl (g + 1)}, pageFace (rowOf k) g) = keyCount R p q (2 * (g.val : ℤ) + 2) := by
  set r := rowOf k
  have hend := fun z (_ : z ∈ P.pts) hz =>
    card_le_one_of_boundary (z := z) hn hR htri hrim hp hp' hq hq' hb hz
  have hsec := fun g : Fin n => exists_sectorPotential (G := G) (r := r) hn
    (μ := pageSum P k c) (fun _ _ => pageSum_comm) (fun _ => pageSum_self)
    (fun a b d ha hb' hd => pageSum_triple hn htri hc hcs hend ha hb' hd) g
    (keyCount R p q (2 * (g.val : ℤ) + 1))
  choose F hF0 hF using hsec
  have hP := fun {e} (he : e ∈ R.levelPts (sheetPts P) k) hi => (pageEnd_cases hn hR hrim he hi).1
  have hcol : ∀ {g d : Fin n}, (d = g ∨ d = g + 1) → IsPair G ({.inl d}, pageFace r g) :=
    fun {g d} hd => ⟨.inr (singleton_mem_arcFaces G _), (isPair_pageFace hn G r g).2.1,
      (isPair_pageFace hn G r g).2.2.1, singleton_subset_iff.2 <| by
        rcases hd with rfl | rfl <;> simp [pageFace]⟩
  have hgapT : ∀ g, gapFace g ⊆ pageFace r g := fun g => subset_insert _ _
  have hnr : ∀ g s, (({.inl s} : Finset (Vertex n)),
      ({.inl s, .inr r} : Finset (Vertex n))).2 ≠ gapFace g := fun g s e => by
    have : (.inr r : Vertex n) ∈ gapFace g := e ▸ by simp
    simp at this
  have hrowT : ∀ g, (pageFace r g).toRight ⊆ {r} := fun g =>
    toRight_subset_of_pageFace subset_rfl
  have hcorner : ∀ {g d : Fin n}, (d = g ∨ d = g + 1) →
      F g ({.inl d}, pageFace r g) = F g ({.inl d}, gapFace g) := fun {g d} hd => by
    have hB := isPair_gap_column hn G hd
    have hlt : (({.inl d} : Finset (Vertex n)), gapFace g) < ({.inl d}, pageFace r g) :=
      lt_of_le_of_ne ⟨subset_rfl, hgapT g⟩ fun e => by
        have := congrArg (fun u => (Prod.snd u).card) e
        simp only [card_pageFace hn, card_gapFace hn] at this
        omega
    rw [hF g _ _ hB (hcol hd) hlt hB.2.2.2 subset_rfl, pageSum_eq_zero hn hout hR hB (hcol hd) hlt
      (singleton_ne_empty _) (hrowT g) (fun s e => hnr g s (congrArg Prod.snd e.symm)), add_zero]
  have hupper : ∀ g : Fin n,
      F g ({.inl (g + 1)}, gapFace g) = keyCount R p q (2 * (g.val : ℤ) + 2) := fun g => by
    have hlt : ∀ {d}, (d = g ∨ d = g + 1) →
        ((∅, gapFace g) : Finset (Vertex n) × Finset (Vertex n)) < ({.inl d}, gapFace g) :=
      fun _ => lt_of_le_of_ne ⟨empty_subset _, subset_rfl⟩ fun e => by
        simpa using congrArg Prod.fst e
    have h₀ := hF g _ _ (isPair_gap hn G g) (isPair_gap_column hn G (.inl rfl)) (hlt (.inl rfl))
      (singleton_subset_iff.2 (by simp)) (hgapT g)
    have h₁ := hF g _ _ (isPair_gap hn G g) (isPair_gap_column hn G (.inr rfl)) (hlt (.inr rfl))
      (singleton_subset_iff.2 (by simp)) (hgapT g)
    rw [hF0] at h₀
    have hs₀ := pageSum_eq_ends (x := segFst g false) (y := segSnd g false) hcs (hP hp hp')
      (hP hq hq') hb (binding_filter htri hn g false).le
    have hs₁ := pageSum_eq_ends (x := segFst g true) (y := segSnd g true) hcs (hP hp hp')
      (hP hq hq') hb (binding_filter htri hn g true).le
    rw [keyCount, ← ite_seg_add hn hR hrim hp hp' g, ← ite_seg_add hn hR hrim hq hq' g, h₁]
    rw [keyCount, pageSum_comm (x := (∅, gapFace g))] at h₀
    change _ = _ + pageSum P k c (segFst g false) (segSnd g false) at h₀
    change _ + pageSum P k c (segFst g true) (segSnd g true) = _
    rw [hs₀] at h₀
    rw [hs₁]
    generalize F g (∅, gapFace g) = A at h₀ ⊢
    generalize (if (ofLex (R.key p)).1 < 2 * (g.val : ℤ) + 1 then (1 : ZMod 2) else 0) = a,
      (if (ofLex (R.key q)).1 < 2 * (g.val : ℤ) + 1 then (1 : ZMod 2) else 0) = a' at h₀ ⊢
    generalize (if (sheetPos R P p).1 = vertexSet G {segFst g false, segSnd g false}
        then (1 : ZMod 2) else 0) = b,
      (if (sheetPos R P q).1 = vertexSet G {segFst g false, segSnd g false}
        then (1 : ZMod 2) else 0) = b' at h₀ ⊢
    generalize (if (sheetPos R P p).1 = vertexSet G {segFst g true, segSnd g true}
        then (1 : ZMod 2) else 0) = d,
      (if (sheetPos R P q).1 = vertexSet G {segFst g true, segSnd g true}
        then (1 : ZMod 2) else 0) = d' at h₀ ⊢
    revert A a a' b b' d d'
    decide
  have hagree : ∀ d, ({.inl d, .inr r} : Finset (Vertex n)) ∉ arcFaces G →
      F (d - 1) ({.inl d}, {.inl d, .inr r}) = F d ({.inl d}, {.inl d, .inr r}) := by
    intro d hd
    have hU : IsPair G ({.inl d}, {.inl d, .inr r}) :=
      ⟨.inr (singleton_mem_arcFaces G _), mem_joinFaces.2 ⟨insert_nonempty _ _, d, r, by
        simp [insert_subset_iff]⟩, hd, by simp⟩
    have hd' : d = d - 1 + 1 := (sub_add_cancel d 1).symm
    have hlt : ∀ g, (d = g ∨ d = g + 1) → (({.inl d} : Finset (Vertex n)),
        ({.inl d, .inr r} : Finset (Vertex n))) < ({.inl d}, pageFace r g) := fun g hg => by
      refine lt_of_le_of_ne ⟨subset_rfl, ?_⟩ fun h => ?_
      · rcases hg with rfl | rfl <;> simp [pageFace, insert_subset_iff]
      · have := congrArg (fun u => (Prod.snd u).card) h
        simp only [card_pageFace hn, card_pair Sum.inl_ne_inr] at this
        omega
    have hL := hF (d - 1) _ _ hU (hcol (.inr hd')) (hlt _ (.inr hd')) (by simp) subset_rfl
    have hR' := hF d _ _ hU (hcol (.inl rfl)) (hlt _ (.inl rfl)) (by simp) subset_rfl
    have hT : ∀ g, g = d ∨ g = d - 1 → IsPair G ({.inl d}, pageFace r g) := fun g hg => by
      rcases hg with rfl | rfl
      exacts [hcol (.inl rfl), hcol (.inr hd')]
    rw [hcorner (.inr hd'), pageSum_eq_ends hcs (hP hp hp') (hP hq hq') hb
      (card_pageTris_cap_le htri hn hU (hcol (.inr hd')))] at hL
    rw [hcorner (.inl rfl), hF0, pageSum_eq_ends hcs (hP hp hp') (hP hq hq') hb
      (card_pageTris_cap_le htri hn hU (hcol (.inl rfl)))] at hR'
    have hd2 : F (d - 1) ({.inl d}, gapFace (d - 1)) = keyCount R p q (2 * (d.val : ℤ)) := by
      have := hupper (d - 1)
      rwa [← keyCount_add_one, sub_add_cancel] at this
    rw [hd2, keyCount] at hL
    rw [keyCount, ← ite_cap_add hn hR hrim hp hp' hU hT,
      ← ite_cap_add hn hR hrim hq hq' hU hT] at hR'
    generalize F (d - 1) ({.inl d}, {.inl d, .inr r}) = A at hL ⊢
    generalize F d ({.inl d}, {.inl d, .inr r}) = B at hR' ⊢
    generalize (if (ofLex (R.key p)).1 < 2 * (d.val : ℤ) then (1 : ZMod 2) else 0) = a,
      (if (ofLex (R.key q)).1 < 2 * (d.val : ℤ) then (1 : ZMod 2) else 0) = a' at hL hR'
    generalize (if (sheetPos R P p).1 = vertexSet G
        {({.inl d}, {.inl d, .inr r}), ({.inl d}, pageFace r (d - 1))}
        then (1 : ZMod 2) else 0) = b,
      (if (sheetPos R P q).1 = vertexSet G
        {({.inl d}, {.inl d, .inr r}), ({.inl d}, pageFace r (d - 1))}
        then (1 : ZMod 2) else 0) = b' at hL hR'
    generalize (if (sheetPos R P p).1 = vertexSet G
        {({.inl d}, {.inl d, .inr r}), ({.inl d}, pageFace r d)}
        then (1 : ZMod 2) else 0) = e₁,
      (if (sheetPos R P q).1 = vertexSet G
        {({.inl d}, {.inl d, .inr r}), ({.inl d}, pageFace r d)}
        then (1 : ZMod 2) else 0) = e₁' at hR'
    revert A B a a' b b' e₁ e₁'
    decide
  obtain ⟨f, hf⟩ := exists_pagePotential hn hF hagree
  refine ⟨f, fun x y hx hy hlt hcr hk => ?_, fun g => ?_, fun g => ⟨?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := exists_subset_pageFace hy hk
    rw [hf g y hy hg, hf g x hx (hlt.le.2.trans hg)]
    exact hF g x y hx hy hlt hcr hg
  · rw [hf g _ (isPair_gap_column hn G (.inl rfl)) (hgapT g)]
    exact hF0 g
  · rw [hf g _ (hcol (.inl rfl)) subset_rfl, hcorner (.inl rfl), hF0]
  · rw [hf g _ (hcol (.inr rfl)) subset_rfl, hcorner (.inr rfl), hupper]

include hn hR htri hrim hout hp hp' hq hq' hc hcs hb in
/-- The two columns of the arc of a row have as many ends before them. -/
theorem keyCount_eq_of_arc {a b : Fin n} (hab : a ≠ b)
    (harc : ∀ d, ({.inl d, .inr (rowOf k)} : Finset (Vertex n)) ∈ arcFaces G ↔ d = a ∨ d = b) :
    keyCount R p q (2 * (a.val : ℤ)) = keyCount R p q (2 * (b.val : ℤ)) := by
  obtain ⟨f, hf, -, hcorner⟩ := exists_chainPotential hn hR htri hrim hout hp hp' hq hq' hc hcs hb
  set r := rowOf k
  have hC : ∀ g, IsPair G ({.inr r}, pageFace r g) := fun g =>
    ⟨.inr (singleton_mem_arcFaces G _), (isPair_pageFace hn G r g).2.1,
      (isPair_pageFace hn G r g).2.2.1, by simp [pageFace]⟩
  have hrowT : ∀ g, (pageFace r g).toRight ⊆ {r} := fun g =>
    toRight_subset_of_pageFace subset_rfl
  have hzero : ∀ {x y}, IsPair G x → IsPair G y → x < y → y.1 ⊆ x.2 → x.1 ≠ ∅ →
      y.2.toRight ⊆ {r} → (∀ s, x ≠ ({.inl s}, {.inl s, .inr r})) → f y = f x :=
    fun hx hy hlt hcr hne hk hnot => by
      rw [hf _ _ hx hy hlt hcr hk, pageSum_eq_zero hn hout hR hx hy hlt hne hk hnot, add_zero]
  have hnotT : ∀ {g s} {a₀ : Finset (Vertex n)},
      (a₀, pageFace r g) ≠ (({.inl s} : Finset (Vertex n)),
        ({.inl s, .inr r} : Finset (Vertex n))) := fun {g s a₀} e => by
    have := congrArg (fun u => (Prod.snd u).card) e
    simp only [card_pageFace hn, card_pair Sum.inl_ne_inr] at this
    omega
  -- at the two columns of the arc
  have hside : ∀ d, (d = a ∨ d = b) → ∀ g, (d = g ∨ d = g + 1) →
      f ({.inr r}, pageFace r g) = f ({.inl d}, pageFace r g) := by
    intro d hd g hg
    have hd' := (harc d).2 hd
    have hsub : ({.inl d, .inr r} : Finset (Vertex n)) ⊆ pageFace r g := by
      rcases hg with rfl | rfl <;> simp [pageFace, insert_subset_iff]
    have hA : IsPair G ({.inl d, .inr r}, pageFace r g) :=
      ⟨.inr hd', (isPair_pageFace hn G r g).2.1, (isPair_pageFace hn G r g).2.2.1, hsub⟩
    have hD : IsPair G ({.inl d}, pageFace r g) :=
      ⟨.inr (singleton_mem_arcFaces G _), (isPair_pageFace hn G r g).2.1,
        (isPair_pageFace hn G r g).2.2.1, singleton_subset_iff.2 (hsub (by simp))⟩
    have hlt : ∀ v ∈ ({.inl d, .inr r} : Finset (Vertex n)),
        (({v} : Finset (Vertex n)), pageFace r g) < ({.inl d, .inr r}, pageFace r g) :=
      fun v hv => lt_of_le_of_ne ⟨singleton_subset_iff.2 hv, subset_rfl⟩ fun e => by
        have := congrArg (fun u => (Prod.fst u).card) e
        simp at this
    rw [← hzero (hC g) hA (hlt _ (by simp)) hsub (singleton_ne_empty _) (hrowT g) fun _ => hnotT,
      ← hzero hD hA (hlt _ (by simp)) hsub (singleton_ne_empty _) (hrowT g) fun _ => hnotT]
  have hends : ∀ d, (d = a ∨ d = b) →
      keyCount R p q (2 * (d.val : ℤ) + 1) = keyCount R p q (2 * (d.val : ℤ)) := fun d hd => by
    have h₁ := key_fst_ne_of_arc hn hR hrim hp hp' ((harc d).2 hd)
    have h₂ := key_fst_ne_of_arc hn hR hrim hq hq' ((harc d).2 hd)
    unfold keyCount
    congr 1 <;> exact if_congr (by omega) rfl rfl
  suffices h : ∀ i : ℕ, ∀ g : Fin n, (g - a).val = i → i < (b - a).val →
      f ({.inr r}, pageFace r g) = keyCount R p q (2 * (a.val : ℤ)) by
    have hb0 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hval : (b - a).val ≠ 0 := fun e => hb0 (Fin.ext (by simpa using e))
    have hlast := h _ (b - 1) rfl (by
      rw [sub_right_comm, Fin.val_sub_one_of_ne_zero hb0]
      omega)
    rw [hside b (.inr rfl) (b - 1) (.inr (sub_add_cancel b 1).symm)] at hlast
    have := (hcorner (b - 1)).2
    rw [sub_add_cancel, ← keyCount_add_one, sub_add_cancel] at this
    exact (this.symm.trans hlast).symm
  intro i
  induction i with
  | zero =>
    intro g hg _
    rw [sub_eq_zero.1 (Fin.ext (by simpa using hg) : g - a = 0),
      hside a (.inl rfl) a (.inl rfl), (hcorner a).1, hends a (.inl rfl)]
  | succ i ih =>
    intro g hg hib
    have h0 : g - a ≠ 0 := fun h => by simp [h] at hg
    have hnarc : ({.inl g, .inr r} : Finset (Vertex n)) ∉ arcFaces G := fun h => by
      rcases (harc g).1 h with rfl | rfl
      · simp at hg
      · omega
    have hU : IsPair G ({.inr r}, {.inl g, .inr r}) :=
      ⟨.inr (singleton_mem_arcFaces G _), mem_joinFaces.2 ⟨insert_nonempty _ _, g, r, by
        simp [insert_subset_iff]⟩, hnarc, by simp⟩
    have step : ∀ g', (g = g' ∨ g = g' + 1) →
        f ({.inr r}, pageFace r g') = f ({.inr r}, {.inl g, .inr r}) := fun g' hg' => by
      refine hzero hU (hC g') (lt_of_le_of_ne ⟨subset_rfl, ?_⟩ fun e => ?_) (by simp)
        (singleton_ne_empty _) (hrowT g') fun s e => by simpa using congrArg Prod.fst e
      · rcases hg' with rfl | rfl <;> simp [pageFace, insert_subset_iff]
      · have := congrArg (fun u => (Prod.snd u).card) e
        simp only [card_pageFace hn, card_pair Sum.inl_ne_inr] at this
        omega
    rw [step g (.inl rfl), ← step (g - 1) (.inr (sub_add_cancel g 1).symm)]
    refine ih (g - 1) ?_ (by omega)
    rw [sub_right_comm, Fin.val_sub_one_of_ne_zero h0]
    omega

end Chain

end LowDimensionalTopology.GridJoin
