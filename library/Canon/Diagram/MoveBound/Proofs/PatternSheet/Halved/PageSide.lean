/-
The side of a chord in a page of the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PagePotential
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Potential

/-!
# The side of a chord in a page

A chain in a page between two inner points of its level gives every point of the page a side, the
same at both ends of an arc outside the chain.  An inner point of the level has the side that its
place along the binding gives, and the two ends of an arc of the level lie on one side.  So the
chords read from the paths of a page do not cross.

## Main results

* `LowDimensionalTopology.GridJoin.exists_pageSide`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern LowDimensionalTopology.Matching Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {P : (exterior G).tetraComplex.Pattern} {k : ZMod n} {p q r : Point n}
  {c : Finset (Fin (exterior G).numVertices) → Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2}

section Place

variable {g : Fin n} {b b' : Bool} {x y : Finset (Fin (exterior G).numVertices) × ℤ}

/-- Along a half of a gap the places follow the pattern, in one sense or the other. -/
theorem segPlace_lt_iff {u v : Fin (exterior G).numVertices} (hu : vertexPair G u = segFst g b)
    (hv : vertexPair G v = segSnd g b) :
    segPlace P g b y < segPlace P g b x ↔ if u < v then y.2 < x.2 else x.2 < y.2 := by
  have h : (∀ a ∈ vertexSet G {segFst g b}, ∀ d ∈ vertexSet G {segSnd g b}, a < d) ↔ u < v := by
    refine ⟨fun h => h u (by simp [hu]) v (by simp [hv]), fun h a ha d hd => ?_⟩
    simp only [mem_vertexSet, mem_singleton] at ha hd
    rwa [vertexPair_injective G (ha.trans hu.symm), vertexPair_injective G (hd.trans hv.symm)]
  simp only [segPlace, h]
  split_ifs <;> omega

/-- The places on the first half of a gap come before those on the second. -/
theorem segPlace_false_lt_true (hy : y ∈ segPts P g false) (hx : x ∈ segPts P g true) :
    segPlace P g false y < segPlace P g true x := by
  have h₁ := le_sup (f := fun y => y.2.natAbs) (mem_filter.1 hy).1
  have h₂ := le_sup (f := fun y => y.2.natAbs) (mem_filter.1 hx).1
  simp only [segPlace, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> omega

end Place

variable (hn : 3 ≤ n) (hR : R.IsRimOf G)
  (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
    F ∈ (exterior G).complex.faces ∧ F.card = 3)
  (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)

include hn hR hrim

/-- An end comes before a point on the binding when it is before the gap, on the first half before
the second, or before it on its half. -/
theorem ite_key_inl (hp : p ∈ R.levelPts (sheetPts P) k) (hp' : ¬ R.IsStart p ∧ ¬ R.IsEnd p)
    {g : Fin n} {b : Bool} {x : Finset (Fin (exterior G).numVertices) × ℤ}
    (hx : x ∈ segPts P g b) :
    (if R.key p < R.key (.inl (g, segPlace P g b x)) then (1 : ZMod 2) else 0) =
      (if (ofLex (R.key p)).1 < 2 * (g.val : ℤ) + 1 then 1 else 0) +
        (if b = true ∧ (sheetPos R P p).1 = vertexSet G {segFst g false, segSnd g false}
          then 1 else 0) +
        if (sheetPos R P p).1 = vertexSet G {segFst g b, segSnd g b} ∧
          segPlace P g b (sheetPos R P p) < segPlace P g b x then 1 else 0 := by
  obtain ⟨-, ⟨g', b', y, hy, rfl, hpos⟩ | ⟨s, l, rfl, -, -, -, hcap, -⟩⟩ :=
    pageEnd_cases hn hR hrim hp hp'
  · have hon : ∀ b, y.1 = vertexSet G {segFst g b, segSnd g b} ↔ g' = g ∧ b' = b := fun b => by
      rw [(mem_filter.1 hy).2]
      exact ⟨seg_inj hn, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    simp only [hpos, hon, Rim.key, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
    by_cases hg : g' = g
    · subst hg
      cases b <;> cases b'
      · simp
      · simp [(segPlace_false_lt_true hx hy).not_gt]
      · simp [segPlace_false_lt_true hy hx]
      · simp
    · have : g'.val ≠ g.val := fun e => hg (Fin.ext e)
      simp only [hg, false_and, and_false, if_false, add_zero]
      exact if_congr ⟨fun h => by omega, fun h => .inl (by omega)⟩ rfl rfl
  · have hne : ∀ b, ¬ (sheetPos R P (.inr (s, l))).1 = vertexSet G {segFst g b, segSnd g b} :=
      fun b => hcap ▸ capEdge_ne_seg hn g b _ _
    simp only [hne, false_and, and_false, if_false, add_zero, Rim.key, ofLex_toLex,
      Prod.Lex.toLex_lt_toLex]
    exact if_congr ⟨fun h => by omega, fun h => .inl (by omega)⟩ rfl rfl

/-- At a column only the cap of one level is on the level. -/
theorem key_fst_ne_of_inr (hp : p ∈ R.levelPts (sheetPts P) k)
    (hp' : ¬ R.IsStart p ∧ ¬ R.IsEnd p) {s : Fin n} {l : ℤ} (h₁ : R.lo s ≤ l) (h₂ : l ≤ R.hi s)
    (hl : (l : ZMod n) = k) (hne : p ≠ .inr (s, l)) : (ofLex (R.key p)).1 ≠ 2 * (s.val : ℤ) := by
  intro h
  obtain ⟨-, ⟨g, b, y, -, rfl, -⟩ | ⟨s', l', rfl, h₁', h₂', hl', -, -⟩⟩ :=
    pageEnd_cases hn hR hrim hp hp'
  · simp only [Rim.key, ofLex_toLex] at h
    omega
  · simp only [Rim.key, ofLex_toLex] at h
    obtain rfl : s' = s := Fin.ext (by omega)
    exact hne (by rw [eq_of_intCast_eq hR ⟨h₁'.le, h₂'.le⟩ ⟨h₁, h₂⟩ (hl'.trans hl.symm)])

include htri in
/-- **The side of a chord in a page.** -/
theorem exists_pageSide
    (hout : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ v ∈ e, (vertexPair G v).1 ≠ ∅) →
      e ∉ rimEdges G R → P.count e = 0)
    (hp : p ∈ R.levelPts (sheetPts P) k) (hp' : ¬ R.IsStart p ∧ ¬ R.IsEnd p)
    (hq : q ∈ R.levelPts (sheetPts P) k) (hq' : ¬ R.IsStart q ∧ ¬ R.IsEnd q)
    (hc : c ∈ P.chains) (hcs : ∀ F, F ∉ pageTris G k → ∀ x, c F x = 0)
    (hb : boundary (K := (exterior G).tetraComplex) c =
      Pi.single (sheetPos R P p) 1 + Pi.single (sheetPos R P q) 1) :
    ∃ σ : Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2,
      (∀ F ∈ pageTris G k, ∀ x, P.IsIncidence F x → c F x = 0 → σ (P.partner F x) = σ x) ∧
      (∀ r ∈ R.levelPts (sheetPts P) k, ¬ R.IsStart r ∧ ¬ R.IsEnd r → r ≠ p → r ≠ q →
        σ (sheetPos R P r) =
          (if R.key p < R.key r then 1 else 0) + if R.key q < R.key r then 1 else 0) ∧
      ∀ s, ((R.lo s : ZMod n) = k →
          R.side p q (R.startPt s) = R.side p q (R.startPt (R.loMate s))) ∧
        ((R.hi s : ZMod n) = k →
          R.side p q (R.endPt s) = R.side p q (R.endPt (R.hiMate s))) := by
  classical
  obtain ⟨f, hf, hfB, hfT⟩ :=
    exists_chainPotential hn hR htri hrim hout hp hp' hq hq' hc hcs hb
  have hend := fun z (_ : z ∈ P.pts) hz =>
    card_le_one_of_boundary (z := z) hn hR htri hrim hp hp' hq hq' hb hz
  have hP : ∀ {e : Point n}, e ∈ R.levelPts (sheetPts P) k → ¬ R.IsStart e ∧ ¬ R.IsEnd e →
      sheetPos R P e ∈ P.pts := fun he hi => (pageEnd_cases hn hR hrim he hi).1
  let σ : Finset (Fin (exterior G).numVertices) × ℤ → ZMod 2 := fun z =>
    if h : z.1.Nonempty then f (vertexPair G (z.1.min' h)) +
      ∑ w ∈ P.pts with w.1 = z.1 ∧ w.2 < z.2, pageValue G k c w else 0
  have hσ : ∀ {z u v}, u < v → z.1 = ({u, v} : Finset _) → σ z = f (vertexPair G u) +
      ∑ w ∈ P.pts with w.1 = z.1 ∧ w.2 < z.2, pageValue G k c w := by
    intro z u v huv he
    have hne : z.1.Nonempty := he ▸ insert_nonempty _ _
    have hmin : z.1.min' hne = u := le_antisymm (min'_le _ u (he ▸ mem_insert_self _ _))
      (le_min' _ _ _ fun w hw => by
        rw [he, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        exacts [le_rfl, huv.le])
    simp only [σ, dif_pos hne, hmin]
  have hpair : ∀ {u v}, vertexSet G {vertexPair G u, vertexPair G v} =
      ({u, v} : Finset (Fin (exterior G).numVertices)) := fun {u v} => by
    rw [← vertexSet_image (G := G) {u, v}]
    simp
  -- the potential on the sides of a triangle of the page
  have hfF : ∀ F ∈ pageTris G k, ∀ u ∈ F, ∀ v ∈ F, u < v → f (vertexPair G v) =
      f (vertexPair G u) + ∑ z ∈ P.pts with z.1 = {u, v}, c F z := by
    intro F hF u hu v hv huv
    obtain ⟨-, hch, hcr⟩ := mem_faces_exterior.1 ((htri F).1 (mem_pageTris.1 hF).1).1
    have hsum : ∑ z ∈ P.pts with z.1 = ({u, v} : Finset _), c F z =
        pageSum P k c (vertexPair G u) (vertexPair G v) := by
      rw [pageSum, hpair]
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hz, he⟩ := mem_filter.1 hz
      exact chain_eq_pageValue htri hn hcs hend hF hz
        (he ▸ by simp [insert_subset_iff, hu, hv])
    have hne := (vertexPair_injective G).ne huv.ne
    rcases hch.total (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv) with h | h
    · rw [hf _ _ (isPair_vertexPair G u) (isPair_vertexPair G v) (lt_of_le_of_ne h hne)
        (hcr v hv u hu) ((mem_pageTris.1 hF).2 v hv), hsum]
    · rw [hf _ _ (isPair_vertexPair G v) (isPair_vertexPair G u) (lt_of_le_of_ne h hne.symm)
        (hcr u hu v hv) ((mem_pageTris.1 hF).2 u hu), hsum,
        pageSum_comm (x := vertexPair G u)]
      generalize f (vertexPair G v) = A,
        pageSum P k c (vertexPair G v) (vertexPair G u) = B
      revert A B
      decide
  refine ⟨σ, fun F hF x hx hcx => ?_, fun r hr hr' hrp hrq => ?_, fun s => ⟨fun hs => ?_,
    fun hs => ?_⟩⟩
  · -- the ends of an arc outside the chain
    obtain ⟨hFt, hxp, hxF⟩ := hx
    have hsorted : ∀ z ∈ P.pts, ∃ u v, u < v ∧ z.1 = ({u, v} : Finset _) := fun z hz => by
      obtain ⟨_, -, -, h2⟩ := (exterior G).tetraComplex.mem_edges.1 (P.mem_edges z hz)
      obtain ⟨u, v, huv, he⟩ := card_eq_two.1 h2
      rcases huv.lt_or_gt with h | h
      exacts [⟨u, v, h, he⟩, ⟨v, u, h, he.trans (pair_comm u v)⟩]
    have hyp := P.partner_mem F hFt x hxp hxF
    have hyF := P.partner_subset F hFt x hxp hxF
    obtain ⟨u, v, huv, he⟩ := hsorted x hxp
    obtain ⟨u', v', huv', he'⟩ := hsorted _ hyp
    have hm : ∀ z : Finset (Fin (exterior G).numVertices) × ℤ, z.1 ⊆ F →
        ∑ w ∈ P.pts with w.1 = z.1 ∧ w.2 < z.2, pageValue G k c w =
          ∑ w ∈ P.pts with w.1 = z.1 ∧ w.2 < z.2, c F w := fun z hzF =>
      sum_congr rfl fun w hw => by
        obtain ⟨hw, hwe, -⟩ := mem_filter.1 hw
        exact (chain_eq_pageValue htri hn hcs hend hF hw (hwe ▸ hzF)).symm
    rw [hσ huv he, hσ huv' he', hm x hxF, hm _ hyF]
    exact (chainSide_partner_eq hc ⟨hFt, hxp, hxF⟩ hcx (fun a => f (vertexPair G a))
      (fun a ha d hd had => hfF F hF a ha d hd had) huv he huv' he').symm
  · -- the inner points of the level
    obtain ⟨hxp, hr''⟩ := pageEnd_cases hn hR hrim hr hr'
    have hinj := sheetPos_injOn hrim hn hR (P := P)
    have hxa : sheetPos R P r ≠ sheetPos R P p := fun e => hrp (hinj ⟨k, hr⟩ ⟨k, hp⟩ e)
    have hxb : sheetPos R P r ≠ sheetPos R P q := fun e => hrq (hinj ⟨k, hr⟩ ⟨k, hq⟩ e)
    have hcard := card_pageTris_end_le hn hR hrim hr hr' htri
    have hsumlt : ∑ w ∈ P.pts with w.1 = (sheetPos R P r).1 ∧ w.2 < (sheetPos R P r).2,
          pageValue G k c w =
        (if (sheetPos R P p).1 = (sheetPos R P r).1 ∧ (sheetPos R P p).2 < (sheetPos R P r).2
          then 1 else 0) +
        if (sheetPos R P q).1 = (sheetPos R P r).1 ∧ (sheetPos R P q).2 < (sheetPos R P r).2
          then 1 else 0 := by
      have hz : ∀ w ∈ P.pts.filter (fun w =>
          w.1 = (sheetPos R P r).1 ∧ w.2 < (sheetPos R P r).2), pageValue G k c w =
            (if w = sheetPos R P p then 1 else 0) + if w = sheetPos R P q then 1 else 0 :=
        fun w hw => by
          rw [pageValue_eq_boundary hcs ((mem_filter.1 hw).2.1 ▸ hcard), hb, Pi.add_apply,
            Pi.single_apply, Pi.single_apply]
      rw [sum_congr rfl hz, sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp [hP hp hp', hP hq hq']
    rcases hr'' with ⟨g, b, x, hx, rfl, hpos⟩ | ⟨s, l, rfl, h₁, h₂, hl, hcap, hmem⟩
    · -- on the binding
      have hxe : x.1 = vertexSet G {segFst g b, segSnd g b} := (mem_filter.1 hx).2
      obtain ⟨iA, iB, -⟩ := isPair_seg hn G g b
      obtain ⟨u, hu⟩ := exists_vertexPair_eq iA
      obtain ⟨v, hv⟩ := exists_vertexPair_eq iB
      have huv : x.1 = ({u, v} : Finset _) := by rw [hxe, ← hu, ← hv, hpair]
      have hgapr : (gapFace g).toRight ⊆ {rowOf k} := fun i hi => by simp [gapFace] at hi
      have hstep : ∀ {d}, (d = g ∨ d = g + 1) → f ({.inl d}, gapFace g) =
          f (∅, gapFace g) + pageSum P k c (∅, gapFace g) ({.inl d}, gapFace g) := fun hd =>
        hf _ _ (isPair_gap hn G g) (isPair_gap_column hn G hd)
          (lt_of_le_of_ne ⟨empty_subset _, subset_rfl⟩ fun e => by
            simpa using congrArg Prod.fst e)
          (singleton_subset_iff.2 (by rcases hd with rfl | rfl <;> simp)) hgapr
      have hends := fun b => pageSum_eq_ends (x := segFst g b) (y := segSnd g b) hcs (hP hp hp')
        (hP hq hq') hb (binding_filter htri hn g b).le
      have hfA : f (segFst g b) = keyCount R p q (2 * (g.val : ℤ) + 1) +
          if b = true then pageSum P k c (segFst g false) (segSnd g false) else 0 := by
        cases b
        · simpa [segFst] using hfB g
        · have h := hstep (d := g) (.inl rfl)
          rw [hfB, pageSum_comm] at h
          simp only [segFst, segSnd, if_true, cond_true, cond_false] at h ⊢
          rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hfB' : f (segSnd g b) =
          f (segFst g b) + pageSum P k c (segFst g b) (segSnd g b) := by
        cases b
        · have h := hstep (d := g) (.inl rfl)
          simp only [segFst, segSnd, cond_false]
          rw [h, pageSum_comm (x := ({.inl g}, gapFace g)), add_assoc, CharTwo.add_self_eq_zero,
            add_zero]
        · simpa [segFst, segSnd] using hstep (d := g + 1) (.inr rfl)
      have hdiff : ∀ {e : Point n}, x ≠ sheetPos R P e →
          (sheetPos R P e).1 = vertexSet G {segFst g b, segSnd g b} →
          (sheetPos R P e).2 ≠ x.2 := fun {e} hne h h2 =>
        hne (Prod.ext (hxe.trans h.symm) h2.symm)
      rw [hpos] at hsumlt ⊢
      rw [hxe] at hsumlt
      rw [ite_key_inl hn hR hrim hp hp' hx, ite_key_inl hn hR hrim hq hq' hx]
      simp only [segPlace_lt_iff hu hv]
      have hflag : ∀ e : Point n, (if b = true ∧
          (sheetPos R P e).1 = vertexSet G {segFst g false, segSnd g false}
            then (1 : ZMod 2) else 0) =
          if b = true then (if (sheetPos R P e).1 = vertexSet G {segFst g false, segSnd g false}
            then 1 else 0) else 0 := fun e => by cases b <;> simp
      rw [hflag, hflag]
      rcases lt_or_gt_of_ne (fun e : u = v => (isPair_seg hn G g b).2.2 (by rw [← hu, e, hv]))
        with h | h
      · rw [hσ h huv, hu, hfA, keyCount, hxe, hsumlt, hends false]
        simp only [h, if_true]
        cases b <;> simp <;> ring
      · rw [hσ h (huv.trans (pair_comm u v)), hv, hfB', hfA, keyCount, hxe, hsumlt, hends false,
          hends b]
        simp only [h.not_gt, if_false]
        have hflip : ∀ {e : Point n}, x ≠ sheetPos R P e →
            (if (sheetPos R P e).1 = vertexSet G {segFst g b, segSnd g b} ∧
              x.2 < (sheetPos R P e).2 then (1 : ZMod 2) else 0) =
            (if (sheetPos R P e).1 = vertexSet G {segFst g b, segSnd g b} then 1 else 0) +
              if (sheetPos R P e).1 = vertexSet G {segFst g b, segSnd g b} ∧
                (sheetPos R P e).2 < x.2 then 1 else 0 := fun {e} hne => by
          by_cases hon : (sheetPos R P e).1 = vertexSet G {segFst g b, segSnd g b}
          · have := hdiff hne hon
            rcases this.lt_or_gt with h' | h' <;>
              simp [hon, h', h'.not_gt, CharTwo.add_self_eq_zero]
          · simp [hon]
        rw [hflip (e := p) (hpos ▸ hxa), hflip (e := q) (hpos ▸ hxb)]
        cases b <;> simp <;> ring
    · -- at a cap
      have hone : ∀ {e : Point n}, e ∈ R.levelPts (sheetPts P) k →
          ¬ R.IsStart e ∧ ¬ R.IsEnd e → sheetPos R P (.inr (s, l)) ≠ sheetPos R P e →
          (sheetPos R P e).1 ≠ (sheetPos R P (.inr (s, l))).1 := fun {e} he hi hne h => by
        obtain ⟨z, hz⟩ := card_eq_one.1 (hrim _ hmem)
        have e₁ := hz ▸ mem_filter.2 ⟨hP hr hr', hcap⟩
        have e₂ := hz ▸ mem_filter.2 ⟨hP he hi, h.trans hcap⟩
        exact hne ((mem_singleton.1 e₁).trans (mem_singleton.1 e₂).symm)
      have ha₁ := hone hp hp' hxa
      have hb₁ := hone hq hq' hxb
      obtain ⟨i₁, i₂, i₃⟩ := isPair_rim hn hR (p := (s, l)) h₁.le h₂.le
      obtain ⟨e₁, e₂⟩ := rim_eq_cap (G := G) h₁ h₂ (congrArg rowOf hl)
      rw [e₁] at i₁ i₃
      rw [e₂] at i₂ i₃
      obtain ⟨u, hu⟩ := exists_vertexPair_eq i₁
      obtain ⟨v, hv⟩ := exists_vertexPair_eq i₂
      have huv : (sheetPos R P (.inr (s, l))).1 = ({u, v} : Finset _) := by
        rw [hcap, capEdge, ← hu, ← hv, hpair]
      have hsame : f (vertexPair G v) = f (vertexPair G u) := by
        rw [hu, hv, hf _ _ i₁ i₂ i₃ (by simp) (toRight_subset_of_pageFace subset_rfl),
          pageSum_eq_ends hcs (hP hp hp') (hP hq hq') hb
            (card_pageTris_cap_le htri hn i₁ i₂)]
        rw [show vertexSet G {(({.inl s} : Finset (Vertex n)),
              ({.inl s, .inr (rowOf k)} : Finset (Vertex n))),
            ({.inl s}, pageFace (rowOf k) (sideGap G R s))} = (sheetPos R P (.inr (s, l))).1
          from hcap.symm]
        simp [ha₁, hb₁]
      have k₁ := key_fst_ne_of_inr hn hR hrim hp hp' h₁.le h₂.le hl (Ne.symm hrp)
      have k₂ := key_fst_ne_of_inr hn hR hrim hq hq' h₁.le h₂.le hl (Ne.symm hrq)
      have hfy : f (vertexPair G v) = keyCount R p q (2 * (s.val : ℤ)) := by
        rw [hv]
        rcases eq_or_eq_of_mem_gap (c := s) (s := sideGap G R s)
          (by simpa using mem_gapFace_sideGap G R s) with h | h <;> rw [h]
        · rw [(hfT s).1]
          unfold keyCount
          congr 1 <;> exact if_congr (by omega) rfl rfl
        · have := (hfT (s - 1)).2
          rwa [sub_add_cancel, ← keyCount_add_one, sub_add_cancel] at this
      have hσx : σ (sheetPos R P (.inr (s, l))) = keyCount R p q (2 * (s.val : ℤ)) := by
        have hne : u ≠ v := fun e => i₃.ne (by rw [← hu, e, hv])
        rcases hne.lt_or_gt with h | h
        · rw [hσ h huv, hsumlt, ← hsame, hfy]
          simp [ha₁, hb₁]
        · rw [hσ h (huv.trans (pair_comm u v)), hsumlt, hfy]
          simp [ha₁, hb₁]
      rw [hσx, keyCount]
      congr 1
      all_goals
        refine if_congr ?_ rfl rfl
        rw [Prod.Lex.lt_iff]
        simp only [Rim.key, ofLex_toLex] at k₁ k₂ ⊢
        omega
  all_goals
    have hcol : ∀ (a : Fin n) (i : ℤ),
        ({.inl a, .inr (rowOf k)} : Finset (Vertex n)) ∈ arcFaces G →
        R.side p q (.inr (a, i)) =
          (decide ((ofLex (R.key p)).1 < 2 * (a.val : ℤ)) !=
            decide ((ofLex (R.key q)).1 < 2 * (a.val : ℤ))) := fun a i ha => by
      have k₁ := key_fst_ne_of_arc hn hR hrim hp hp' ha
      have k₂ := key_fst_ne_of_arc hn hR hrim hq hq' ha
      have key : ∀ e : Point n, (ofLex (R.key e)).1 ≠ 2 * (a.val : ℤ) →
          (R.key e < R.key (.inr (a, i)) ↔ (ofLex (R.key e)).1 < 2 * (a.val : ℤ)) := fun e he => by
        rw [Prod.Lex.lt_iff]
        simp only [Rim.key, ofLex_toLex] at he ⊢
        omega
      simp only [Rim.side, key p k₁, key q k₂]
    have hbool : ∀ (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D],
        ((if A then (1 : ZMod 2) else 0) + (if B then 1 else 0) =
          (if C then 1 else 0) + if D then 1 else 0) →
        (decide A != decide B) = (decide C != decide D) := fun A B C D _ _ _ _ => by
      by_cases A <;> by_cases B <;> by_cases C <;> by_cases D <;> simp [*]
    have harcs : ∀ d : Fin n, ({.inl d, .inr (rowOf k)} : Finset (Vertex n)) ∈ arcFaces G ↔
        (R.lo d : ZMod n) = k ∨ (R.hi d : ZMod n) = k := fun d => by
      rw [mem_arcFaces_pair_iff hR, rowOf_injective.eq_iff, rowOf_injective.eq_iff]
      exact or_congr eq_comm eq_comm
  · have harc : ∀ d, ({.inl d, .inr (rowOf k)} : Finset (Vertex n)) ∈ arcFaces G ↔
        d = s ∨ d = R.loMate s := fun d => by
      rw [harcs]
      refine ⟨fun h => ?_, fun h => .inl ?_⟩
      · rcases h with h | h
        · exact R.eq_or_eq_of_lo s d (h.trans hs.symm)
        · exact absurd (hs.trans h.symm) (R.lo_ne_hi s d)
      · rcases h with rfl | rfl
        exacts [hs, (R.lo_loMate s).trans hs]
    rw [Rim.startPt, Rim.startPt, hcol _ _ ((harc _).2 (.inl rfl)),
      hcol _ _ ((harc _).2 (.inr rfl))]
    exact hbool _ _ _ _ (keyCount_eq_of_arc hn hR htri hrim hout hp hp' hq hq' hc hcs hb
      (R.loMate_ne s).symm harc)
  · have harc : ∀ d, ({.inl d, .inr (rowOf k)} : Finset (Vertex n)) ∈ arcFaces G ↔
        d = s ∨ d = R.hiMate s := fun d => by
      rw [harcs]
      refine ⟨fun h => ?_, fun h => .inr ?_⟩
      · rcases h with h | h
        · exact absurd (h.trans hs.symm) (R.lo_ne_hi d s)
        · exact R.eq_or_eq_of_hi s d (h.trans hs.symm)
      · rcases h with rfl | rfl
        exacts [hs, (R.hi_hiMate s).trans hs]
    rw [Rim.endPt, Rim.endPt, hcol _ _ ((harc _).2 (.inl rfl)),
      hcol _ _ ((harc _).2 (.inr rfl))]
    exact hbool _ _ _ _ (keyCount_eq_of_arc hn hR htri hrim hout hp hp' hq hq' hc hcs hb
      (R.hiMate_ne s).symm harc)

end LowDimensionalTopology.GridJoin
