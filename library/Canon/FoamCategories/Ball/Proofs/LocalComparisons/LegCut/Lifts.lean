/-
Cut legs in other surroundings and in resolutions.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Webs
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions

/-!
# Cut legs of ladders

The points of the ladder at a cut leg move by shares of the shift of the corner; a cut in a disc
is one in every completion; and a resolution of the cut diagram subdivides the moved resolution
at the point of the cut.

## Main results

* `FloerLinks.InnerMoves.IsLegCut.node_eq`: the points of the new ladders.
* `FloerLinks.InnerMoves.exists_legCut_lift`: cuts in completions.
* `FloerLinks.InnerMoves.IsLegCut.exists_subdivision`: **the resolutions are subdivided.**
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

variable {A A' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ} {c : Fin A.numCrossings}
  {k : Fin 8} {v : ℝ × ℝ}

/-- A corner is a corner of the shifted one, moved by its share. -/
theorem IsLegCut.corner_eq (h : IsLegCut A A' c k v) {d : Fin A.numCrossings}
    {d' : Fin A'.numCrossings} (e : (d : ℕ) = d') {j : Fin 8} (hj : j < 4) :
    A'.node d' j =
      A.node d j + (if d = c ∧ j = k then (1 : ℝ) else 0) • (v - A.node c k) := by
  rw [h.corner d d' e j hj]
  by_cases hd : d = c ∧ j = k
  · rw [if_pos hd, if_pos hd, one_smul, hd.1, hd.2, add_sub_cancel]
  · rw [if_neg hd, if_neg hd, zero_smul, add_zero]

/-- The shares of the four corners add up to that of the ladder of the cut. -/
theorem IsLegCut.sum_corner (h : IsLegCut A A' c k v) (d : Fin A.numCrossings) :
    (if d = c ∧ (0 : Fin 8) = k then (1 : ℝ) else 0) + (if d = c ∧ (1 : Fin 8) = k then 1 else 0) +
        (if d = c ∧ (2 : Fin 8) = k then 1 else 0) + (if d = c ∧ (3 : Fin 8) = k then 1 else 0) =
      if d = c then 1 else 0 := by
  have hk := h.index_lt
  by_cases hd : d = c
  · fin_cases k <;> first | exact absurd hk (by decide) | simp [hd]
  · simp [hd]

/-- **The points of the ladders move by their shares** of the shift of the corner. -/
theorem IsLegCut.node_eq (h : IsLegCut A A' c k v) (d : Fin A.numCrossings)
    (d' : Fin A'.numCrossings) (e : (d : ℕ) = d') (j : Fin 8) :
    A'.node d' j = A.node d j + (if d = c then legWeight k j else 0) • (v - A.node c k) := by
  have hfin : ∀ k j : Fin 8, k < 4 → j < 4 → j ≠ k + 4 ∧ j + 4 ≠ k ∧ (4 : Fin 8) ≤ j + 4 := by
    decide
  rcases lt_or_ge j 4 with hj | hj
  · have hw : legWeight k j = if j = k then (1 : ℝ) else 0 := by
      simp [legWeight, (hfin k j h.index_lt hj).1, not_le.2 hj]
    rw [h.corner_eq e hj, hw]
    by_cases hd : d = c <;> simp [hd]
  obtain ⟨i, hi, rfl⟩ : ∃ i : Fin 8, i < 4 ∧ i + 4 = j := by
    revert j
    decide
  have hhalf : ∀ (D : DrawnDiagram) (b : Fin D.numCrossings), D.node b (i + 4) =
      halfway (D.node b i)
        (ladderCentre (D.node b 0) (D.node b 1) (D.node b 2) (D.node b 3)) := by
    intro D b
    fin_cases i <;> first | rfl | exact absurd hi (by decide)
  obtain ⟨-, h₁, h₂⟩ := hfin k i h.index_lt hi
  have hw : legWeight k (i + 4) = (if i = k then (1 : ℝ) else 0) / 2 + 1 / 8 := by
    simp only [legWeight, if_neg h₁, if_pos h₂, add_left_inj]
    by_cases hik : i = k <;> norm_num [hik]
  have alg : ∀ (x y z u q w : ℝ × ℝ) (a b₀ b₁ b₂ b₃ : ℝ),
      halfway (q + a • w) (ladderCentre (x + b₀ • w) (y + b₁ • w) (z + b₂ • w) (u + b₃ • w)) =
        halfway q (ladderCentre x y z u) + (a / 2 + (b₀ + b₁ + b₂ + b₃) / 8) • w := fun _ _ _ _ _ _
      _ _ _ _ _ => by ext <;> simp [halfway, ladderCentre] <;> ring
  rw [hhalf, hhalf, h.corner_eq e hi, h.corner_eq e (j := 0) (by decide),
    h.corner_eq e (j := 1) (by decide), h.corner_eq e (j := 2) (by decide),
    h.corner_eq e (j := 3) (by decide), alg, h.sum_corner, hw]
  by_cases hd : d = c <;> simp [hd]

/-- The centres move by a quarter of it. -/
theorem IsLegCut.ladderMid_eq (h : IsLegCut A A' c k v) (d : Fin A.numCrossings)
    (d' : Fin A'.numCrossings) (e : (d : ℕ) = d') :
    A'.ladderMid d' =
      A.ladderMid d + (if d = c then (1 / 4 : ℝ) else 0) • (v - A.node c k) := by
  have alg : ∀ (x y z u w : ℝ × ℝ) (b₀ b₁ b₂ b₃ : ℝ),
      ladderCentre (x + b₀ • w) (y + b₁ • w) (z + b₂ • w) (u + b₃ • w) =
        ladderCentre x y z u + ((b₀ + b₁ + b₂ + b₃) / 4) • w := fun _ _ _ _ _ _ _ _ _ => by
    ext <;> simp [ladderCentre] <;> ring
  simp only [DrawnDiagram.ladderMid]
  rw [h.corner_eq e (j := 0) (by decide), h.corner_eq e (j := 1) (by decide),
    h.corner_eq e (j := 2) (by decide), h.corner_eq e (j := 3) (by decide), alg, h.sum_corner]
  by_cases hd : d = c <;> simp [hd]

/-- **A cut in a disc is a cut in every completion.** -/
theorem exists_legCut_lift (hA : AgreeOutside A A' U m) (h : IsLegCut A A' c k v)
    (hc : m ≤ (c : ℕ)) (hA' : AgreeOutside E E' U m') (hs : SameInside A E U m m')
    (hs' : SameInside A' E' U m m') :
    ∃ c' : Fin E.numCrossings, m' ≤ (c' : ℕ) ∧ (c' : ℕ) + m = c + m' ∧
      E.node c' = A.node c ∧ IsLegCut E E' c' k v := by
  obtain ⟨hU, -, hint, -, -, hfA, hfA', -, -⟩ := id hA
  obtain ⟨-, -, -, -, -, hfE, hfE', hout, hcross⟩ := id hA'
  obtain ⟨c', hc', hcc, q₁, q₂, q₃, q₄⟩ := exists_crossing_of_sameInside hs hc
  have hnode : E.node c' = A.node c := (node_congr q₁ q₂ q₃ q₄).1.symm
  have hn : E'.numCrossings = E.numCrossings := by
    have := hs.2.1
    have := hs'.2.1
    have := h.numCrossings_eq
    omega
  -- crossings of the completion come from the tangle or from outside
  have hcases : ∀ (d : Fin E.numCrossings) (d' : Fin E'.numCrossings), (d : ℕ) = d' →
      ((d : ℕ) < m' ∧ d ≠ c' ∧ E'.node d' = E.node d ∧ (E'.IsPositive d' ↔ E.IsPositive d)) ∨
        ∃ (d₀ : Fin A.numCrossings) (d₀' : Fin A'.numCrossings), (d₀ : ℕ) = d₀' ∧
          E.node d = A.node d₀ ∧ E'.node d' = A'.node d₀' ∧ (d = c' ↔ d₀ = c) ∧
          (E.IsPositive d ↔ A.IsPositive d₀) ∧ (E'.IsPositive d' ↔ A'.IsPositive d₀') := by
    intro d d' e
    rcases lt_or_ge (d : ℕ) m' with hd | hd
    · obtain ⟨a, b, p, q⟩ := hcross d d' e hd
      obtain ⟨hnd, hpos⟩ := node_congr a b p q
      exact .inl ⟨hd, fun he => absurd hd (not_lt.2 (he ▸ hc')), hnd.symm, hpos.symm⟩
    · obtain ⟨d₀, -, he, a, b, p, q⟩ := exists_crossing_of_sameInside (sameInside_symm hs) hd
      obtain ⟨d₀', -, he', a', b', p', q'⟩ :=
        exists_crossing_of_sameInside (sameInside_symm hs') (e ▸ hd)
      obtain ⟨hnd, hpos⟩ := node_congr a b p q
      obtain ⟨hnd', hpos'⟩ := node_congr a' b' p' q'
      refine .inr ⟨d₀, d₀', by omega, hnd, hnd', ?_, hpos, hpos'⟩
      rw [Fin.ext_iff, Fin.ext_iff]
      omega
  refine ⟨c', hc', hcc.symm, hnode, h.index_lt, hn, fun d d' e => ?_, fun d d' e j hj => ?_, ?_,
    hnode.symm ▸ h.mem⟩
  · rcases hcases d d' e with ⟨-, -, -, hpos⟩ | ⟨d₀, d₀', e₀, -, -, -, hpos, hpos'⟩
    · exact hpos
    · exact hpos'.trans ((h.positive d₀ d₀' e₀).trans hpos.symm)
  · rcases hcases d d' e with ⟨-, hne, hnd, -⟩ | ⟨d₀, d₀', e₀, hnd, hnd', hiff, -, -⟩
    · rw [hnd, if_neg fun q => hne q.1]
    · rw [hnd', hnd, h.corner d₀ d₀' e₀ j hj]
      exact if_congr (and_congr hiff.symm Iff.rfl) rfl rfl
  -- plain segments in the disc are those of the tangle, the others those outside
  have hpair : (legPair k (E.node c' k) v).1 ∈ U ∧ (legPair k (E.node c' k) v).2 ∈ U := by
    have hcorn : ∀ j, A.node c j ∈ U := fun j => by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hfA.2.2.2 c hc
      exact convexHull_min (by rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
        (A.node_mem_hull c j)
    have hv : v ∈ U := hU.convex.segment_subset (hcorn _) (hcorn _)
      (openSegment_subset_segment ℝ _ _ h.mem)
    rw [hnode]
    unfold legPair
    split_ifs
    exacts [⟨hcorn k, hv⟩, ⟨hv, hcorn k⟩]
  have houter : ∀ {X Y : DrawnDiagram}, AgreeOutside X Y U m' → ∀ {e}, ¬InDisc X U e →
      X.IsPlain e → ∃ e', Y.IsPlain e' ∧ X.tail e = Y.tail e' ∧ X.head e = Y.head e' := by
    intro X Y hXY e he hp
    obtain ⟨e', he', ht, hh⟩ := hXY.exists_not_inDisc he
    refine ⟨e', fun d => ?_, ht, hh⟩
    obtain ⟨-, -, -, -, -, hX, hY, -, hXc⟩ := id hXY
    rcases lt_or_ge (d : ℕ) m' with hd | hd
    · obtain ⟨a, -, p, -⟩ := hXc ⟨d, hd.trans_le hX.1⟩ d rfl hd
      exact ⟨fun q => (hp _).1 (X.tail_injective (a.trans ((congrArg Y.tail q).trans ht.symm))),
        fun q => (hp _).2 (X.tail_injective (p.trans ((congrArg Y.tail q).trans ht.symm)))⟩
    · obtain ⟨h₁, h₂⟩ := hY.2.2.2 d hd
      exact ⟨fun q => he' (q ▸ h₁), fun q => he' (q ▸ h₂)⟩
  ext x
  constructor
  · rintro ⟨e', hp, rfl⟩
    by_cases hin : InDisc E' U e'
    · obtain ⟨e₁, he₁, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs') hin
      have hp₁ := isPlain_of_sameInside hU.convex hint (sameInside_symm hs') hfA' he₁ ht hp
      rcases h.plain.subset ⟨e₁, hp₁, rfl⟩ with hx | ⟨e₀, hp₀, hx⟩
      · exact .inl (by rw [ht, hh, hnode]; exact hx)
      · obtain ⟨a, b⟩ := Prod.mk.inj hx
        obtain ⟨e, he, ht₀, hh₀⟩ := exists_inDisc_of_sameInside hs (e := e₀)
          ⟨a ▸ he₁.1, b ▸ he₁.2⟩
        refine .inr ⟨e, isPlain_of_sameInside hU.convex hint hs hfE he ht₀ hp₀, ?_⟩
        rw [ht, hh, a, b, ht₀, hh₀]
    · obtain ⟨e, hpe, ht, hh⟩ := houter hA'.symm hin hp
      exact .inr ⟨e, hpe, by rw [ht, hh]⟩
  · rintro (rfl | ⟨e, hp, rfl⟩)
    · obtain ⟨e₁, hp₁, hx⟩ := h.plain.symm.subset (mem_insert (legPair k (A.node c k) v) _)
      rw [hnode] at hpair ⊢
      rw [hx] at hpair ⊢
      obtain ⟨e', he', ht, hh⟩ := exists_inDisc_of_sameInside hs' (e := e₁) hpair
      exact ⟨e', isPlain_of_sameInside hU.convex hint hs' hfE' he' ht hp₁, by rw [ht, hh]⟩
    · by_cases hin : InDisc E U e
      · obtain ⟨e₀, he₀, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) hin
        have hp₀ := isPlain_of_sameInside hU.convex hint (sameInside_symm hs) hfA he₀ ht hp
        obtain ⟨e₁, hp₁, hx⟩ := h.plain.symm.subset (mem_insert_of_mem _ ⟨e₀, hp₀, rfl⟩)
        obtain ⟨a, b⟩ := Prod.mk.inj hx
        obtain ⟨e', he', ht₁, hh₁⟩ := exists_inDisc_of_sameInside hs' (e := e₁)
          ⟨a ▸ he₀.1, b ▸ he₀.2⟩
        refine ⟨e', isPlain_of_sameInside hU.convex hint hs' hfE' he' ht₁ hp₁, ?_⟩
        rw [ht, hh, a, b, ht₁, hh₁]
      · obtain ⟨e', hpe, ht, hh⟩ := houter hA' hin hp
        exact ⟨e', hpe, by rw [ht, hh]⟩

/-- Two segments of a web with two common points are one. -/
theorem eq_of_segments_share {Γ : PlaneWeb} {e e' : Fin Γ.numEdges} {a b : ℝ × ℝ} (hab : a ≠ b)
    (ha : a ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hb : b ∈ segment ℝ (Γ.tail e) (Γ.head e))
    (ha' : a ∈ segment ℝ (Γ.tail e') (Γ.head e')) (hb' : b ∈ segment ℝ (Γ.tail e') (Γ.head e')) :
    e = e' := by
  by_contra hne
  have hm := midpoint_mem_segment (𝕜 := ℝ) a b
  rcases (Γ.meet e e' hne ⟨ha, ha'⟩).1 with p | p <;>
    rcases (Γ.meet e e' hne ⟨hb, hb'⟩).1 with q | q <;>
    rcases (Γ.meet e e' hne ⟨(convex_segment _ _).segment_subset ha hb hm,
      (convex_segment _ _).segment_subset ha' hb' hm⟩).1 with s | s <;>
    first
      | exact hab (p.trans q.symm)
      | exact hab ((midpoint_eq_left_iff (R := ℝ)).1 (s.trans p.symm))
      | exact hab ((midpoint_eq_right_iff (R := ℝ)).1 (s.trans q.symm))

/-- **The resolution of the cut diagram subdivides the moved resolution**, if the move keeps the
corners and the plain points and takes the inner points to those of the cut diagram. -/
theorem IsLegCut.exists_subdivision (h : IsLegCut A A' c k v) (hu : A.IsUncoloured)
    (hu' : A'.IsUncoloured) (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (r : A.State) (r' : A'.State)
    (hr : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' →
      (r d : ℕ) = r' d')
    (hφ : ∀ e, φ '' segment ℝ ((A.resolution r).tail e) ((A.resolution r).head e) =
      segment ℝ (φ ((A.resolution r).tail e)) (φ ((A.resolution r).head e)))
    (hn : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' →
      ∀ j : Fin 8, 4 ≤ j → φ (A.node d j) = A'.node d' j)
    (hc : ∀ (d : Fin A.numCrossings) (j : Fin 8), j < 4 → φ (A.node d j) = A.node d j)
    (hp : ∀ x ∈ plainSupport A, φ x = x) :
    ∃ p, IsSubdivision (imageWeb (A.resolution r) φ hφ) (A'.resolution r') p := by
  classical
  let R : A.Piece → A'.Piece → Prop := fun x y =>
    A'.pieceTail y ∈ segment ℝ (φ (A.pieceTail x)) (φ (A.pieceHead x)) ∧
    A'.pieceHead y ∈ segment ℝ (φ (A.pieceTail x)) (φ (A.pieceHead x)) ∧
    (∃ t : ℝ, 0 < t ∧
      A'.pieceHead y - A'.pieceTail y = t • (φ (A.pieceHead x) - φ (A.pieceTail x))) ∧
    A'.pieceThickness r' y = A.pieceThickness r x
  have hequal : ∀ {x y}, A'.pieceTail y = φ (A.pieceTail x) →
      A'.pieceHead y = φ (A.pieceHead x) → A'.pieceThickness r' y = A.pieceThickness r x →
      R x y := fun {x y} ht hh hth => ⟨ht ▸ left_mem_segment ℝ _ _, hh ▸ right_mem_segment ℝ _ _,
        ⟨1, one_pos, by rw [one_smul, ht, hh]⟩, hth⟩
  -- plain segments
  have hplain : ∀ {e e'}, A.IsPlain e → A'.IsPlain e' → A'.tail e' = A.tail e →
      A'.head e' = A.head e → A'.pieceTail (.inl e') = φ (A.pieceTail (.inl e)) ∧
      A'.pieceHead (.inl e') = φ (A.pieceHead (.inl e)) ∧
      A'.pieceThickness r' (.inl e') = A.pieceThickness r (.inl e) := fun {e e'} he he' ht hh =>
    ⟨ht.trans (hp _ (mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩)).symm,
      hh.trans (hp _ (mem_iUnion₂.2 ⟨e, he, right_mem_segment ℝ _ _⟩)).symm,
      by simp [DrawnDiagram.pieceThickness, he, he', hu e, hu' e']⟩
  let kp : Fin 8 := if k < 2 then k else k + 4
  have hlabel : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' → ∀ i,
      A'.pieceThickness r' (.inr (d', i)) = A.pieceThickness r (.inr (d, i)) := fun d d' e i => by
    rw [pieceThickness_ladder hu', pieceThickness_ladder hu, hr d d' e]
  have hladder : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' → ∀ i,
      ¬(d = c ∧ i = kp) → A'.pieceTail (.inr (d', i)) = φ (A.pieceTail (.inr (d, i))) ∧
      A'.pieceHead (.inr (d', i)) = φ (A.pieceHead (.inr (d, i))) := by
    intro d d' e i hi
    have key : ∀ j, ¬(d = c ∧ j = k) → A'.node d' j = φ (A.node d j) := fun j hj => by
      rcases lt_or_ge j 4 with hj4 | hj4
      · rw [hc d j hj4, h.corner d d' e j hj4, if_neg hj]
      · exact (hn d d' e j hj4).symm
    have hfin : ∀ k i : Fin 8, k < 4 → i ≠ (if k < 2 then k else k + 4) →
        ladderSource i ≠ k ∧ ladderTarget i ≠ k := by decide
    exact ⟨key _ fun q => (hfin k i h.index_lt fun p => hi ⟨q.1, p⟩).1 q.2,
      key _ fun q => (hfin k i h.index_lt fun p => hi ⟨q.1, p⟩).2 q.2⟩
  -- the leg and its two parts
  let c' : Fin A'.numCrossings := ⟨c, h.numCrossings_eq.symm ▸ c.isLt⟩
  obtain ⟨e₁, he₁, hx⟩ := h.plain.symm.subset (mem_insert (legPair k (A.node c k) v) _)
  have hx₁ : A'.tail e₁ = (legPair k (A.node c k) v).1 := (congrArg Prod.fst hx).symm
  have hx₂ : A'.head e₁ = (legPair k (A.node c k) v).2 := (congrArg Prod.snd hx).symm
  have hfink : ∀ k : Fin 8, k < 4 → (4 : Fin 8) ≤ k + 4 ∧ k + 4 ≠ k := by decide
  obtain ⟨hk4, hkk⟩ := hfink k h.index_lt
  have hb : φ (A.node c (k + 4)) = A'.node c' (k + 4) := hn c c' rfl _ hk4
  have ha : φ (A.node c k) = A.node c k := hc c k h.index_lt
  have hv : A'.node c' k = v := by rw [h.corner c c' rfl k h.index_lt, if_pos ⟨rfl, rfl⟩]
  obtain ⟨s, hs₀, hs₁, hsv⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      v - A.node c k = s • (A'.node c' (k + 4) - A.node c k) := by
    obtain ⟨p, q, hp₀, hq₀, hpq, hvq⟩ := h.mem
    have hva : v - A.node c k = q • (A.node c (k + 4) - A.node c k) := by
      rw [← hvq, show p = 1 - q by linarith]
      module
    refine ⟨q / (1 + 5 / 8 * q), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
    have hba : A'.node c' (k + 4) - A.node c k =
        (1 + 5 / 8 * q) • (A.node c (k + 4) - A.node c k) := by
      rw [h.node_eq c c' rfl, if_pos rfl, show legWeight k (k + 4) = 5 / 8 by simp [legWeight, hkk],
        hva]
      module
    rw [hba, smul_smul, div_mul_cancel₀ _ (by positivity : (1 + 5 / 8 * q : ℝ) ≠ 0), hva]
  have hvmem : v ∈ segment ℝ (A.node c k) (A'.node c' (k + 4)) :=
    ⟨1 - s, s, by linarith, hs₀.le, by ring, by
      rw [show v = A.node c k + s • (A'.node c' (k + 4) - A.node c k) by
        rw [← hsv, add_sub_cancel]]
      module⟩
  have hone : A.pieceThickness r (.inr (c, kp)) = 1 ∧
      A'.pieceThickness r' (.inl e₁) = 1 := by
    refine ⟨?_, by simp [DrawnDiagram.pieceThickness, he₁, hu' e₁]⟩
    rw [pieceThickness_ladder hu]
    have := h.index_lt
    simp only [kp]
    fin_cases k <;> first | rfl | exact absurd this (by decide)
  have hleg : R (.inr (c, kp)) (.inl e₁) ∧ R (.inr (c, kp)) (.inr (c', kp)) ∧
      (A'.tail e₁ = φ (A.pieceTail (.inr (c, kp))) ∨
        A'.pieceTail (.inr (c', kp)) = φ (A.pieceTail (.inr (c, kp)))) ∧
      (A'.head e₁ = φ (A.pieceHead (.inr (c, kp))) ∨
        A'.pieceHead (.inr (c', kp)) = φ (A.pieceHead (.inr (c, kp)))) := by
    simp only [R]
    rw [hone.2, hlabel c c' rfl, hone.1]
    have hfin : ∀ k : Fin 8, k < 4 → (k < 2 → ladderSource k = k ∧ ladderTarget k = k + 4) ∧
        (¬k < 2 → ladderSource (k + 4) = k + 4 ∧ ladderTarget (k + 4) = k) := by decide
    by_cases hk : k < 2
    · obtain ⟨hs', ht'⟩ := (hfin k h.index_lt).1 hk
      simp only [legPair, if_pos hk] at hx₁ hx₂
      simp only [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inl, Sum.elim_inr,
        kp, if_pos hk, hs', ht', ha, hb, hx₁, hx₂, hv]
      exact ⟨⟨left_mem_segment ℝ _ _, hvmem, ⟨s, hs₀, hsv⟩, trivial⟩,
        ⟨hvmem, right_mem_segment ℝ _ _, ⟨1 - s, by linarith, by
          rw [sub_smul, one_smul, ← hsv]; abel⟩, trivial⟩, .inl trivial, .inr trivial⟩
    · obtain ⟨hs', ht'⟩ := (hfin k h.index_lt).2 hk
      simp only [legPair, if_neg hk] at hx₁ hx₂
      simp only [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inl, Sum.elim_inr,
        kp, if_neg hk, hs', ht', ha, hb, hx₁, hx₂, hv,
        segment_symm ℝ (A'.node c' (k + 4)) (A.node c k)]
      exact ⟨⟨hvmem, left_mem_segment ℝ _ _, ⟨s, hs₀, by
          rw [← neg_sub v, hsv, ← smul_neg, neg_sub]⟩, trivial⟩,
        ⟨right_mem_segment ℝ _ _, hvmem, ⟨1 - s, by linarith, by
          linear_combination (norm := module) hsv⟩, trivial⟩, .inr trivial, .inl trivial⟩
  have hparent : ∀ y, A'.pieceThickness r' y ≠ 0 →
      ∃ x, A.pieceThickness r x ≠ 0 ∧ R x y := by
    intro y hy
    suffices key : ∃ x, R x y by
      obtain ⟨x, hx'⟩ := key
      exact ⟨x, fun q => hy (hx'.2.2.2.trans q), hx'⟩
    rcases y with e' | ⟨d', i⟩
    · have he' := A'.isPlain_of_present r' hy
      rcases h.plain.subset ⟨e', he', rfl⟩ with q | ⟨e, he, q⟩
      · obtain rfl := A'.tail_injective ((congrArg Prod.fst q).trans hx₁.symm)
        exact ⟨_, hleg.1⟩
      · obtain ⟨ht, hh⟩ := Prod.mk.inj q
        obtain ⟨a', b', c''⟩ := hplain he he' ht hh
        exact ⟨_, hequal a' b' c''⟩
    · by_cases hd : (d' : ℕ) = c ∧ i = kp
      · obtain ⟨hd, rfl⟩ := hd
        obtain rfl : d' = c' := Fin.ext hd
        exact ⟨_, hleg.2.1⟩
      · let d : Fin A.numCrossings := ⟨d', h.numCrossings_eq ▸ d'.isLt⟩
        obtain ⟨a', b'⟩ := hladder d d' rfl i fun q => hd ⟨congrArg Fin.val q.1, q.2⟩
        exact ⟨_, hequal a' b' (hlabel d d' rfl i)⟩
  have hseg : ∀ i, ∃ j, R (A.pieceAt r j) (A'.pieceAt r' i) := fun i => by
    obtain ⟨x, hx', hR⟩ := hparent _ (A'.pieceThickness_pieceAt r' i)
    obtain ⟨j, rfl⟩ := A.exists_pieceAt (r := r) hx'
    exact ⟨j, hR⟩
  choose p hp' using hseg
  have hunique : ∀ {x y}, A.pieceThickness r x ≠ 0 → A'.pieceThickness r' y ≠ 0 → R x y →
      ∃ i, A.pieceAt r (p i) = x ∧ A'.pieceAt r' i = y := fun {x y} hx' hy hR => by
    obtain ⟨i, rfl⟩ := A'.exists_pieceAt (r := r') hy
    obtain ⟨j, rfl⟩ := A.exists_pieceAt (r := r) hx'
    exact ⟨i, congrArg _ (eq_of_segments_share (Γ := imageWeb (A.resolution r) φ hφ)
      (e := p i) (e' := j) (A'.pieceTail_ne_pieceHead _) (hp' i).1 (hp' i).2.1 hR.1 hR.2.1), rfl⟩
  -- each segment has a first and a last part
  have hchild : ∀ x, A.pieceThickness r x ≠ 0 →
      (∃ y, A'.pieceThickness r' y ≠ 0 ∧ R x y ∧ A'.pieceTail y = φ (A.pieceTail x)) ∧
        ∃ y, A'.pieceThickness r' y ≠ 0 ∧ R x y ∧ A'.pieceHead y = φ (A.pieceHead x) := by
    intro x hx'
    have present : ∀ {y}, R x y → A'.pieceThickness r' y ≠ 0 := fun hR q =>
      hx' (hR.2.2.2.symm.trans q)
    rcases x with e | ⟨d, i⟩
    · have he := A.isPlain_of_present r hx'
      obtain ⟨e', he', q⟩ := h.plain.symm.subset (mem_insert_of_mem _ ⟨e, he, rfl⟩)
      obtain ⟨ht, hh⟩ := Prod.mk.inj q
      obtain ⟨a', b', c''⟩ := hplain he he' ht.symm hh.symm
      have hR := hequal a' b' c''
      exact ⟨⟨_, present hR, hR, a'⟩, _, present hR, hR, b'⟩
    · by_cases hd : d = c ∧ i = kp
      · obtain ⟨rfl, rfl⟩ := hd
        exact ⟨hleg.2.2.1.elim (fun q => ⟨_, present hleg.1, hleg.1, q⟩)
            fun q => ⟨_, present hleg.2.1, hleg.2.1, q⟩,
          hleg.2.2.2.elim (fun q => ⟨_, present hleg.1, hleg.1, q⟩)
            fun q => ⟨_, present hleg.2.1, hleg.2.1, q⟩⟩
      · let d' : Fin A'.numCrossings := ⟨d, h.numCrossings_eq.symm ▸ d.isLt⟩
        obtain ⟨a', b'⟩ := hladder d d' rfl i hd
        have hR := hequal a' b' (hlabel d d' rfl i)
        exact ⟨⟨_, present hR, hR, a'⟩, _, present hR, hR, b'⟩
  refine ⟨p, fun i => (hp' i).1, fun i => (hp' i).2.1, fun i => (hp' i).2.2.1,
    fun i => (hp' i).2.2.2, fun j => ?_, fun j => ?_⟩
  · obtain ⟨⟨y, hy, hR, ht⟩, -⟩ := hchild _ (A.pieceThickness_pieceAt r j)
    obtain ⟨i, hi, rfl⟩ := hunique (A.pieceThickness_pieceAt r j) hy hR
    exact ⟨i, A.pieceAt_injective r hi, ht⟩
  · obtain ⟨-, y, hy, hR, ht⟩ := hchild _ (A.pieceThickness_pieceAt r j)
    obtain ⟨i, hi, rfl⟩ := hunique (A.pieceThickness_pieceAt r j) hy hR
    exact ⟨i, A.pieceAt_injective r hi, ht⟩

end FloerLinks.InnerMoves

end
