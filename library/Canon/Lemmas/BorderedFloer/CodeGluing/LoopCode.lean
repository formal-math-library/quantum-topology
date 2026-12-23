/-
The arcs and marked corners of codes read off bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Codes of bordered diagrams are loop codes

An arc of a code runs without crossings on the closed curves of the diagram, which are disjoint
off the crossings, so it stays on one of them and its two ends name the same curve.  The arc
pushed to the side joins a corner to the next one off the curves, so the corners of the region of
the base point fill whole faces.

## Main definitions

* `BorderedFloer.CodeGluing.endCurve`: the curve on which an end lies.

## Main results

* `BorderedFloer.CodeGluing.cornerSet_subset_diff`: the corners are off the curves.
* `BorderedFloer.CodeGluing.isLoopCode_of_isBorderedCodeAt`: codes with small faces of bordered
  diagrams are loop codes.
-/

noncomputable section

open Set Filter Topology HeegaardFloer

namespace BorderedFloer.CodeGluing

variable {m g : ℕ} {M : Type*} [TopologicalSpace M] {S : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}

/-- The curve on which an end lies: an α-curve, or the β-curves. -/
def endCurve (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (d : Fin m × ZMod 4) :
    Option (Fin g ⊕ Fin 2) :=
  if d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2 then some (alphaLabel p₀ low d) else none

/-- The points of a curve, the β-curves taken together. -/
def curveSet (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) :
    Option (Fin g ⊕ Fin 2) → Set M :=
  fun o => o.elim (⋃ j, range (b j)) fun k => range (Sum.elim a l k)

omit [TopologicalSpace M] in
/-- An α-curve lies in the union of the α-curves. -/
theorem curveSet_some_subset (k : Fin g ⊕ Fin 2) :
    curveSet a b l (some k) ⊆ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) := by
  rcases k with i | s
  · exact fun x hx => .inl (mem_iUnion.2 ⟨i, hx⟩)
  · exact fun x hx => .inr (mem_iUnion.2 ⟨s, hx⟩)

/-- A point on the axes in the direction of an end. -/
theorem im_eq_zero_and_re_eq_zero (r : ℝ) (j : ZMod 4) :
    ((j = 0 ∨ j = 2) → ((r : ℂ) * Complex.I ^ j.val).im = 0) ∧
      (¬(j = 0 ∨ j = 2) → ((r : ℂ) * Complex.I ^ j.val).re = 0) := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have : (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 2 := by decide
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, pow_succ, this.1, this.2.1, this.2.2.1, this.2.2.2]

/-- A point of the direction of an end is in the unit disc. -/
theorem mul_I_pow_mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (j : ZMod 4) :
    (r : ℂ) * Complex.I ^ j.val ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [abs_of_pos hr.1] using hr.2

variable (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w)

include h in
/-- The corners lie on the surface off the curves. -/
theorem cornerSet_subset_diff (d : Fin m × ZMod 4) :
    cornerSet (c d.1) d.2 ⊆ S \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) := by
  obtain ⟨-, -, hc, -⟩ := h
  rintro _ ⟨z, hz, rfl⟩
  have him := Manifold3.im_ne_zero_of_mem_sector hz
  have hre := Manifold3.re_ne_zero_of_mem_sector hz
  obtain ⟨hA, hB, hA₀, hB₀⟩ := (hc d.1).2.2 z (Manifold3.sector_subset_ball _ hz)
  refine ⟨((c d.1).symm z).2, fun hy => ?_⟩
  by_cases hp : d.1 = p₀
  · rcases hy with hy | hy
    · exact (hA₀ hp hy).elim him hre
    · exact hB₀ hp hy
  · rw [if_neg hp] at hA hB
    exact hy.elim (fun hy => him (hA.1 hy)) fun hy => hre (hB.1 hy)

include h in
/-- The corners are connected. -/
theorem isPreconnected_cornerSet (d : Fin m × ZMod 4) :
    IsPreconnected (cornerSet (c d.1) d.2) := by
  refine (Manifold3.convex_sector d.2).isPreconnected.image _
    (continuous_subtype_val.comp_continuousOn ((c d.1).continuousOn_symm.mono ?_))
  rw [(h.2.2.1 d.1).1]
  exact Manifold3.sector_subset_ball d.2

include h in
/-- A corner lies in the region of the base point as soon as one of its points does. -/
theorem mem_iff_of_mem_cornerSet (d : Fin m × ZMod 4) {x : M}
    (hx : x ∈ cornerSet (c d.1) d.2) :
    d ∈ P ↔
      x ∈ region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) w := by
  refine (h.2.2.2.2.2.2.2 d).trans ⟨fun hs => hs hx, fun hw => ?_⟩
  rw [region, connectedComponentIn_eq hw]
  exact (isPreconnected_cornerSet h d).subset_connectedComponentIn hx (cornerSet_subset_diff h d)

include h in
/-- The corners of the base point fill whole faces. -/
theorem faceNext_mem (d : Fin m × ZMod 4) : faceNext edge d ∈ P ↔ d ∈ P := by
  obtain ⟨-, -, H, hH, -, -, -, -, -, hs⟩ := h.2.2.2.2.2.1 d
  obtain ⟨h₀, h₁, hoff⟩ := hs 1 ⟨one_pos, le_rfl⟩
  set T : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
  have hK : IsPreconnected ((fun t => H t 1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have hmem : H 1 1 ∈ connectedComponentIn (S \ T) (H 0 1) :=
    hK.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      (image_subset_iff.2 hoff) ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  rw [mem_iff_of_mem_cornerSet h _ h₁, mem_iff_of_mem_cornerSet h _ h₀]
  constructor <;> intro hw <;> rw [region, connectedComponentIn_eq hw]
  · rw [← connectedComponentIn_eq hmem]
    exact mem_connectedComponentIn (hoff 0 (left_mem_Icc.2 zero_le_one))
  · exact hmem

variable {e₀ : OpenPartialHomeomorph S ℂ} {z₀ : M} (hd : IsBorderedDiagram S a b l e₀ z₀)

include hd in
/-- The curves are closed. -/
theorem isClosed_curveSet [T2Space M] (o : Option (Fin g ⊕ Fin 2)) :
    IsClosed (curveSet a b l o) := by
  rcases o with _ | (i | s)
  · exact isClosed_iUnion_of_finite fun j =>
      (isCompact_range (hd.upper_isEmbedding j).1.continuous).isClosed
  · exact (isCompact_range (hd.lower_isEmbedding.1 i).1.continuous).isClosed
  · exact (isCompact_range (hd.lower_isEmbedding.2 s).1.continuous).isClosed

include hd h in
/-- Two curves meet at crossings only. -/
theorem curveSet_inter_subset {o o' : Option (Fin g ⊕ Fin 2)} (ho : o ≠ o') :
    curveSet a b l o ∩ curveSet a b l o' ⊆ range pt := by
  intro x ⟨hx, hx'⟩
  obtain ⟨⟨-, -, -, hpt⟩, -⟩ := h
  obtain ⟨haa, hal, hll, -⟩ := hd.lower_disjoint
  rw [hpt]
  rcases o with _ | k <;> rcases o' with _ | k'
  · exact absurd rfl ho
  · exact .inr ⟨curveSet_some_subset (b := b) k' hx', hx⟩
  · exact .inr ⟨curveSet_some_subset (b := b) k hx, hx'⟩
  left
  rcases k with i | s <;> rcases k' with i' | s'
  · exact absurd hx' (disjoint_left.1 (haa fun e => ho (by rw [e])) hx)
  · exact absurd hx' (disjoint_left.1 (hal i s') hx)
  · exact absurd hx (disjoint_left.1 (hal i' s) hx')
  · have : x ∈ range (l 0) ∩ range (l 1) := by
      fin_cases s <;> fin_cases s'
      exacts [absurd rfl ho, ⟨hx, hx'⟩, ⟨hx', hx⟩, absurd rfl ho]
    rw [hll] at this
    exact this

variable [T2Space M]

include hd h in
/-- A path that leaves a crossing along an end starts on the curve of that end. -/
theorem eventually_mem_curveSet (d : Fin m × ZMod 4) {q : ℝ → M} {L : Filter ℝ}
    (hq : Tendsto q L (𝓝 (pt d.1))) (hr : ∀ᶠ t in L, ∃ r ∈ Ioo (0 : ℝ) 1,
      q t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : M)) :
    ∀ᶠ t in L, q t ∈ curveSet a b l (endCurve p₀ low d) := by
  obtain ⟨⟨hinj, hp₀, hnB, -⟩, hlow, hc, -⟩ := h
  obtain ⟨haa, hal, hll, -⟩ := hd.lower_disjoint
  by_cases hp : d.1 = p₀
  · filter_upwards [hr] with t ⟨r, hr, e⟩
    obtain ⟨h0, h1, -⟩ := (hc d.1).2.2 _ (mul_I_pow_mem_ball hr d.2)
    rw [if_pos hp, ← e] at h0 h1
    rw [endCurve, if_pos (Or.inl hp), alphaLabel, if_pos hp]
    split_ifs with hj
    · exact h0.2 ((im_eq_zero_and_re_eq_zero r d.2).1 hj)
    · exact h1.2 ((im_eq_zero_and_re_eq_zero r d.2).2 hj)
  by_cases hj : d.2 = 0 ∨ d.2 = 2
  · -- near the crossing only the curve through it is met
    obtain ⟨⟨u, hu⟩, -⟩ := hlow d.1 hp
    have hmem : pt d.1 ∈ range (Sum.elim a l (low d.1)) := ⟨u, hu⟩
    have hne : pt d.1 ≠ l 0 1 := fun e => hp (hinj (e.trans hp₀.symm))
    have hout : ∀ k, k ≠ low d.1 → pt d.1 ∉ curveSet a b l (some k) := by
      intro k hk hx
      rcases hlo : low d.1 with i | s <;> rw [hlo] at hk hmem <;> rcases k with i' | s'
      · exact disjoint_left.1 (haa fun e => hk (by rw [e])) hx hmem
      · exact disjoint_left.1 (hal i s') hmem hx
      · exact disjoint_left.1 (hal i' s) hx hmem
      · refine hne (hll.subset ?_)
        fin_cases s <;> fin_cases s'
        exacts [absurd rfl hk, ⟨hmem, hx⟩, ⟨hx, hmem⟩, absurd rfl hk]
    have hev : ∀ᶠ t in L, ∀ k, k ≠ low d.1 → q t ∉ curveSet a b l (some k) := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k = low d.1
      · exact .of_forall fun t hk' => absurd hk hk'
      · exact (hq.eventually ((isClosed_curveSet hd (some k)).isOpen_compl.eventually_mem
          (hout k hk))).mono fun t ht _ => ht
    filter_upwards [hr, hev] with t ⟨r, hr, e⟩ hk
    have hA := ((hc d.1).2.2 _ (mul_I_pow_mem_ball hr d.2)).1
    rw [if_neg hp, ← e] at hA
    rw [endCurve, if_pos (Or.inr hj), alphaLabel, if_neg hp]
    by_contra hnot
    rcases hA.2 ((im_eq_zero_and_re_eq_zero r d.2).1 hj) with h' | h' <;>
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact hk (Sum.inl i) (fun e => hnot (e ▸ hi)) hi
    · exact hk (Sum.inr i) (fun e => hnot (e ▸ hi)) hi
  · filter_upwards [hr] with t ⟨r, hr, e⟩
    have hB := ((hc d.1).2.2 _ (mul_I_pow_mem_ball hr d.2)).2.1
    rw [if_neg hp, ← e] at hB
    rw [endCurve, if_neg (not_or.2 ⟨hp, hj⟩)]
    exact hB.2 ((im_eq_zero_and_re_eq_zero r d.2).2 hj)

include hd h in
/-- The two ends of an arc lie on one curve. -/
theorem endCurve_edge (d : Fin m × ZMod 4) :
    endCurve p₀ low (edge d) = endCurve p₀ low d := by
  obtain ⟨-, -, H, hH, h0, h1, hon, ⟨ε₀, hε₀, hs⟩, ⟨ε₁, hε₁, he⟩, -⟩ := h.2.2.2.2.2.1 d
  have hq : ContinuousOn (fun t => H t 0) (Icc 0 1) :=
    hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  set K := (fun t => H t 0) '' Ioo (0 : ℝ) 1
  have hK : IsPreconnected K := isPreconnected_Ioo.image _ (hq.mono Ioo_subset_Icc_self)
  have hsub : ∀ o t, t ∈ Ioo (0 : ℝ) 1 → H t 0 ∈ curveSet a b l o → K ⊆ curveSet a b l o := by
    intro o t ht ho
    have hfin : IsClosed (⋃ o' ∈ ({o}ᶜ : Set (Option (Fin g ⊕ Fin 2))), curveSet a b l o') :=
      (Set.toFinite _).isClosed_biUnion fun o' _ => isClosed_curveSet hd o'
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (isClosed_curveSet hd o) hfin
      ?_ ?_).resolve_right ?_
    · rintro _ ⟨s, hs', rfl⟩
      obtain ⟨o', ho'⟩ : ∃ o', H s 0 ∈ curveSet a b l o' := by
        rcases (hon s hs').1 with (h' | h') | h'
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
          exact ⟨some (Sum.inl i), hi⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
          exact ⟨some (Sum.inr i), hi⟩
        · exact ⟨none, h'⟩
      by_cases e : o' = o
      · exact .inl (e ▸ ho')
      · exact .inr (mem_biUnion e ho')
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨s, hs', rfl⟩, hx, hx'⟩
      obtain ⟨o', ho', hx'⟩ := mem_iUnion₂.1 hx'
      exact (hon s hs').2 (curveSet_inter_subset h hd ho' ⟨hx', hx⟩)
    · intro hv
      obtain ⟨o', ho', hx'⟩ := mem_iUnion₂.1 (hv ⟨t, ht, rfl⟩)
      exact (hon t ht).2 (curveSet_inter_subset h hd ho' ⟨hx', ho⟩)
  have ev₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      H t 0 ∈ curveSet a b l (endCurve p₀ low d) := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (eventually_mem_curveSet h hd d ?_ ?_)
    · have ht := hq 0 (left_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt, h0] at ht
      exact ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with t ht using hs t ht
  have ev₁ : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      H t 0 ∈ curveSet a b l (endCurve p₀ low (edge d)) := by
    refine Filter.Eventually.and (Ioo_mem_nhdsLT one_pos) (eventually_mem_curveSet h hd _ ?_ ?_)
    · have ht := hq 1 (right_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt, h1] at ht
      exact ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hε₁)] with t ht using he t ht
  obtain ⟨t, ht, hto⟩ := ev₀.exists
  obtain ⟨s, hs', hso⟩ := ev₁.exists
  by_contra hne
  exact (hon s hs').2
    (curveSet_inter_subset h hd hne ⟨hso, hsub _ t ht hto ⟨s, hs', rfl⟩⟩)

include hd h in
/-- **A code of a bordered diagram with small faces is a loop code.** -/
theorem isLoopCode_of_isBorderedCodeAt (hs : HasSmallFaces p₀ edge P) :
    IsLoopCode p₀ edge low P where
  edge_edge d := (h.2.2.2.2.2.1 d).1
  edge_ne d := (h.2.2.2.2.2.1 d).2.1
  isAlphaEnd_edge d hA := by
    have e := endCurve_edge h hd d
    rw [endCurve, endCurve, if_pos (show d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2 from hA)] at e
    split_ifs at e with hE
    exact hE
  alphaLabel_edge d hA := by
    have e := endCurve_edge h hd d
    rw [endCurve, endCurve, if_pos (show d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2 from hA)] at e
    split_ifs at e with hE
    exact Option.some.inj e
  faceNext_mem := faceNext_mem h
  base_mem := (h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1
  hasSmallFaces := hs

end BorderedFloer.CodeGluing
