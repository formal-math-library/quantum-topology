/-
The arcs of the β-circles in codes read off bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.LoopCode
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Shape

/-!
# Arcs of the β-circles

The circles are disjoint and closed and meet the α-curves in crossings only, so an arc between two
crossings that starts on one circle stays on it.  With this, the structure of a nice code read off
a diagram has the shape of a nice structure.

## Main results

* `BorderedFloer.CodeGluing.up_edge`: an arc of a β-circle has both ends on that circle.
* `BorderedFloer.CodeGluing.isNice_of_isBorderedCodeAt`: the shape of the structure.
-/

noncomputable section

open Set Filter Topology HeegaardFloer

namespace BorderedFloer.CodeGluing

variable {m g : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
  (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) {e₀ : OpenPartialHomeomorph S ℂ} {z₀ : M}
  (hd : IsBorderedDiagram S a b l e₀ z₀)

include hd h in
/-- **An arc of a β-circle has both ends on that circle.** -/
theorem up_edge (d : Fin m × ZMod 4) (hα : ¬IsAlphaEnd p₀ d) :
    up (edge d).1 = up d.1 := by
  have hα' : ¬IsAlphaEnd p₀ (edge d) := fun hA => by
    have e := endCurve_edge h hd d
    rw [endCurve, endCurve, if_pos (show (edge d).1 = p₀ ∨ (edge d).2 = 0 ∨ (edge d).2 = 2 from hA),
      if_neg (show ¬(d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2) from hα)] at e
    exact Option.some_ne_none _ e
  obtain ⟨-, -, H, hH, h0, h1, hon, ⟨ε, hε, hs⟩, -, -⟩ := h.2.2.2.2.2.1 d
  have hpt : ∀ e : Fin m × ZMod 4, ¬IsAlphaEnd p₀ e → pt e.1 ∈ range (b (up e.1)) :=
    fun e he => (h.2.1 e.1 fun hp => he (Or.inl hp)).2
  have hdisj : ∀ {x : M} {i j : Fin (g + 1)}, x ∈ range (b i) → x ∈ range (b j) → i = j :=
    fun {x i j} hi hj => by_contra fun hne => disjoint_left.1 (hd.upper.2 hne) hi hj
  have hclosed : ∀ j, IsClosed (range (b j)) := fun j =>
    (isCompact_range (hd.upper_isEmbedding j).1.continuous).isClosed
  have hq : ContinuousOn (fun t => H t 0) (Icc 0 1) :=
    hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  -- the arc starts on the circle of its first end
  have hstart : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ H t 0 ∈ range (b (up d.1)) := by
    have ht : Tendsto (fun t => H t 0) (𝓝[>] (0 : ℝ)) (𝓝 (pt d.1)) := by
      have ht := hq 0 (left_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt, h0] at ht
      exact ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    have hout : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, j ≠ up d.1 → H t 0 ∉ range (b j) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = up d.1
      · exact .of_forall fun t hj' => absurd hj hj'
      · exact (ht.eventually ((hclosed j).isOpen_compl.eventually_mem
          fun hm => hj (hdisj hm (hpt d hα)))).mono fun t ht _ => ht
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1), hout,
      eventually_mem_curveSet h hd d ht
        (by filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hs t ht)] with t htI hout hm
    rw [endCurve, if_neg (show ¬(d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2) from hα)] at hm
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show H t 0 ∈ ⋃ j, range (b j) from hm)
    by_cases e : j = up d.1
    · exact ⟨htI, e ▸ hj⟩
    · exact absurd hj (hout j e)
  -- and cannot leave it
  let rest : Set M := (⋃ k : Fin g ⊕ Fin 2, curveSet a b l (some k)) ∪
    ⋃ j ∈ ({up d.1}ᶜ : Set (Fin (g + 1))), range (b j)
  have hrest : IsClosed rest := (isClosed_iUnion_of_finite fun k =>
    isClosed_curveSet hd (some k)).union ((Set.toFinite _).isClosed_biUnion fun j _ => hclosed j)
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, H t 0 ∈ range (b (up d.1)) → H t 0 ∉ rest := by
    intro t ht hm hr
    rcases hr with hr | hr
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hr
      exact (hon t ht).2
        (curveSet_inter_subset h hd (Option.some_ne_none k) ⟨hk, mem_iUnion.2 ⟨_, hm⟩⟩)
    · obtain ⟨j, hj, hr⟩ := mem_iUnion₂.1 hr
      exact hj (hdisj hr hm)
  have hsub : (fun t => H t 0) '' Ioo (0 : ℝ) 1 ⊆ range (b (up d.1)) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image _ (hq.mono Ioo_subset_Icc_self)) _ _ (hclosed _) hrest ?_ ?_)
      |>.resolve_right fun hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases (hon t ht).1 with (h' | h') | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨Sum.inl i, hi⟩))
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨Sum.inr i, hi⟩))
      · by_cases e : i = up d.1
        · exact Or.inl (e ▸ hi)
        · exact Or.inr (Or.inr (mem_biUnion (x := i) e hi))
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, hx, hx'⟩
      exact hoff t ht hx hx'
    · obtain ⟨t, ht, hm⟩ := hstart.exists
      exact hoff t ht hm (hv ⟨t, ht, rfl⟩)
  have hend : pt (edge d).1 ∈ range (b (up d.1)) := by
    have ht := hq 1 (right_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, h1] at ht
    refine (hclosed (up d.1)).mem_of_tendsto
      (ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))) ?_
    filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with t ht using hsub ⟨t, ht, rfl⟩
  exact hdisj (hpt _ hα') hend

include hd h in
/-- **The type D structure of a code of a nice diagram has the shape of a nice structure.** -/
theorem isNice_of_isBorderedCodeAt (hs : HasSmallFaces p₀ edge P)
    {N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}}
    (hδ : N.δ = typeDMatrix p₀ edge low up P) : CurvePairing.IsNice N :=
  isNice_of_isLoopCode (isLoopCode_of_isBorderedCodeAt h hd hs) (up_edge h hd) hδ

end BorderedFloer.CodeGluing
