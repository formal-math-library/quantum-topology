/-
Traces in a drawn subdivision.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic
import Canon.Lemmas.Combinatorics.FinePattern.Trace

/-!
# The cells of a trace

In a drawn subdivision an open cell meets the drawn edges of a trace only if its vertices are
vertices of the trace, and then the whole cell is on the trace.  So the drawn edges between trace
vertices cover what the trace covers.

## Main results

* `FinePattern.Drawing.mem_biUnion_cell_iff`: which open cells are on a trace.
* `FinePattern.Drawing.biUnion_cell_edgesWithin`: the subdivided trace covers the same.
-/

universe u

noncomputable section

open Set

namespace FinePattern.Drawing

variable {V : Type u} [DecidableEq V] {W : Type*} [TopologicalSpace W] {K : Set (Finset V)}
  (D : Drawing K W) {Γ : Set (Finset V)}

omit [DecidableEq V] in
/-- An open cell has a vertex. -/
theorem nonempty_of_mem_openCell {s : Finset V} {w : W} (hw : w ∈ D.openCell s) : s.Nonempty := by
  obtain ⟨x, hx, -⟩ := hw
  exact Finset.nonempty_iff_ne_empty.2 fun e => by simp [e, openWeights, weights] at hx

/-- **An open cell of the subdivision is on a trace if and only if all its vertices are.** -/
theorem mem_biUnion_cell_iff (hΓ : Γ ⊆ K) (hcard : ∀ e ∈ Γ, e.card = 2)
    {s : Finset (FineVertex K)} (hs : s ∈ simplices (cliques (fineGraph K))) {w : W}
    (hw : w ∈ D.subdivide.openCell s) :
    (w ∈ ⋃ e ∈ Γ, D.cell e) ↔ (s : Set (FineVertex K)) ⊆ traceVertices Γ := by
  obtain ⟨x, hx, rfl⟩ := hw
  constructor
  · intro hm
    obtain ⟨e, he, y, hy, hyx⟩ := mem_iUnion₂.1 hm
    obtain rfl := D.injOn (weights_subset_body (.inl (hΓ he)) hy)
      (mapsTo_fineWeights_body (weights_subset_body hs hx.1)) hyx
    intro n hn
    -- where a vertex of the cell has weight, the point has
    have hsupp : ∀ v, nodeWeight n.1 v ≠ 0 → v ∈ e := fun v hv => by
      by_contra hve
      have h0 := hy.2.1 v hve
      rw [fineWeights_eq_sum hx.1] at h0
      have hnn : ∀ m ∈ s, 0 ≤ x m * nodeWeight m.1 v := fun m _ => mul_nonneg (hx.1.1 m) (by
        obtain ⟨m | m | ⟨m, a⟩, hm⟩ := m <;> simp only [nodeWeight] <;> split_ifs <;> norm_num)
      exact hv ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 n hn)).resolve_left
        (hx.2 n hn).ne')
    obtain ⟨a | f | ⟨t, a⟩, hval⟩ := n
    · exact .inl ⟨a, rfl, e, he, hsupp a (by simp [nodeWeight])⟩
    · obtain rfl : f = e := Finset.eq_of_subset_of_card_le
        (fun v hv => hsupp v (by simp [nodeWeight, hv])) (by rw [hcard e he, hval.2])
      exact .inr ⟨f, he, rfl⟩
    · have := Finset.card_le_card (fun v hv => hsupp v (by
        simp only [nodeWeight, hv, if_true]; split_ifs <;> norm_num) : t ⊆ e)
      rw [hval.2.1, hcard e he] at this
      omega
  · intro hsub
    have hadj : ∀ {n m}, n ∈ s → m ∈ s → n ≠ m → n.1.Adjacent m.1 := fun {n m} hn hm hne =>
      hs.elim (fun h => h.2 hn hm hne) fun h =>
        absurd (Finset.card_le_one.1 h.le n hn m hm) hne
    obtain ⟨e, he, hall⟩ : ∃ e ∈ Γ, ∀ n ∈ s,
        n.1 = .mid e ∨ ∃ a ∈ e, n.1 = .old a := by
      by_cases hm : ∃ n ∈ s, ∃ e ∈ Γ, n.1 = .mid e
      · obtain ⟨m, hm, e, he, hme⟩ := hm
        refine ⟨e, he, fun n hn => ?_⟩
        rcases eq_or_ne n m with rfl | hne
        · exact .inl hme
        have h := hadj hn hm hne
        rcases hsub hn with ⟨a, ha, -⟩ | ⟨f, -, hf⟩
        · rw [ha, hme] at h
          exact .inr ⟨a, h, ha⟩
        · rw [hf, hme] at h
          exact h.elim
      · obtain ⟨n, hn⟩ : s.Nonempty := nonempty_of_mem_openCell D.subdivide ⟨x, hx, rfl⟩
        obtain ⟨a, ha, e, he, hae⟩ := (hsub hn).resolve_right fun h => hm ⟨n, hn, h⟩
        refine ⟨e, he, fun m hmem => ?_⟩
        obtain ⟨c, hc, -⟩ := (hsub hmem).resolve_right fun h => hm ⟨m, hmem, h⟩
        rcases eq_or_ne m n with rfl | hne
        · exact .inr ⟨a, hae, ha⟩
        · have h := hadj hmem hn hne
          rw [hc, ha] at h
          exact h.elim
    refine mem_biUnion he (mem_image_of_mem _ (fineWeights_mem hx.1 fun n hn v hv => ?_))
    rcases hall n hn with h | ⟨a, hae, h⟩ <;> rw [h] at hv
    · simpa [nodeWeight] using hv
    · obtain rfl : v = a := by simpa [nodeWeight] using hv
      exact hae

/-- **The drawn edges between trace vertices cover the trace.** -/
theorem biUnion_cell_edgesWithin (hK : IsClosedComplex K) (hcard3 : ∀ t ∈ K, t.card ≤ 3)
    (hΓ : Γ ⊆ K) (hcard : ∀ e ∈ Γ, e.card = 2) :
    ⋃ e ∈ edgesWithin (fineGraph K) (traceVertices (K := K) Γ), D.subdivide.cell e =
      ⋃ e ∈ Γ, D.cell e := by
  refine Subset.antisymm (iUnion₂_subset ?_) fun z hz => ?_
  · rintro _ ⟨a, ha, c, hc, hac, rfl⟩ z hz
    obtain ⟨s, hs, hzs⟩ := D.subdivide.exists_openCell hz
    have hpair := pair_mem_cliques (G := fineGraph K) hac
    have hs' : s ∈ simplices (cliques (fineGraph K)) :=
      .inl ⟨(Finset.card_le_card hs).trans hpair.1, hpair.2.subset (Finset.coe_subset.2 hs)⟩
    refine (D.mem_biUnion_cell_iff hΓ hcard hs' hzs).2 fun n hn => ?_
    have := hs hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    have hsupp : z ∈ D.subdivide.support :=
      (D.support_subdivide hK hcard3).symm ▸ D.cell_subset_support (.inl (hΓ he)) hze
    rw [support_eq] at hsupp
    obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hsupp
    obtain ⟨s, hsτ, hzs⟩ := D.subdivide.exists_openCell hzτ
    have hs : s ∈ simplices (cliques (fineGraph K)) := by
      rcases hτ with h | h
      · exact .inl ⟨(Finset.card_le_card hsτ).trans h.1, h.2.subset (Finset.coe_subset.2 hsτ)⟩
      · exact .inr (le_antisymm ((Finset.card_le_card hsτ).trans h.le)
          (nonempty_of_mem_openCell D.subdivide hzs).card_pos)
    have hsub := (D.mem_biUnion_cell_iff hΓ hcard hs hzs).1 hz
    obtain ⟨n, hn⟩ := nonempty_of_mem_openCell D.subdivide hzs
    -- a neighbour of the vertex on the trace
    obtain ⟨m, hm, hnm, hcov⟩ : ∃ m ∈ traceVertices (K := K) Γ, (fineGraph K).Adj n m ∧
        s ⊆ {n, m} := by
      by_cases h2 : ∃ m ∈ s, m ≠ n
      · obtain ⟨m, hm, hne⟩ := h2
        have had : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → (fineGraph K).Adj u v :=
          fun {u v} hu hv huv => hs.elim (fun h => h.2 hu hv huv) fun h =>
            absurd (Finset.card_le_one.1 h.le u hu v hv) huv
        refine ⟨m, hsub hm, had hn hm hne.symm, fun k hk => ?_⟩
        by_contra hk'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
        exact traceVertices_triangleFree (hsub hn) (hsub hm) (hsub hk) (had hn hm hne.symm)
          (had hm hk (Ne.symm hk'.2)) (had hn hk (Ne.symm hk'.1))
      · push Not at h2
        have hsn : ∀ m, s ⊆ {n, m} := fun m k hk => by simp [h2 k hk]
        rcases hsub hn with ⟨a, ha, f, hf, haf⟩ | ⟨f, hf, hnf⟩
        · refine ⟨⟨.mid f, hΓ hf, hcard f hf⟩, .inr ⟨f, hf, rfl⟩, ?_, hsn _⟩
          show n.1.Adjacent (.mid f)
          rw [ha]; exact haf
        · obtain ⟨a, ha⟩ := Finset.card_pos.1 ((hcard f hf).symm ▸ Nat.two_pos)
          refine ⟨⟨.old a, trivial⟩, .inl ⟨a, rfl, f, hf, ha⟩, ?_, hsn _⟩
          show n.1.Adjacent (.old a)
          rw [hnf]; exact ha
    exact mem_biUnion (x := {n, m}) ⟨n, hsub hn, m, hm, hnm, rfl⟩
      (D.subdivide.cell_mono hcov (D.subdivide.openCell_subset s hzs))

end FinePattern.Drawing

end
