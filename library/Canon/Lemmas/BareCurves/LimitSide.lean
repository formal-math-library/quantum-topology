/-
The halves of a sequence of Riemann surfaces with real structures tend to a half of the limit.
-/
import Canon.Lemmas.BareCurves.RealCharts
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Halves in the limit

Near a point off a finite set `Q` a half of a Riemann surface with an antiholomorphic involution is
one of two sets.  So along an ultrafilter sets that are halves outside small neighbourhoods of `Q`
have a limit, which is a half of the surface.

## Main results

* `BareCurves.IsLimit.exists_side`: the half of a limit of Riemann surfaces.
-/

open Filter Function Set Topology
open scoped ComplexConjugate ContDiff Manifold

namespace BareCurves

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {σ : Y → Y}

/-- Near a point there are at most two halves. -/
theorem IsRealStructure.exists_nhds_isHalfIn (hσ : IsRealStructure σ) {G : Set Y} (hG : IsOpen G)
    {y : Y} (hy : y ∈ G) : ∃ N ∈ 𝓝 y, ∃ P : Set Y, ∀ B, IsHalfIn σ B G →
      (∀ q ∈ N, q ∈ B ↔ q ∈ P) ∨ ∀ q ∈ N, q ∈ B ↔ σ q ∈ P := by
  by_cases hfix : σ y = y
  · obtain ⟨ζ, -, hyζ, hζG, -, ⟨r, -, hr⟩, hζ⟩ := hσ.exists_chart hfix (hG.mem_nhds hy)
    refine ⟨ζ.source, ζ.open_source.mem_nhds hyζ, {q | 0 ≤ (ζ q).im}, fun B hB => ?_⟩
    refine (hB.mem_iff_or hσ.continuous hζG hr hζ).imp id fun h1 q hq => ?_
    rw [h1 q hq, mem_ofPred_eq, (hζ q hq).2, Complex.conj_im, neg_nonneg]
  · have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
    obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation (Ne.symm hfix)
    have hO : IsOpen (G ∩ (U ∩ σ ⁻¹' V)) := hG.inter (hU.inter (hV.preimage hσ.continuous))
    set N := connectedComponentIn (G ∩ (U ∩ σ ⁻¹' V)) y
    have hN : N ⊆ G ∩ (U ∩ σ ⁻¹' V) := connectedComponentIn_subset _ _
    have hσN : ∀ q ∈ N, σ q ∉ N := fun q hq hq' =>
      Set.disjoint_left.1 hUV (hN hq').2.1 (hN hq).2.2
    refine ⟨N, hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn ⟨hy, hyU, hyV⟩), N,
      fun B hB => ?_⟩
    refine (hB.subset_or_disjoint hσ.continuous isPreconnected_connectedComponentIn
      (fun q hq => (hN hq).1) fun q hq h1 => hσN q hq (h1.symm ▸ hq)).imp
      (fun h1 q hq => ⟨fun _ => hq, fun _ => h1 hq⟩) fun h1 q hq =>
        ⟨fun h2 => absurd h2 (Set.disjoint_left.1 h1 hq), fun h2 => absurd h2 (hσN q hq)⟩

/-- Halves outside small neighbourhoods of a finite set tend to a half along an ultrafilter. -/
theorem IsRealStructure.exists_half_of_ultrafilter [CompactSpace Y] (hσ : IsRealStructure σ)
    {Q : Finset Y} (hQ : ∀ y, σ y ∈ Q ↔ y ∈ Q) {α : Type*} {l : Ultrafilter α} {B : α → Set Y}
    (hB : ∀ G, IsOpen G → (∀ q ∈ G, σ q ∈ G) → Disjoint (closure G) ↑Q →
      ∀ᶠ a in l, IsHalfIn σ (B a) G) :
    ∃ A : Set Y, IsClosed A ∧ (∀ y, y ∈ A ∨ σ y ∈ A) ∧ (∀ y ∈ A, σ y ∈ A → σ y = y) ∧
      ∀ W, IsOpen W → ↑Q ⊆ W → ∀ᶠ a in l, ∀ y ∉ W, y ∈ B a ↔ y ∈ A := by
  set A₀ : Set Y := {y | y ∉ Q ∧ ∀ᶠ a in l, y ∈ B a}
  have hQc : IsClosed (Q : Set Y) := Q.finite_toSet.isClosed
  -- near a point off `Q` the sets are halves and do not change
  have h1 : ∀ y ∉ Q, ∃ G, IsOpen G ∧ y ∈ G ∧ Disjoint G ↑Q ∧ ∀ᶠ a in l, IsHalfIn σ (B a) G := by
    intro y hy
    obtain ⟨C, hCy, hC, hCQ⟩ := exists_mem_nhds_isClosed_subset (hQc.isOpen_compl.mem_nhds hy)
    have hcl : closure (interior C ∪ σ ⁻¹' interior C) ⊆ C ∪ σ ⁻¹' C :=
      closure_minimal (union_subset_union interior_subset (preimage_mono interior_subset))
        (hC.union (hC.preimage hσ.continuous))
    have hdis : Disjoint (closure (interior C ∪ σ ⁻¹' interior C)) ↑Q :=
      Set.disjoint_left.2 fun q hq hqQ => (hcl hq).elim (fun h => hCQ h hqQ)
        fun h => hCQ h ((hQ q).2 hqQ)
    have ho : IsOpen (interior C ∪ σ ⁻¹' interior C) :=
      isOpen_interior.union (isOpen_interior.preimage hσ.continuous)
    exact ⟨_, ho, Or.inl (mem_interior_iff_mem_nhds.2 hCy), hdis.mono_left subset_closure,
      hB _ ho (fun q hq => hq.elim (fun h => Or.inr (by rwa [mem_preimage, hσ.involutive q]))
        Or.inl) hdis⟩
  have h2 : ∀ y ∉ Q, ∃ N ∈ 𝓝 y, ∀ᶠ a in l, ∀ q ∈ N, q ∈ B a ↔ q ∈ A₀ := by
    intro y hy
    obtain ⟨G, hG, hyG, hGQ, hGB⟩ := h1 y hy
    obtain ⟨N, hN, P, hP⟩ := hσ.exists_nhds_isHalfIn hG hyG
    obtain ⟨P', hP'⟩ : ∃ P' : Set Y, ∀ᶠ a in l, ∀ q ∈ N, q ∈ B a ↔ q ∈ P' := by
      rcases Ultrafilter.eventually_or.1 (hGB.mono fun a ha => hP _ ha) with h | h
      exacts [⟨P, h⟩, ⟨σ ⁻¹' P, h⟩]
    refine ⟨N ∩ G, inter_mem hN (hG.mem_nhds hyG), hP'.mono fun a ha q hq => ?_⟩
    rw [ha q hq.1]
    refine ⟨fun h => ⟨Set.disjoint_left.1 hGQ hq.2, hP'.mono fun b hb => (hb q hq.1).2 h⟩,
      fun h => ?_⟩
    obtain ⟨b, hb, hb'⟩ := (h.2.and hP').exists
    exact (hb' q hq.1).1 hb
  -- so the limit is a half off `Q`
  have h3 : IsHalfIn σ A₀ (Q : Set Y)ᶜ := by
    refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, fun q hq h => hq ((hQ q).1 h), fun q hq => ?_,
      fun q hq hq1 hq2 => ?_⟩
    · obtain ⟨G, hG, hyG, hGQ, hGB⟩ := h1 y hy.1
      obtain ⟨N, hN, hNB⟩ := h2 y hy.1
      obtain ⟨a, ha, ha'⟩ := (hGB.and hNB).exists
      filter_upwards [hN, ha.isOpen_diff.mem_nhds ⟨hyG, fun h => hy.2 ((ha' y
        (mem_of_mem_nhds hN)).1 h)⟩] with q hq hq'
      exact ⟨Set.disjoint_left.1 hGQ hq'.1, fun h => hq'.2 ((ha' q hq).2 h)⟩
    · obtain ⟨G, -, hqG, -, hGB⟩ := h1 q hq
      exact (Ultrafilter.eventually_or.1 (hGB.mono fun a ha => ha.mem_or_mem q hqG)).imp
        (fun h => ⟨hq, h⟩) fun h => ⟨fun h' => hq ((hQ q).1 h'), h⟩
    · obtain ⟨G, -, hqG, -, hGB⟩ := h1 q hq
      obtain ⟨a, ha, ha1, ha2⟩ := (hGB.and (hq1.2.and hq2.2)).exists
      exact ha.apply_eq q hqG ha1 ha2
  have h4 : ∀ y ∉ Q, y ∈ closure A₀ ↔ y ∈ A₀ := fun y hy => by
    refine ⟨fun h => by_contra fun h' => ?_, fun h => subset_closure h⟩
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h _ h3.isOpen_diff ⟨hy, h'⟩
    exact hq.2 hq'
  refine ⟨closure A₀, isClosed_closure, fun y => ?_, fun y hy hy' => ?_, fun W hW hQW => ?_⟩
  · by_contra! h
    have hO : IsOpen (((closure A₀)ᶜ ∩ σ ⁻¹' (closure A₀)ᶜ) ∩ (↑Q \ {y})ᶜ) :=
      (isClosed_closure.isOpen_compl.inter (isClosed_closure.isOpen_compl.preimage
        hσ.continuous)).inter (Q.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨U, -, -, hU, -, q, hq, hqy⟩ := SurfaceHomogeneous.exists_nhd_diff_singleton hO
      (x := y) ⟨h, fun h' => h'.2 rfl⟩
    have hqQ : q ∉ Q := fun h' => (hU hq).2 ⟨h', hqy⟩
    exact (h3.mem_or_mem q hqQ).elim (fun h' => (hU hq).1.1 (subset_closure h'))
      fun h' => (hU hq).1.2 (subset_closure h')
  · by_cases hyQ : y ∈ Q
    · by_contra hfix
      obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation (Ne.symm hfix)
      have hO : IsOpen ((U ∩ σ ⁻¹' V) ∩ (↑Q \ {y})ᶜ) := (hU.inter (hV.preimage hσ.continuous)).inter
        (Q.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl
      obtain ⟨N, hN, hyN, hNO, hNc, -⟩ := SurfaceHomogeneous.exists_nhd_diff_singleton hO
        (x := y) ⟨⟨hyU, hyV⟩, fun h' => h'.2 rfl⟩
      have hne : ∀ q ∈ N, σ q ≠ q := fun q hq h =>
        Set.disjoint_left.1 hUV (hNO hq).1.1 (h ▸ (hNO hq).1.2)
      -- a point of the limit near `y`, and one near `σ y`
      obtain ⟨q, hqN, hq⟩ := mem_closure_iff.1 hy N hN hyN
      obtain ⟨q', hqN', hq'⟩ := mem_closure_iff.1 hy' (σ ⁻¹' N) (hN.preimage hσ.continuous)
        (by rwa [mem_preimage, hσ.involutive y])
      have hσq' : σ q' ∉ Q := fun h => hq'.1 ((hQ q').1 h)
      have hNA : N \ {y} ⊆ A₀ := (h3.subset_or_disjoint hσ.continuous hNc
        (fun p hp h => (hNO hp.1).2 ⟨h, hp.2⟩) fun p hp => hne p hp.1).resolve_right fun h =>
          Set.disjoint_left.1 h ⟨hqN, fun h' => hq.1 (h' ▸ hyQ)⟩ hq
      have h5 : σ q' = q' := h3.apply_eq q' hq'.1 hq' (hNA ⟨hqN', fun h => hσq' (h ▸ hyQ)⟩)
      exact hne (σ q') hqN' (by rw [h5, h5])
    · exact h3.apply_eq y hyQ ((h4 y hyQ).1 hy) ((h4 _ fun h => hyQ ((hQ y).1 h)).1 hy')
  · have h5 : ∀ᶠ a in l, ∀ y ∈ Wᶜ, y ∈ B a ↔ y ∈ A₀ := by
      refine hW.isClosed_compl.isCompact.induction_on (p := fun s => ∀ᶠ a in l, ∀ y ∈ s,
        y ∈ B a ↔ y ∈ A₀) (by simp) (fun s t hst h => h.mono fun a ha y hy => ha y (hst hy))
        (fun s t hs ht => (hs.and ht).mono fun a ha y hy => hy.elim (ha.1 y) (ha.2 y))
        fun y hy => ?_
      obtain ⟨N, hN, h⟩ := h2 y fun h => hy (hQW h)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩
    exact h5.mono fun a ha y hy => (ha y hy).trans (h4 y fun h => hy (hQW h)).symm

/-- **Halves of the surfaces tend to a half of the limit.** -/
theorem IsLimit.exists_side {V : Type*} [NormedAddCommGroup V] {α : Type*} {l : Ultrafilter α}
    {D S : α → Type} [∀ a, TopologicalSpace (D a)] [∀ a, ChartedSpace ℂ (D a)]
    [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (EuclideanHalfSpace 2) (S a)]
    {τ : ∀ a, D a → D a} {g : ∀ a, D a → V} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] {σ : Y → Y} {Q : Finset Y} {h : Y → V} {ψ : ∀ a, Y → D a}
    (H : IsLimit (l : Filter α) τ g σ Q h ψ) {ι : ∀ a, S a → D a}
    (hι : ∀ a, IsHalf (τ a) (ι a)) :
    ∃ A : Set Y, IsClosed A ∧ (∀ y, y ∈ A ∨ σ y ∈ A) ∧ (∀ y ∈ A, σ y ∈ A → σ y = y) ∧
      ∀ W, IsOpen W → ↑Q ⊆ W → ∀ᶠ a in l, ∀ y ∉ W, ψ a y ∈ range (ι a) ↔ y ∈ A := by
  refine H.isRealStructure.exists_half_of_ultrafilter (B := fun a => ψ a ⁻¹' range (ι a)) H.mem_iff
    fun G hG hσG hGQ => ?_
  filter_upwards [H.eventually_embedding (closure G)ᶜ isClosed_closure.isOpen_compl
    (Set.disjoint_left.1 hGQ.symm)] with a ⟨O, hO, hGO, hinj, hψ⟩
  rw [compl_compl] at hGO
  have hG' : G ⊆ O := subset_closure.trans hGO
  refine ⟨?_, hσG, fun q hq => ?_, fun q hq hq1 hq2 => ?_⟩
  · exact ContinuousOn.isOpen_inter_preimage (fun q hq =>
      (hψ q (hG' hq)).1.continuousAt.continuousWithinAt) hG
        (hι a).isClosedEmbedding.isClosed_range.isOpen_compl
  · rw [mem_preimage, mem_preimage, (hψ q (hG' hq)).2]
    exact (hι a).mem_or_mem (ψ a q)
  · obtain ⟨s, hs⟩ := hq1
    rw [mem_preimage, (hψ q (hG' hq)).2, ← hs] at hq2
    refine hinj (hG' (hσG q hq)) (hG' hq) ?_
    rw [(hψ q (hG' hq)).2, ← hs, (hι a).apply_eq s hq2]

end BareCurves
