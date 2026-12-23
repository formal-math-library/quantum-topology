/-
Admissibility of a diagram that agrees with an admissible one away from the basepoint regions.
-/
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FloerAnalysis.Unblocked.Basic

/-!
# Admissibility away from the regions of the basepoints

A periodic domain that avoids the basepoints is zero on their regions.  So when the unblocked parts
of two diagrams are matched, the periodic domains of the one, carried back and continued by zero,
are periodic domains of the other, and admissibility is carried.

## Main results

* `FloerAnalysis.IsHolomorphicMatch.isAdmissible`
-/

noncomputable section

open Set Topology Manifold3

namespace FloerAnalysis.IsHolomorphicMatch

universe u

variable {S S' : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d d' k k' : ℕ}
  {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d' → Circle → S'} {w' : Fin k' → S'}

omit [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- A periodic domain vanishes on the regions of the basepoints. -/
theorem eq_zero_of_mem_region {ψ : S' → ℤ}
    (hψ : IsPeriodicDomain univ (circleSet α') (circleSet β') (range w') ψ) {y : S'} {i : Fin k'}
    (hy : y ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (w' i)) : ψ y = 0 := by
  rw [iUnion_union_distrib, compl_eq_univ_sdiff] at hy
  exact (hψ.1 _ (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩) y hy).trans
    (hψ.2.1 _ (mem_range_self i))

/-- **Admissibility is carried** between diagrams with matched unblocked parts. -/
theorem isAdmissible [CompactSpace S'] (h : IsHolomorphicMatch e α β w α' β' w')
    (hD : IsAdmissibleDiagram univ α β (range w)) :
    IsAdmissibleDiagram univ α' β' (range w') := by
  classical
  intro ψ hψ hpos y hy
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyConnectedSpace S' := ChartedSpace.locallyConnectedSpace ℂ S'
  have hclosed : ∀ {T : Type u} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {n : ℕ}
      {γ : Fin n → Circle → T}, HeegaardFloer.CurveFamily.IsCurveFamily γ →
        IsClosed (circleSet γ) := fun hγ =>
    isClosed_iUnion_of_finite fun j => (isCompact_range (hγ.continuous j)).isClosed
  set φ : S → ℤ := e.source.indicator (ψ ∘ e)
  have hφ : ∀ x ∈ e.source, φ x = ψ (e x) := fun x hx => indicator_of_mem hx _
  have hzero : ∀ i, ∀ x ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i),
      φ x = 0 := fun i x hx => h.indicator_eq_zero (fun _ _ => eq_zero_of_mem_region hψ) hx
  have hsplit : IsSplit (circleSet α) (circleSet β) φ := fun p => by
    by_cases hp : p ∈ e.source
    · exact Stab.exists_split_at e (fun _ hx => (h.mem_lower_iff hx).2)
        (fun _ hx => (h.mem_upper_iff hx).2)
        (isSplit_of_isPeriodicDomain (hclosed h.lower') (hclosed h.upper')
          (fun _ => MOV.exists_isCrossingChart_of_crosses h.lower' h.upper' h.crosses') hψ)
        hφ hp
    · obtain ⟨i, hi⟩ := h.region p hp
      refine ⟨_, IsOpen.connectedComponentIn ?_, hi, 0, 0, continuousOn_const, continuousOn_const,
        fun x hx => hzero i x hx.1⟩
      rw [iUnion_union_distrib]
      exact ((hclosed h.lower).union (hclosed h.upper)).isOpen_compl
  have key := hD φ (isPeriodicDomain_of_isSplit hsplit ?_) fun x hx => ?_
  · by_cases hyt : y ∈ e.target
    · have hys := e.map_target hyt
      have h1 := key (e.symm y) ⟨mem_univ _, fun h' => hy.2 (by
        have := h'.imp (h.mem_lower_iff hys).1 (h.mem_upper_iff hys).1
        rwa [e.right_inv hyt] at this)⟩
      rwa [hφ _ hys, e.right_inv hyt] at h1
    · obtain ⟨i, hi⟩ := h.region' y hyt
      exact eq_zero_of_mem_region hψ hi
  · rintro _ ⟨i, rfl⟩
    obtain ⟨q, -, hq⟩ := h.exists_notMem i
    exact hzero i _ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩))
  · by_cases hxs : x ∈ e.source
    · rw [hφ x hxs]
      exact hpos _ ⟨mem_univ _, fun h' => hx.2
        (h'.imp (h.mem_lower_iff hxs).2 (h.mem_upper_iff hxs).2)⟩
    · exact (indicator_of_notMem hxs _).ge

end FloerAnalysis.IsHolomorphicMatch
