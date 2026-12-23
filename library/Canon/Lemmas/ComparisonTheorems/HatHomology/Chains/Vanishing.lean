/-
Lemmas only: the moves of diagrams keep the vanishing of the further points on periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.BP.FreeDiscPeriodic
import Canon.Lemmas.FloerAnalysis.LINK.Balanced

/-!
# Vanishing on periodic domains along moves

The further points of a marked diagram filter its hat complex when every periodic domain off the
basepoints has sum zero over them.  Periodic domains follow the moves with their values at the
marked points, so this condition is kept by every move, whether or not the diagrams are admissible.

## Main results

* `ComparisonTheorems.HatHomology.vanishesOnPeriodic_of_moveStep`: one move.
* `ComparisonTheorems.HatHomology.vanishesOnPeriodic_of_moveSteps`: a chain of moves.
* `ComparisonTheorems.HatHomology.vanishesOnPeriodic_stabilised`: one more pair of basepoints.
-/

open Set Function Manifold3 Relation FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The condition passes along an injective map which carries domains and marked points. -/
theorem vanishesOnPeriodic_of_carries {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} {f : D.Surface → D'.Surface} (hf : Injective f)
    (hw : f '' range D.w = range D'.w) (hz : f '' (z : Set D.Surface) = z')
    (hc : CarriesDomains D D' f (range D.w ∪ z)) (h : D.VanishesOnPeriodic z) :
    D'.VanishesOnPeriodic z' := by
  classical
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  intro ψ hψ
  obtain ⟨φ, hφ, hv⟩ := hc.2 ψ (isSplit_of_isPeriodicDomain
    (isClosed_iUnion_of_finite fun i => (D'.isClosed_circles i).1)
    (isClosed_iUnion_of_finite fun i => (D'.isClosed_circles i).2)
    (fun _ => D'.exists_isCrossingChart) hψ)
  have himg : z' = z.image f := by rw [← Finset.coe_inj, Finset.coe_image, hz]
  rw [himg, Finset.sum_image hf.injOn,
    ← h φ (isPeriodicDomain_of_isSplit hφ fun y hy => (hv y (Or.inl hy)).trans
      (hψ.2.1 _ (hw ▸ mem_image_of_mem f hy)))]
  exact Finset.sum_congr rfl fun p hp => (hv p (Or.inr hp)).symm

/-- The marked points of a diagram whose further points filter are off the circles. -/
theorem notMem_circleSet_of_mem_marks {D : PointedDiagram} {z : Finset D.Surface}
    (h : D.VanishesOnPeriodic z) {y : D.Surface} (hy : y ∈ range D.w ∪ (z : Set D.Surface)) :
    y ∉ circleSet D.lower ∪ circleSet D.upper := by
  rcases hy with ⟨m, rfl⟩ | hy
  · exact D.w_notMem m
  · exact notMem_circleSet_of_vanishesOnPeriodic h hy

/-- **Moves keep the vanishing** of the further points on periodic domains. -/
theorem vanishesOnPeriodic_of_moveStep {P Q : MarkedDiagram}
    (h : MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨Q.1, (Q.2 : Set Q.1.Surface)⟩)
    (hP : P.1.VanishesOnPeriodic P.2) : Q.1.VanishesOnPeriodic Q.2 := by
  have hA := fun y hy => notMem_circleSet_of_mem_marks hP (y := y) hy
  rcases h with ⟨e, he, hz⟩ | ⟨e, hw, hz, hl, hu⟩ | ⟨e, hw, hz, hcase⟩ | h | h
  · exact vanishesOnPeriodic_of_carries e.injective he.2.2.2 hz
      (carriesDomains_of_isPointedDiffeomorphism hA he) hP
  · exact vanishesOnPeriodic_of_carries e.injective hw hz (carriesDomains_of_isotopies hA
      e.toHomeomorph ((finite_range Q.1.w).union Q.2.finite_toSet).isClosed
      ((image_union _ _ _).trans (congrArg₂ _ hw hz)).le hl hu) hP
  · exact vanishesOnPeriodic_of_carries e.injective hw hz (carriesDomains_of_handleslide hA
      e.toHomeomorph ((image_union _ _ _).trans (congrArg₂ _ hw hz)).le hcase) hP
  · exact h.vanishesOnPeriodic_iff.1 hP
  · exact h.vanishesOnPeriodic_iff.2 hP

/-- **Chains of moves keep the vanishing** of the further points on periodic domains. -/
theorem vanishesOnPeriodic_of_moveSteps {P Q : MarkedDiagram}
    (h : ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨Q.1, (Q.2 : Set Q.1.Surface)⟩)
    (hP : P.1.VanishesOnPeriodic P.2) : Q.1.VanishesOnPeriodic Q.2 := by
  have key : ∀ R : Σ E : PointedDiagram, Set E.Surface,
      ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ R →
      ∃ z : Finset R.1.Surface, (z : Set R.1.Surface) = R.2 ∧ R.1.VanishesOnPeriodic z := by
    intro R hR
    induction hR with
    | refl => exact ⟨P.2, rfl, hP⟩
    | @tail R S _ hstep ih =>
      obtain ⟨y, hy, hR⟩ := ih
      have hfin : S.2.Finite := finite_of_isMove hstep (hy ▸ y.finite_toSet)
      refine ⟨hfin.toFinset, hfin.coe_toFinset,
        vanishesOnPeriodic_of_moveStep (P := ⟨R.1, y⟩) (Q := ⟨S.1, hfin.toFinset⟩) ?_ hR⟩
      rw [hy, hfin.coe_toFinset]
      exact hstep
  obtain ⟨z, hz, hv⟩ := key _ h
  exact Finset.coe_injective hz ▸ hv

/-- **One more pair of basepoints** beside a further point keeps the vanishing. -/
theorem vanishesOnPeriodic_stabilised {D : PointedDiagram} {z : Finset D.Surface} {p : D.Surface}
    {ψ : ℂ → D.Surface} {O : Set ℂ} (h : IsFreeDisc D (z : Set D.Surface) p ψ O) (hp : p ∈ z)
    {z' : Finset D.Surface} (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p)
    (hD : D.VanishesOnPeriodic z) : h.stabilised.VanishesOnPeriodic z' := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  intro φ' hφ'
  have hball : ∀ {u : ℂ}, ‖u‖ ≤ 2 → u ∈ Metric.closedBall (0 : ℂ) 2 := fun hu =>
    mem_closedBall_zero_iff.2 hu
  obtain ⟨φ, hφ, hout, hsum⟩ := h.exists_isSplit_of_stabilised (isSplit_of_isPeriodicDomain
    (isClosed_iUnion_of_finite fun i => (h.stabilised.isClosed_circles i).1)
    (isClosed_iUnion_of_finite fun i => (h.stabilised.isClosed_circles i).2)
    (fun _ => h.stabilised.exists_isCrossingChart) hφ')
  have hw : ∀ y ∈ insert (ψ 0) (range D.w), φ' y = 0 := fun y hy =>
    hφ'.2.1 y (h.range_w.symm ▸ hy)
  have hoff : ∀ y ∈ range D.w ∪ ((z : Set D.Surface) \ {p}),
      y ∉ ψ '' Metric.closedBall (0 : ℂ) 2 := by
    rintro _ hy ⟨u, hu, rfl⟩
    exact h.notMem hu (hy.imp Or.inr id)
  have h0 := hD φ (isPeriodicDomain_of_isSplit hφ fun y hy => (hout y (hoff y (Or.inl hy))).trans
    (hw y (Or.inr hy)))
  rw [← Finset.add_sum_erase z φ hp] at h0
  have hne : ψ 1 ≠ ψ (-1) := fun he => by
    have := h.isDisc.injOn (h.subset (hball (by simp))) (h.subset (hball (by simp))) he
    norm_num at this
  have hz'' : z' = insert (ψ 1) (insert (ψ (-1)) (z.erase p)) := by
    rw [← Finset.coe_inj, hz', newPoints]
    ext y
    simp
    tauto
  have hm : ∀ u : ℂ, ‖u‖ ≤ 2 → ψ u ∉ z.erase p := fun u hu hy =>
    hoff _ (Or.inr (by simpa [and_comm] using hy)) (mem_image_of_mem ψ (hball hu))
  rw [hz'', Finset.sum_insert (by simpa [hne] using hm 1 (by simp)),
    Finset.sum_insert (hm (-1) (by simp)), ← add_assoc, ← hsum, hw (ψ 0) (Or.inl rfl), add_zero,
    ← h0]
  exact congrArg _ (Finset.sum_congr rfl fun y hy =>
    (hout y (hoff y (Or.inr (by simpa [and_comm] using hy)))).symm)

end ComparisonTheorems.HatHomology

end
