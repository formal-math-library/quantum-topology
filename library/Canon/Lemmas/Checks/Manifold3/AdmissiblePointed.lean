import Canon.Lemmas.Checks.Manifold3.AdmissibleDomains

/-!
# Admissible pointed Heegaard diagrams

The circles of a pointed Heegaard diagram cross transversally, so there are crossing charts, and for
a diagram with a generator admissibility is the definition of Sarkar and Wang.

## Main results

* `Manifold3.IsPointedHeegaardDiagram.isAdmissibleDiagram_iff`
-/

open Set Checks.AdmissibleDomains

namespace Manifold3

/-- **A pointed Heegaard diagram with a generator is admissible exactly when for every generator `x`
every positive domain from `x` to `x` that avoids the basepoints is zero.**  The boundary of a
domain is read in crossing charts `c`. -/
theorem IsPointedHeegaardDiagram.isAdmissibleDiagram_iff {M : Type*} [TopologicalSpace M]
    [T2Space M] {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (hgen : ∃ x, IsGenerator α β x) :
    ∃ c : M → OpenPartialHomeomorph (H₁ ∩ H₂ : Set M) ℂ,
      (∀ p ∈ circleSet α ∩ circleSet β,
        IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p (c p)) ∧
      (IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) ↔
        ∀ x, IsGenerator α β x → ∀ φ : Region (H₁ ∩ H₂) (circleSet α) (circleSet β) → ℤ,
          IsDomain c x x φ → (∀ i, coefficient φ (w i) = 0) →
            (∀ p ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), 0 ≤ coefficient φ p) → φ = 0) := by
  classical
  have s : (H₁ ∩ H₂ : Set M) := ⟨w ⟨0, h.basepoint_pos⟩, (h.basepoint_mem _).1⟩
  have e : OpenPartialHomeomorph (H₁ ∩ H₂ : Set M) ℂ :=
    { toFun := fun _ => 0
      invFun := fun _ => s
      source := ∅
      target := ∅
      map_source' := fun _ => id
      map_target' := fun _ => id
      left_inv' := fun _ h => h.elim
      right_inv' := fun _ h => h.elim
      open_source := isOpen_empty
      open_target := isOpen_empty
      continuousOn_toFun := continuousOn_empty _
      continuousOn_invFun := continuousOn_empty _ }
  have hc (p : M) : ∃ c, p ∈ circleSet α ∩ circleSet β →
      IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c := by
    by_cases hp : p ∈ circleSet α ∩ circleSet β
    · exact (h.transverse p hp).imp fun c hc _ => hc
    · exact ⟨e, fun h => (hp h).elim⟩
  choose c hc using hc
  refine ⟨c, hc, (Checks.AdmissibleDomains.isAdmissibleDiagram_iff hc hgen).trans ?_⟩
  simp only [forall_mem_range]

end Manifold3
