/-
Chains of Reidemeister steps between diagrams of one link.
-/
import Canon.Diagram.MoveBound.Statements
import Canon.Lemmas.Diagram.UnorientedMoveRelations

/-!
# Chains of Reidemeister steps

A Reidemeister step is a Reidemeister move with isotopies of the plane before and after it, so
sequences of steps can be reversed and joined up to isotopy of the plane.  Diagrams of equivalent
unoriented links become diagrams of equivalent oriented ones after changing directions, so a bound
on the steps for oriented links gives one for unoriented links.

## Main results

* `LowDimensionalTopology.reidemeisterStep_symm`, `planeIsotopic_trans_reidemeisterStep`: a step can be
  undone and absorbs isotopies of the plane.
* `LowDimensionalTopology.exists_steps_trans`, `exists_steps_symm`: sequences of steps inside a set of
  diagrams can be joined and reversed.
* `LowDimensionalTopology.exists_steps_unoriented_of_oriented`: a bound on the steps for oriented links is
  one for unoriented links.

This file contains auxiliary lemmas only.
-/

open scoped Manifold

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

variable {k : ℕ} {D D' D'' : PlaneDiagram k}

/-- A Reidemeister step can be undone by a Reidemeister step. -/
theorem reidemeisterStep_symm (h : D.ReidemeisterStep D') : D'.ReidemeisterStep D := by
  obtain ⟨E, E', h₁, h₂, h₃⟩ := h
  exact ⟨E', E, h₃.symm, h₂.reverse, h₁.symm⟩

/-- An isotopy of the plane before a Reidemeister step is part of the step. -/
theorem planeIsotopic_trans_reidemeisterStep (h : D.PlaneIsotopic D')
    (h' : D'.ReidemeisterStep D'') : D.ReidemeisterStep D'' := by
  obtain ⟨E, E', h₁, h₂, h₃⟩ := h'
  exact ⟨E, E', h.trans h₁, h₂, h₃⟩

/-- Two sequences of steps inside a set `P`, the second starting where the first ends up to plane
isotopy, give one whose length is the sum of the two lengths. -/
theorem exists_steps_trans {P : PlaneDiagram k → Prop} {m m' : ℕ}
    (E : Fin (m + 1) → PlaneDiagram k)
    (hsteps : ∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) (hP : ∀ i, P (E i))
    (E' : Fin (m' + 1) → PlaneDiagram k)
    (hsteps' : ∀ i : Fin m', (E' i.castSucc).ReidemeisterStep (E' i.succ)) (hP' : ∀ i, P (E' i))
    (hglue : (E (Fin.last m)).PlaneIsotopic (E' 0)) :
    ∃ G : Fin (m + m' + 1) → PlaneDiagram k, G 0 = E 0 ∧
      (∀ i : Fin (m + m'), (G i.castSucc).ReidemeisterStep (G i.succ)) ∧ (∀ i, P (G i)) ∧
      (G (Fin.last (m + m'))).PlaneIsotopic (E' (Fin.last m')) := by
  refine ⟨fun i => if h : i.val ≤ m then E ⟨i, by omega⟩ else E' ⟨i.val - m, by omega⟩,
    by simp, fun i => ?_, fun i => ?_, ?_⟩
  · simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h₁ : i.val + 1 ≤ m
    · simp only [dif_pos h₁, dif_pos (show i.val ≤ m by omega)]
      exact hsteps ⟨i, by omega⟩
    · by_cases h₂ : i.val ≤ m
      · simp only [dif_neg h₁, dif_pos h₂]
        have hm' : 0 < m' := by omega
        have e₁ : (⟨i.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
        have e₂ : (⟨i.val + 1 - m, by omega⟩ : Fin (m' + 1)) = (⟨0, hm'⟩ : Fin m').succ :=
          Fin.ext (by simp; omega)
        rw [e₁, e₂]
        exact planeIsotopic_trans_reidemeisterStep hglue (hsteps' ⟨0, hm'⟩)
      · simp only [dif_neg h₁, dif_neg h₂]
        have e₂ : (⟨i.val + 1 - m, by omega⟩ : Fin (m' + 1)) =
            (⟨i.val - m, by omega⟩ : Fin m').succ := Fin.ext (by simp; omega)
        rw [e₂]
        exact hsteps' ⟨i.val - m, by omega⟩
  · beta_reduce
    split
    · exact hP _
    · exact hP' _
  · by_cases h : m' = 0
    · subst h
      simp only [Nat.add_zero, Fin.val_last, le_refl, dite_true]
      exact hglue
    · simp only [Fin.val_last, dif_neg (show ¬ m + m' ≤ m by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact PlaneIsotopic.refl _

/-- A sequence of steps inside a set `P` that ends, up to plane isotopy, at a diagram `D'` of `P`
gives one with the same length from `D'` back to the first diagram. -/
theorem exists_steps_symm {P : PlaneDiagram k → Prop} {m : ℕ} (E : Fin (m + 1) → PlaneDiagram k)
    (hsteps : ∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) (hP : ∀ i, P (E i))
    (hD' : P D') (hlast : (E (Fin.last m)).PlaneIsotopic D') :
    ∃ G : Fin (m + 1) → PlaneDiagram k, G 0 = D' ∧
      (∀ i : Fin m, (G i.castSucc).ReidemeisterStep (G i.succ)) ∧ (∀ i, P (G i)) ∧
      (G (Fin.last m)).PlaneIsotopic (E 0) := by
  refine ⟨fun i => if i = 0 then D' else E i.rev, by simp, fun i => ?_, fun i => ?_, ?_⟩
  · simp only [Fin.succ_ne_zero, if_false, Fin.rev_succ]
    have h := reidemeisterStep_symm (hsteps i.rev)
    rw [← Fin.rev_castSucc] at h
    by_cases hi : i.castSucc = 0
    · rw [if_pos hi]
      rw [hi, Fin.rev_zero] at h
      exact planeIsotopic_trans_reidemeisterStep hlast.symm h
    · rw [if_neg hi]
      exact h
  · beta_reduce
    split
    · exact hD'
    · exact hP _
  · by_cases h : m = 0
    · subst h
      simpa using hlast.symm
    · beta_reduce
      rw [if_neg (fun h' : Fin.last m = 0 => h (by simpa [Fin.ext_iff] using h')), Fin.rev_last]
      exact PlaneIsotopic.refl _

variable {D₁ D₂ : PlaneDiagram k}
  {L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- The union of the curves does not depend on their directions. -/
theorem isConnected_reorient (hD : D.IsConnected) (ε : Fin k → Bool) :
    (D.reorient ε).IsConnected := by
  have h : ∀ i, Set.range ((D.reorient ε) i) = Set.range (D i) := fun i =>
    Function.Surjective.range_comp (fun t => ⟨flipParam (ε i) t, flipParam_flipParam _ t⟩) (D i)
  unfold PlaneDiagram.IsConnected at hD ⊢
  simpa only [h] using hD

/-- **The bound for unoriented links from the one for oriented links.**  If any two connected
diagrams of equivalent oriented links with `N` crossings together are joined by at most `B N`
steps, then so are those of equivalent unoriented links, up to the directions of the last
diagram. -/
theorem exists_steps_unoriented_of_oriented {B : ℕ → ℕ}
    (hB : ∀ (k : ℕ) (A A' : PlaneDiagram k)
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      A.IsDiagramOf L → A'.IsDiagramOf L' → A.IsConnected → A'.IsConnected →
      0 < A.crossingNumber + A'.crossingNumber → L.Equivalent L' →
      ∃ m ≤ B (A.crossingNumber + A'.crossingNumber), ∃ E : Fin (m + 1) → PlaneDiagram k,
        E 0 = A ∧ (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).PlaneIsotopic A')
    (hD₁ : D₁.IsDiagramOf L₁) (hD₂ : D₂.IsDiagramOf L₂) (hc₁ : D₁.IsConnected)
    (hc₂ : D₂.IsConnected) {n : ℕ} (hn : D₁.crossingNumber + D₂.crossingNumber = n)
    (hpos : 0 < n) (h : L₁.UnorientedEquivalent L₂) :
    ∃ m ≤ B n, ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
      (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
      (E (Fin.last m)).UnorientedPlaneIsotopic D₂ := by
  obtain ⟨σ, ε, hσ⟩ := h
  obtain ⟨L₂', h₂, p₂⟩ := hD₂
  have h' : L₁.Equivalent (L₂.reorient ε) := by
    refine ⟨σ, ?_⟩
    have := hσ.reorient ε
    rwa [Knot.Link.reorient_reorient_self] at this
  have hn' : D₁.crossingNumber + (D₂.reorient ε).crossingNumber = n := by
    rw [crossingNumber_reorient, hn]
  obtain ⟨m, hm, E, h0, hsteps, hlast⟩ := hB k D₁ (D₂.reorient ε) L₁ (L₂.reorient ε) hD₁
    ⟨L₂'.reorient ε, h₂.reorient ε, p₂.reorient ε⟩ hc₁ (isConnected_reorient hc₂ ε)
    (hn' ▸ hpos) h'
  refine ⟨m, hn' ▸ hm, E, h0, hsteps, hlast.unorientedPlaneIsotopic.trans ⟨ε, ?_⟩⟩
  rw [reorient_reorient]
  exact PlaneIsotopic.refl D₂

end LowDimensionalTopology
