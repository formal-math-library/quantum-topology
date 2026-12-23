/-
Induction on links along crossing changes.
-/
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.UnlinkData

/-!
# Induction along crossing changes

Every link in `ℝ³` becomes trivial after changing a finite set of crossings of one of its plane
diagrams, so a property of links which is invariant under isotopy, holds for the trivial link and
passes from one side of a single crossing change to the other holds for every link.

## Main results

* `Knot.crossingChange_induction`: the induction principle.
-/

open scoped Manifold

open Diagram

namespace Knot

/-- **Induction along crossing changes.**  Let `P` be a property of the links of `ℝ³` with `n`
components that is invariant under isotopy and holds for the trivial link, and assume that for
every crossing of a plane diagram `D` some link projecting onto `D` has the property as soon as
some given link projecting onto `D` with this crossing changed has it.  Then `P` holds for every
link. -/
theorem crossingChange_induction {n : ℕ}
    {P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Prop}
    (hiso : ∀ L L', L.IsotopicB L' → P L → P L') (hunlink : P (unlink n))
    (hchange : ∀ (D : PlaneDiagram n), ∀ x ∈ D.crossings, ∃ L L', D.IsProjectionOf L ∧
      (D.switch {x}).IsProjectionOf L' ∧ (P L' → P L)) : ∀ L, P L := by
  classical
  have key : ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (D : PlaneDiagram n),
      (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ D.crossings →
      (D.switch S).IsDiagramOf (unlink n) → ∀ L, D.IsDiagramOf L → P L := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro D _ hD L hL
      rw [Finset.coe_empty, D.switch_empty] at hD
      exact hiso _ _ (hD.isotopic hL) hunlink
    | @insert x S hx ih =>
      intro D hS hD L hL
      rw [Finset.coe_insert, Set.insert_subset_iff] at hS
      obtain ⟨L₀, L₁, h₀, h₁, himp⟩ := hchange D x hS.1
      have hsymm : symmDiff ({x} : Set (EuclideanSpace ℝ (Fin 2))) S =
          ((insert x S : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext p
        simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          exacts [Or.inl h, Or.inr h]
        · rintro (rfl | h)
          exacts [Or.inl ⟨rfl, hx⟩, Or.inr ⟨h, fun e => hx (e ▸ h)⟩]
      have hP : P L₁ := ih (D.switch {x}) hS.2
        (by rw [D.switch_switch, hsymm]; exact hD) L₁ h₁.isDiagramOf
      exact hiso _ _ (h₀.isDiagramOf.isotopic hL) (himp hP)
  intro L
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨D₀, hc, h₀⟩ := D.exists_isDiagramOf_unlink
  obtain ⟨S, ⟨hS, rfl⟩, -⟩ := PlaneDiagram.existsUnique_switch_eq hc
  refine key ((D.finite_crossings.subset hS).toFinset) D ?_ ?_ L hD
  · rw [Set.Finite.coe_toFinset]
    exact hS
  · rw [Set.Finite.coe_toFinset]
    exact h₀

end Knot
