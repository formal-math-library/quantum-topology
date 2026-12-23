/-
Cancelling pairs of generators keeps the gradings on strands.
-/
import Canon.Lemmas.BorderedKnot.Multigraded.Equivalence

/-!
# Cancellation and gradings on strands

An arrow with coefficient one joins generators with the same value on every strand.  So what remains
after cancelling pairs joined by such arrows keeps the grading, and so does its equivalence with the
bimodule.

## Main results

* `ComparisonTheorems.Strands.IsHomogeneous.cancel`: the operations that remain keep the grading.
* `ComparisonTheorems.Strands.isKeptAlong_cancel`: the equivalence keeps it.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot SliceAlgebra DAOperations FurtherTheory

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {ι : Type} {e e' : ℕ → ι}
  {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {a : X.Gen → ι → ℚ} {Pair : X.Gen → X.Gen → Prop}

/-- Copies of a bimodule that are joined by identities keep the grading. -/
theorem IsHomogeneous.joinedCopies {J : Type} [Fintype J] {r : J → J → Prop} {deg : J → ℤ}
    (h : IsHomogeneous (X := X) (Y := X) e e' a a X.op) :
    IsHomogeneous (X := X.joinedCopies r deg) (Y := X.joinedCopies r deg) e e' (fun g => a g.1)
      (fun g => a g.1) (X.joinedCopies r deg).op := fun g as h' c hc s => by
  rcases coeff_joinedCopies_op hc with ⟨-, hc⟩ | ⟨rfl, hg, -, rfl⟩
  · exact h g.1 as h'.1 c hc s
  · rw [strandWeight_nil, strandWeight_idem]
    exact congrArg (a · s + 0) hg

/-- The two generators of a pair have the same value on every strand. -/
theorem IsHomogeneous.pair_eq (h : IsHomogeneous (X := X) (Y := X) e e' a a X.op)
    (hP : X.IsCancellable Pair) {g g' : X.Gen} (hg : Pair g g') : a g = a g' := funext fun s => by
  have := h g [] g' _ (hP.arrow hg) s
  rwa [strandWeight_nil, strandWeight_idem, add_zero, add_zero] at this

/-- **What remains after cancellation keeps the grading.** -/
theorem IsHomogeneous.cancel (h : IsHomogeneous (X := X) (Y := X) e e' a a X.op)
    (hP : X.IsCancellable Pair) :
    IsHomogeneous (X := X.cancel Pair) (Y := X.cancel Pair) e e' (fun g => a g.1) (fun g => a g.1)
      (X.cancel Pair).op := fun g as g' c hc =>
  hP.cancel_induction (fun x u y d => ∀ s, a x s + strandWeight m₁ S₁ e' (inputWeight u) s =
      a y s + strandWeight m₂ S₂ e d.totalWeight s) h
    (fun x u t p v y d₁ d₂ d h1 hp h2 hm s => by
      have h3 := congrFun (h.pair_eq hP hp) s
      rw [strandWeight_append, strandWeight_add (PureElement.totalWeight_mul hm)]
      linarith [h1 s, h2 s]) g as g' c hc

/-- **Cancellation is an equivalence that keeps the grading.** -/
theorem isKeptAlong_cancel (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hA : X.IsGradedBy W) (h : IsHomogeneous (X := X) (Y := X) e e' a a X.op) :
    IsKeptAlong W e e' ⟨X.cancel Pair, fun g => a g.1⟩ ⟨X, a⟩ := by
  obtain ⟨F, H, he⟩ := hP.exists_relabelling_cancel
  have hD := joinedCopies_isDABimodule hX coneDegree_succ coneArrow_sq
  have hg : GradedOperations.IsGraded e e' ⟨_, _⟩ := h.joinedCopies.cancel hP.sourcePairs
  refine ⟨F, H, he.isDABimodule (hP.sourcePairs.isDABimodule_cancel hD),
    he.isGradedBy (hP.sourcePairs.isGradedBy_cancel hD
      (joinedCopies_isGradedBy hX hA coneDegree_succ coneArrow_sq)), hg.of_relabelling he ?_⟩
  rintro ⟨⟨g, i, j⟩, hg⟩
  fin_cases i <;> rfl

end ComparisonTheorems.Strands
