/-
The bimodule of a minimum and its reduced model with their gradings on strands.
-/
import Canon.Lemmas.BorderedKnot.MinimumProduct
import Canon.Lemmas.BorderedKnot.Multigraded.Cancelled
import Canon.Lemmas.BorderedKnot.Multigraded.Pieces

/-!
# The gradings of a minimum on strands

The bimodule of a minimum at `c > 1` is an iterated product with crossings, so its grading on
strands is the sum of those of the crossings.  Cancelling pairs of generators leads to the reduced
model.  On its generators the contributions of the crossings cancel, because the two ends of the
minimum lie on one strand and have opposite directions.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `ComparisonTheorems.Strands.isMinimumDefined`: the products that lead to the minimum are defined.
* `ComparisonTheorems.Strands.isKeptChain_minimum`: the minimum, with its grading, is equivalent to its
  reduced model with the grading zero.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot SliceAlgebra DAOperations FurtherTheory MinimumStack IteratedProduct

attribute [local instance] Classical.propDecidable

variable {m k p : ℕ} {S S₂ : Finset ℕ} {ι : Type} {e e' : ℕ → ι}

/-- The tensor products that lead to the bimodule of a minimum are defined. -/
theorem isMinimumDefined : ∀ {c : ℕ} {S : Finset ℕ}, c + 1 ≤ m → IsMinimumDefined m k S₂ c S
  | 0, _, _ | 1, _, _ => trivial
  | i + 2, S, hm => by
    have h : ∀ {m₂ k₂ : ℕ} {S₂ T : Finset ℕ} {j : ℕ}
        {X : DAOperations m₂ k₂ S₂ m k (T.image (Equiv.swap j (j + 1)))}, 1 ≤ j → j + 1 ≤ m →
        X.IsBoxDefined (positiveCrossing m k T j) := fun h1 h2 =>
      (settled_of_through positiveCrossing_isDABimodule (positiveCrossing_isGradedBy h1 h2)
        ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩).isBoxDefined
    exact ⟨isMinimumDefined (by omega), h (by omega) hm, h (by omega) (by omega)⟩

/-- A positive crossing with its grading, where `e` names the strands through the points above. -/
noncomputable abbrev gradedCrossing (m k : ℕ) (S : Finset ℕ) (i : ℕ) (e : ℕ → ι) :
    GradedOperations ι m k (S.image (Equiv.swap i (i + 1))) m k S :=
  ⟨positiveCrossing m k S i, fun g =>
    cornerGrading (e ∘ Equiv.swap i (i + 1)) (S.image (Equiv.swap i (i + 1))) i
      (CrossingState.corner g)⟩

/-- A crossing keeps its grading. -/
theorem isGraded_gradedCrossing (i : ℕ) (e : ℕ → ι) :
    (gradedCrossing m k S i e).IsGraded (e ∘ Equiv.swap i (i + 1)) e :=
  isGraded_positiveCrossing fun t _ => congrArg e (Equiv.swap_apply_self _ _ t).symm

/-- A graded bimodule with two crossings above it. -/
noncomputable abbrev gradedStack
    (M : GradedOperations ι (m - 2) (k - 1) S₂ m k (innerPoints p S)) (e : ℕ → ι) :
    GradedOperations ι (m - 2) (k - 1) S₂ m k S :=
  (M.box (gradedCrossing m k (betweenPoints p S) (p + 1) (e ∘ Equiv.swap p (p + 1)))).box
    (gradedCrossing m k S p e)

/-- The strands through the points above the minimum at `p` that has two crossings above it. -/
abbrev innerNames (p : ℕ) (e : ℕ → ι) : ℕ → ι :=
  (e ∘ Equiv.swap p (p + 1)) ∘ Equiv.swap (p + 1) (p + 1 + 1)

/-- The strands below a minimum do not change on the way up through the two crossings. -/
theorem innerNames_comp_shiftUp (p : ℕ) (e : ℕ → ι) :
    innerNames p e ∘ shiftUp p = e ∘ shiftUp (p + 1) := by
  funext t
  simp only [Function.comp_apply, shiftUp, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- The two ends of the minimum before the two crossings lie on one strand. -/
theorem innerNames_ends (he : e (p + 1) = e (p + 1 + 1)) :
    innerNames p e p = innerNames p e (p + 1) := by
  simp only [innerNames, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (show p ≠ p + 1 by omega) (show p ≠ p + 1 + 1 by omega),
    Equiv.swap_apply_of_ne_of_ne (show p + 1 + 1 ≠ p by omega) (show p + 1 + 1 ≠ p + 1 by omega),
    he]

/-- The gradings of the remaining generators vanish on every strand. -/
theorem unpaired_strands {f : {z : IdemState m k // IsPreferred m p z.1} →
      List (PureElement m k (innerPoints p S)) →
        {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}
    (hS : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) (he : e (p + 1) = e (p + 1 + 1)) {g : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .north) ∨ kind g = (.east, .south)) :
    (gradedStack ⟨inner S f, 0⟩ e).2 g = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_points (p := p) (S := S)
  have e1 : (e ∘ Equiv.swap p (p + 1)) p = e (p + 1) := congrArg e (Equiv.swap_apply_left _ _)
  have e2 : (e ∘ Equiv.swap p (p + 1)) (p + 1) = e p := congrArg e (Equiv.swap_apply_right _ _)
  have e3 : (e ∘ Equiv.swap p (p + 1)) (p + 1 + 1) = e (p + 1) :=
    (congrArg e (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))).trans he.symm
  funext s
  show 0 + cornerGrading (innerNames p e) (innerPoints p S) (p + 1) (kind g).1 s +
    cornerGrading (e ∘ Equiv.swap p (p + 1)) (betweenPoints p S) p (kind g).2 s = 0
  simp only [cornerGrading, innerNames, Function.comp_apply (f := e ∘ Equiv.swap p (p + 1)),
    Equiv.swap_apply_left, Equiv.swap_apply_right, e1, e2, e3, h1, h2, h3, h4, hS]
  rcases hg with hg | hg <;> rw [hg] <;> simp only [Corner.grading] <;> split_ifs <;> norm_num

/-- The reduced model at `p + 1`, with the grading zero, is equivalent to the one at `p` with two
crossings above it, with the gradings of the crossings. -/
theorem isKeptChain_stack (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) (he : e (p + 1) = e (p + 1 + 1)) :
    IsKeptChain (minimumArcs (p + 1)) (e ∘ shiftUp (p + 1)) e
      ⟨reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S, 0⟩ (gradedStack
        ⟨reducedMinimumOver m k (minimumPoints (p + 1) S) p (innerPoints p S), 0⟩ e) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hS' := innerPoints_subset hS hp hm
  have hone' := innerPoints_legs hone
  obtain ⟨h1, h2, h3⟩ := minimum_laws (k := k) hcross p hp (by omega) (innerPoints p S) hS' hone'
  have hA := minimum_isGradedBy (k := k) hcross hp (by omega) hS' hone'
  have hg : GradedOperations.IsGraded _ _ ⟨reducedMinimumOver m k _ p (innerPoints p S), 0⟩ :=
    isGraded_reducedMinimum (k := k) (e := innerNames p e ∘ shiftUp p) hS' hp (by omega) hone'
      (innerNames_ends he) fun _ _ => rfl
  rw [innerNames_comp_shiftUp] at hg
  rw [minimumPoints_innerPoints] at h1 h2 h3 hA hg
  rw [minimum_succ p hp]
  obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
  rw [hf] at h1 h2 h3 hA hg ⊢
  obtain ⟨hX, hXA⟩ := stack_isGradedBy hp hm hcross h1 hA
  obtain ⟨r, hr⟩ := exists_relabelling_nextMinimum (f := f) hp hm hone
  refine .trans _ _ _ (.rel _ _ (.inr ⟨r, hr, fun x => ?_⟩)) (.rel _ _ (.inl
    (isKeptAlong_cancel (isCancellable hp hm h1 hX h2 h3) hX hXA
      ((hg.box (isGraded_gradedCrossing _ _)).box (isGraded_gradedCrossing _ _)))))
  exact unpaired_strands hone he ((isUnpaired_iff hp hm (r x).1).1 (r x).2)

/-- Two crossings above equivalent graded bimodules. -/
theorem IsKeptChain.gradedStack (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    {M M' : GradedOperations ι (m - 2) (k - 1) S₂ m k (innerPoints p S)}
    (h : IsKeptChain (minimumArcs p) e' (innerNames p e) M M') :
    IsKeptChain (minimumArcs (p + 1)) e' e (gradedStack M e) (gradedStack M' e) := by
  rw [← throughArcs_minimum p]
  exact (h.box_outer (isGraded_gradedCrossing _ _) fun T hT hTW =>
    box_positiveCrossing_laws (by omega) hm T hT hTW).box_outer (isGraded_gradedCrossing _ _)
      fun T hT hTW => box_positiveCrossing_laws hp (by omega) T hT hTW

/-- **The bimodule of a minimum with its grading is equivalent to its reduced model with the grading
zero**, when the two ends of the minimum lie on one strand. -/
theorem isKeptChain_minimum : ∀ {c : ℕ}, 1 ≤ c → c + 1 ≤ m → ∀ {S}, S ⊆ Finset.Icc 1 m →
    (c ∈ S ↔ c + 1 ∉ S) → ∀ {e : ℕ → ι}, e c = e (c + 1) →
      IsKeptChain (minimumArcs c) (e ∘ shiftUp c) e ⟨reducedMinimum m k c S, 0⟩
        ⟨minimum m k c S, minimumGrading c S e⟩
  | 1, _, _, _, _, _, _, _ => .refl _
  | i + 2, _, hm, S, hS, hone, e, he => by
    have h : IsKeptChain _ _ _
        ⟨reducedMinimumOver m k (minimumPoints (i + 1) (innerPoints (i + 1) S)) (i + 1) _, 0⟩
        ⟨minimumOver m k (minimumPoints (i + 1) (innerPoints (i + 1) S)) (i + 1) _, _⟩ :=
      isKeptChain_minimum (by omega) (by omega) (innerPoints_subset hS (by omega) hm)
        (innerPoints_legs hone) (innerNames_ends he)
    rw [minimumPoints_innerPoints, innerNames_comp_shiftUp] at h
    exact .trans _ _ _ (isKeptChain_stack hS (by omega) hm hone he) (h.gradedStack (by omega) hm)

end ComparisonTheorems.Strands
