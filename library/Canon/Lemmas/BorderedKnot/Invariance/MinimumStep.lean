/-
A minimum one place to the right as a minimum with two crossings above it.
-/
import Canon.Lemmas.BorderedKnot.BoxAdapted
import Canon.Lemmas.BorderedKnot.Invariance.Cancelled
import Canon.Lemmas.BorderedKnot.MinimumBimodule

/-!
# A minimum one place to the right

The minimum at `p + 1` differs by the names of its generators from what remains of the minimum at
`p` with two crossings above it after cancellation, so it is equivalent to that product.

## Main results

* `BorderedKnot.exists_relabelling_nextMinimum`: the names of the generators.
* `BorderedKnot.exists_minimum_succ_equivalent`: the minimum at `p + 1` and the product.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations MinimumStack

attribute [local instance] Classical.propDecidable

variable {m k p : ℕ} {S : Finset ℕ}

/-- The arcs of a minimum moved along two crossings. -/
theorem throughArcs_minimum (p : ℕ) :
    throughArcs (throughArcs (minimumArcs p) (crossingArcs (p + 1))) (crossingArcs p) =
      minimumArcs (p + 1) := by
  funext x
  rcases x with t | t <;>
    simp only [throughArcs, pushPoint, pullPoint, minimumArcs, crossingArcs, shiftUp,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr, id] <;>
    grind

/-- A minimum with two crossings above it is graded by the arcs of the minimum one place to the
right. -/
theorem stack_isGradedBy (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    {M : DAOperations (m - 2) (k - 1) (minimumPoints (p + 1) S) m k (innerPoints p S)}
    (hM : M.IsDABimodule) (hMA : M.IsGradedBy (minimumArcs p)) :
    (stack M).IsDABimodule ∧ (stack M).IsGradedBy (minimumArcs (p + 1)) := by
  have hr : ∀ i, RunsThrough m m (crossingArcs i) := fun i =>
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  have hA := hcross (betweenPoints p S) (p + 1) (by omega) hm
  have hB := hcross S p hp (by omega)
  have hAa := positiveCrossing_isGradedBy (k := k) (S := betweenPoints p S) (i := p + 1)
    (m := m) (by omega) hm
  have hBa := positiveCrossing_isGradedBy (k := k) (S := S) (i := p) (m := m) hp (by omega)
  have h1 := (settled_of_through hA hAa (hr (p + 1))).isDABimodule_box hM hA
  have h2 := (settled_of_through hB hBa (hr p)).isDABimodule_box h1 hB
  have h3 := isGradedBy_box_of_through hMA hAa (hr (p + 1)) h1
  have h4 := isGradedBy_box_of_through h3 hBa (hr p) h2
  rw [throughArcs_minimum] at h4
  exact ⟨h2, h4⟩

/-- The next minimum is what remains of a minimum with two crossings above it after cancellation, up
to the names of the generators. -/
theorem exists_relabelling_nextMinimum {S₂ : Finset ℕ}
    {f : {z : IdemState m k // IsPreferred m p z.1} → List (PureElement m k (innerPoints p S)) →
      {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}
    (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    ∃ e, IsRelabelling (nextMinimum (inner S f))
      ((stack (inner S f)).cancel (minimumPair (i := p) (S := S) (inner S f))) e := by
  set e := Equiv.ofBijective _ (nextGen_bijective (f := f) (S := S) hp hm)
  refine ⟨e.symm, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x as y => ?_⟩
  all_goals obtain ⟨g, rfl⟩ := e.surjective x
  all_goals rw [e.symm_apply_apply]
  · exact left_unpaired hp hm ((isUnpaired_iff hp hm g.1).1 g.2)
  · rfl
  · exact (unpaired_gradings hone ((isUnpaired_iff hp hm g.1).1 g.2)).1
  · exact (unpaired_gradings hone ((isUnpaired_iff hp hm g.1).1 g.2)).2
  · obtain ⟨h, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    exact (nextMinimum_op hp hm g h as).symm

/-- The minimum at `p + 1` is, up to the names of its generators, equivalent to the minimum at
`p` with two crossings above it. -/
theorem exists_minimum_succ_equivalent
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    ∃ Y : DAOperations (m - 2) (k - 1) (minimumPoints (p + 1) S) m k S,
      (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S).IsRelabelledTo Y ∧
        Y.IsEquivalentAlong (minimumArcs (p + 1))
          (stack (reducedMinimumOver m k (minimumPoints (p + 1) S) p (innerPoints p S))) := by
  obtain ⟨h1, h2, h3⟩ := minimum_laws hcross p hp (by omega) (innerPoints p S)
    (innerPoints_subset hS hp hm) (innerPoints_legs hone)
  have hA := minimum_isGradedBy hcross hp (by omega) (innerPoints_subset hS hp hm)
    (innerPoints_legs hone)
  rw [minimumPoints_innerPoints] at h1 h2 h3 hA
  rw [minimum_succ p hp]
  obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
  rw [hf] at h1 h2 h3 hA ⊢
  obtain ⟨hX, hXA⟩ := stack_isGradedBy hp hm hcross h1 hA
  exact ⟨_, exists_relabelling_nextMinimum hp hm hone,
    (isCancellable hp hm h1 hX h2 h3).isEquivalentAlong_cancel hX hXA⟩

end BorderedKnot
