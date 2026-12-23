import Canon.BorderedKnot.Complex

/-!
# The arcs of a row are read at the ends of its strands only

The one-manifold of a crossing, a maximum or a minimum is given by a function on all pairs of a line
and a number. Two functions with the same values at the ends `1, …, m` of the strands of both lines
make the same operations adapted, and the same strands below the row.
-/

namespace Checks.BorderedArcs

open BorderedKnot BorderedKnot.DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- A matching of the ends of the strands is read at these ends only. -/
theorem isOrientedMatching_of_eqOn (h : ∀ p ∈ boundaryPoints m₂ m₁, W p = W' p)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) : IsOrientedMatching m₂ S₂ m₁ S₁ W' := by
  intro p hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hW p hp
  have h₅ := h _ h₁
  rw [← h p hp]
  exact ⟨h₁, h₅ ▸ h₂, h₃, h₄⟩

/-- The numbers of occupied intervals that a one-manifold allows depend only on the partners of the
ends of the strands. -/
theorem allowsOccupied_of_eqOn (h : ∀ p ∈ boundaryPoints m₂ m₁, W p = W' p)
    (hW : AllowsOccupied m₂ k₂ m₁ k₁ W) : AllowsOccupied m₂ k₂ m₁ k₁ W' := by
  obtain ⟨s, hs, h₂, h₁⟩ := hW
  have hl : ∀ t ∈ Finset.Icc 1 m₂, W (.inl t) = W' (.inl t) := fun t ht =>
    h _ (Finset.inl_mem_disjSum.2 ht)
  have hr : ∀ t ∈ Finset.Icc 1 m₁, W (.inr t) = W' (.inr t) := fun t ht =>
    h _ (Finset.inr_mem_disjSum.2 ht)
  refine ⟨s, hs.trans_eq ?_, h₂.trans ?_, h₁.trans ?_⟩
  · rw [Finset.filter_congr fun t ht => by rw [hl t ht]]
  · rw [Finset.filter_congr fun t ht => by rw [hl t ht]]
  · rw [Finset.filter_congr fun t ht => by rw [hr t ht]]

/-- Whether operations are adapted to a one-manifold depends only on the partners of the ends of the
strands. -/
theorem isAdapted_of_eqOn {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (h : ∀ p ∈ boundaryPoints m₂ m₁, W p = W' p) (hW : X.IsAdapted W) : X.IsAdapted W' := by
  obtain ⟨⟨h₁, h₂, gr, h₃, h₄, h₅⟩, h₆⟩ := hW
  refine ⟨⟨isOrientedMatching_of_eqOn h h₁, h₂, gr, fun x p hp => ?_, h₄,
    fun x as y b hb p hp => ?_⟩, fun hX => allowsOccupied_of_eqOn h (h₆ hX)⟩
  · rw [← h p hp]; exact h₃ x p hp
  · rw [← h p hp]; exact h₅ x as y b hb p hp

/-- Operations are adapted to both or to neither of two functions that agree at the ends of the
strands. -/
theorem isAdapted_iff_of_eqOn {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (h : ∀ p ∈ boundaryPoints m₂ m₁, W p = W' p) : X.IsAdapted W ↔ X.IsAdapted W' :=
  ⟨isAdapted_of_eqOn h, isAdapted_of_eqOn fun p hp => (h p hp).symm⟩

/-- A strand below a row is followed through the ends of the strands of the row only. -/
theorem isStrandBelow_of_eqOn (h : ∀ p ∈ boundaryPoints m₂ m₁, W p = W' p)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) {f : ℕ → ℕ}
    (hf : ∀ s ∈ Finset.Icc 1 m₁, f s ∈ Finset.Icc 1 m₁) {t u : ℕ} (ht : t ∈ Finset.Icc 1 m₂)
    (hs : IsStrandBelow W f t u) : IsStrandBelow W' f t u := by
  have ht' : Sum.inl t ∈ boundaryPoints m₂ m₁ := Finset.inl_mem_disjSum.2 ht
  unfold IsStrandBelow at hs ⊢
  rw [← h _ ht']
  suffices key : ∀ q, Relation.ReflTransGen
      (fun p q => ∃ s, p = .inr s ∧ q = W (.inr (f s))) (W (.inl t)) q →
      q ∈ boundaryPoints m₂ m₁ ∧ Relation.ReflTransGen
        (fun p q => ∃ s, p = .inr s ∧ q = W' (.inr (f s))) (W (.inl t)) q from (key _ hs).2
  intro q hq
  induction hq with
  | refl => exact ⟨(hW _ ht').1, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨s, rfl, rfl⟩ := hstep
    have hs : Sum.inr (f s) ∈ boundaryPoints m₂ m₁ :=
      Finset.inr_mem_disjSum.2 (hf s (Finset.inr_mem_disjSum.1 ih.1))
    exact ⟨(hW _ hs).1, ih.2.tail ⟨s, rfl, h _ hs⟩⟩

/-- The condition on the product of a row with the rows above it reads the one-manifold of the row
at the ends of its strands only. -/
theorem isTypeDBelow_of_eqOn {P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {X : DAOperations m₁ k₁ S₁ 0 0 ∅}
    (h : ∀ p ∈ boundaryPoints m₂ m₁, W p = W' p) (hP : IsTypeDBelow P W X) :
    IsTypeDBelow P W' X := by
  obtain ⟨hB, hg⟩ := hP
  refine ⟨hB, fun f hf => ?_⟩
  obtain ⟨g, hg₁, hg₂⟩ := hg f hf
  refine ⟨g, hg₁, fun hM t ht => ?_⟩
  have hM' := isOrientedMatching_of_eqOn (fun p hp => (h p hp).symm) hM
  refine isStrandBelow_of_eqOn h hM' (fun s hs => ?_) ht (hg₂ hM' t ht)
  have := (hf.1.1 (.inl s) (Finset.inl_mem_disjSum.2 hs)).1
  exact Finset.inl_mem_disjSum.1 this

/-- The arcs of a crossing may be changed at every number that is not the end of a strand: the
conditions that use them stay the same. -/
theorem iff_of_eqOn_crossingArcs {i : ℕ} (hi : 1 ≤ i) (hm : i + 1 ≤ m₁)
    (hW : ∀ p ∈ boundaryPoints m₁ m₁, W p = crossingArcs i p) :
    (∀ p ∈ boundaryPoints m₁ m₁, W p ∈ boundaryPoints m₁ m₁) ∧
      (∀ X : DAOperations m₁ k₂ S₂ m₁ k₁ S₁, X.IsAdapted W ↔ X.IsAdapted (crossingArcs i)) ∧
      ∀ (P : DAOperations m₁ k₂ S₂ m₁ k₁ S₁) (X : DAOperations m₁ k₁ S₁ 0 0 ∅),
        IsTypeDBelow P W X ↔ IsTypeDBelow P (crossingArcs i) X := by
  refine ⟨fun p hp => ?_, fun X => isAdapted_iff_of_eqOn hW, fun P X =>
    ⟨isTypeDBelow_of_eqOn hW, isTypeDBelow_of_eqOn fun p hp => (hW p hp).symm⟩⟩
  have key : ∀ t ∈ Finset.Icc 1 m₁, Equiv.swap i (i + 1) t ∈ Finset.Icc 1 m₁ := by
    intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    rcases eq_or_ne t i with rfl | h₁
    · rw [Equiv.swap_apply_left]; omega
    · rcases eq_or_ne t (i + 1) with rfl | h₂
      · rw [Equiv.swap_apply_right]; omega
      · rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [hW p hp]
  rcases p with t | t
  · exact Finset.inr_mem_disjSum.2 (key t (Finset.inl_mem_disjSum.1 hp))
  · exact Finset.inl_mem_disjSum.2 (key t (Finset.inr_mem_disjSum.1 hp))

end Checks.BorderedArcs
