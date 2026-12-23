/-
The minimum as an iterated product with crossings, up to equivalence.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Step
import Canon.Lemmas.BorderedKnot.OccupiedIntervals

/-!
# Products of a minimum with crossings, up to equivalence

Equivalences along a one-manifold and renamings generate an equivalence relation of bimodules,
and two crossings above a minimum respect it.  The minimum at `p + 1` is related to the one at
`p` with the two crossings above it, so by induction the minimum at any place is related to the
iterated product that starts with the minimum at `1`.

This file contains lemmas and an auxiliary definition for them only.

## Main results

* `BorderedKnot.stack_isEquivalentChain`: two crossings respect equivalences.
* `BorderedKnot.minimum_isEquivalentChain_stack`: the minimum at `p + 1` and the product.
* `BorderedKnot.minimum_product_laws`: laws and equivalence of an iterated product.
* `BorderedKnot.minimum_laws_of_product`: the same for the bimodule of a minimum.
* `BorderedKnot.minimum_succ`: the bimodule of the minimum at `c + 1` is a product with two
  crossings.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations MinimumStack

namespace DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- A chain of equivalences along `W` and renamings, either way round. -/
def IsEquivalentChain (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ → DAOperations m₂ k₂ S₂ m₁ k₁ S₁ → Prop :=
  Relation.EqvGen fun P Q => P.IsEquivalentAlong W Q ∨ P.IsRelabelledTo Q

/-- For type D structures this is their equivalence. -/
theorem isEquivalentChain_iff {m k : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    {P Q : DAOperations m k S 0 0 ∅} :
    IsEquivalentChain (Sum.map f id) P Q ↔ IsEquivalentD f P Q :=
  Iff.rfl

/-- A box with a fixed inner bimodule respects chains of equivalences. -/
theorem IsEquivalentChain.box_outer {m k : ℕ} {S : Finset ℕ}
    {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (h : IsEquivalentChain W P Q) (A : DAOperations m₁ k₁ S₁ m k S)
    (hA : ∀ T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, T.IsDABimodule → T.IsGradedBy W →
      (T.box A).IsDABimodule ∧ (T.box A).IsGradedBy W') :
    IsEquivalentChain W' (P.box A) (Q.box A) := by
  induction h with
  | rel P Q h =>
    exact Relation.EqvGen.rel _ _
      (h.imp (fun h => h.box_outer A hA) fun h => h.box_outer A)
  | refl P => exact Relation.EqvGen.refl _
  | symm P Q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans P Q R _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- A crossing above a graded bimodule gives a graded bimodule. -/
theorem box_positiveCrossing_laws {m k i : ℕ} {S : Finset ℕ} (hi : 1 ≤ i) (hm : i + 1 ≤ m)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (T : DAOperations m₂ k₂ S₂ m k (S.image (Equiv.swap i (i + 1))))
    (hT : T.IsDABimodule) (hTW : T.IsGradedBy W) :
    (T.box (positiveCrossing m k S i)).IsDABimodule ∧
      (T.box (positiveCrossing m k S i)).IsGradedBy (throughArcs W (crossingArcs i)) := by
  have hr : RunsThrough m m (crossingArcs i) :=
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  have hP : (positiveCrossing m k S i).IsDABimodule := positiveCrossing_isDABimodule
  have hA := positiveCrossing_isGradedBy (k := k) (S := S) (i := i) (m := m) hi hm
  have h := (settled_of_through hP hA hr).isDABimodule_box hT hP
  exact ⟨h, isGradedBy_box_of_through hTW hA hr h⟩

end DAOperations

variable {m k p : ℕ} {S : Finset ℕ}

/-- Two crossings above bimodules that are equivalent along the arcs of the minimum at `p` give
bimodules equivalent along those of the minimum at `p + 1`. -/
theorem stack_isEquivalentChain (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) {S₂ : Finset ℕ}
    {M M' : DAOperations (m - 2) (k - 1) S₂ m k (innerPoints p S)}
    (h : IsEquivalentChain (minimumArcs p) M M') :
    IsEquivalentChain (minimumArcs (p + 1)) (stack M) (stack M') := by
  rw [← throughArcs_minimum p]
  exact (h.box_outer _ fun T hT hTW => box_positiveCrossing_laws (by omega) hm T hT hTW).box_outer
    _ fun T hT hTW => box_positiveCrossing_laws hp (by omega) T hT hTW

/-- The minimum at `p + 1` is equivalent to the minimum at `p` with two crossings above it. -/
theorem minimum_isEquivalentChain_stack (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p)
    (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    IsEquivalentChain (minimumArcs (p + 1))
      (reducedMinimumOver m k (minimumPoints (p + 1) S) (p + 1) S)
      (stack (reducedMinimumOver m k (minimumPoints (p + 1) S) p (innerPoints p S))) := by
  obtain ⟨Y, h, h'⟩ := exists_minimum_succ_equivalent (k := k)
    (fun _ _ _ _ => positiveCrossing_isDABimodule) hS hp hm hone
  exact .trans _ _ _ (.rel _ _ (.inr h)) (.rel _ _ (.inl h'))

/-- A family `L` that starts with the minimum at `1` and goes on by the products with two crossings
consists of type DA bimodules graded by the arcs of the minima and equivalent to them. -/
theorem minimum_product_laws
    (L : ∀ (S₂ : Finset ℕ) (_ : ℕ) (S : Finset ℕ), DAOperations (m - 2) (k - 1) S₂ m k S)
    (hL₁ : ∀ S₂ S, L S₂ 1 S = reducedMinimumOver m k S₂ 1 S)
    (hL : ∀ S₂ p S, 1 ≤ p → L S₂ (p + 1) S = stack (L S₂ p (innerPoints p S))) :
    ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m → (c ∈ S ↔ c + 1 ∉ S) →
      (L (minimumPoints c S) c S).IsDABimodule ∧
        (L (minimumPoints c S) c S).IsGradedBy (minimumArcs c) ∧
          IsEquivalentChain (minimumArcs c) (reducedMinimumOver m k (minimumPoints c S) c S)
            (L (minimumPoints c S) c S) := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [hL₁]
      exact ⟨minimum_one_isDABimodule hS hm hone,
        minimum_isGradedBy (fun _ _ _ _ => positiveCrossing_isDABimodule) le_rfl hm hS hone,
        .refl _⟩
    · obtain ⟨h1, h2, h3⟩ := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
        (innerPoints_legs hone)
      rw [minimumPoints_innerPoints] at h1 h2 h3
      rw [hL _ _ _ hp]
      obtain ⟨h4, h5⟩ :=
        stack_isGradedBy hp hm (fun _ _ _ _ => positiveCrossing_isDABimodule) h1 h2
      exact ⟨h4, h5, .trans _ _ _ (minimum_isEquivalentChain_stack hS hp hm hone)
        (stack_isEquivalentChain hp hm h3)⟩

/-- The bimodule of a minimum is a type DA bimodule adapted to its arcs, and is equivalent along
them to its model on preferred states. -/
theorem minimum_laws_of_product {c : ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (hone : c ∈ S ↔ c + 1 ∉ S) :
    (minimum m k c S).IsDABimodule ∧ (minimum m k c S).IsAdapted (minimumArcs c) ∧
      IsEquivalentChain (minimumArcs c) (reducedMinimum m k c S) (minimum m k c S) := by
  obtain ⟨h, h', h''⟩ := minimum_product_laws (minimumOver m k)
    (fun S₂ S => by simp only [minimumOver, reducedMinimumOver, reducedMinimumOp])
    (fun S₂ p S hp => by
      obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
      simp only [minimumOver])
    c hc hm S hS hone
  refine ⟨h, ⟨h', fun ⟨g⟩ => (allowsOccupied_minimumArcs hc hm).2 ?_⟩, h''⟩
  have := one_le_of_minimumOver c S g
  have := ((minimum m k c S).left g).le_add_one
  omega

/-- **The recursion for the minimum.**  The bimodule of the minimum at `c + 1` is
`Min^c ⊠ P^{c+1} ⊠ P^c`, over the upward points that the exchanges of the two crossings give. -/
theorem minimum_succ {c : ℕ} (hc : 1 ≤ c) (S : Finset ℕ) :
    minimum m k (c + 1) S =
      ((minimumPoints_innerPoints (S := S) c ▸ minimum m k c
          ((S.image (Equiv.swap c (c + 1))).image (Equiv.swap (c + 1) (c + 2)))).box
        (positiveCrossing m k (S.image (Equiv.swap c (c + 1))) (c + 1))).box
          (positiveCrossing m k S c) := by
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have h : ∀ (T : Finset ℕ) (e : minimumPoints (i + 1) (innerPoints (i + 1) S) = T),
      minimumOver m k T (i + 2) S = ((e ▸ minimum m k (i + 1) (innerPoints (i + 1) S)).box
        (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2))).box
          (positiveCrossing m k S (i + 1)) := by
    rintro _ rfl
    simp only [minimumOver, minimum]
  exact h _ _

end BorderedKnot
