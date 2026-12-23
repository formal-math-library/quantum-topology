/-
A group-like series of chord diagrams is determined by its unframed part and its term of degree
one.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.SplitDeframe

/-!
# Uniqueness of a group-like series over a given unframed series

Over a field of characteristic zero a series `G` of chord diagrams with coproduct `G ⊗ G` that
begins with the diagram without chords is determined by its image in the space of unframed chord
diagrams and by the coefficients in degree one of the chords with both feet on one circle.

## Main result

* `ChordDiagram.Space.Completed.eq_of_toReduced_eq_of_comul`.
-/

open scoped TensorProduct
open Finset

noncomputable section

namespace ChordDiagram

variable {K : Type*} [Field K] [CharZero K] {k : ℕ}

/-- Two series of chord diagrams with coproducts `G ⊗ G` that begin with the diagram without
chords are equal when their unframed parts are equal and, for every circle, the coefficients in
degree one of the chord with both feet on that circle are equal. -/
theorem Space.Completed.eq_of_toReduced_eq_of_comul (G G' : Space.Completed K k)
    (h0 : (G 0 : Space K k) = Space.ofWords K fun _ => [])
    (h0' : (G' 0 : Space K k) = Space.ofWords K fun _ => [])
    (hG : ∀ n, comul K k (G n : Space K k)
      = ∑ p ∈ antidiagonal n, (G p.1 : Space K k) ⊗ₜ[K] (G p.2 : Space K k))
    (hG' : ∀ n, comul K k (G' n : Space K k)
      = ∑ p ∈ antidiagonal n, (G' p.1 : Space K k) ⊗ₜ[K] (G' p.2 : Space K k))
    (hself : ∀ c, onlyOn K c (fun _ => (1 : K)) (G 1 : Space K k) =
      onlyOn K c (fun _ => (1 : K)) (G' 1 : Space K k))
    (hred : Space.Completed.toReduced K k G = Space.Completed.toReduced K k G') : G = G' := by
  obtain ⟨e, he⟩ : ∃ e : Fin k → Space.Completed K 1, ∀ c n, (e c n : Space K 1) =
      (onlyOn K c (fun _ => (1 : K)) (G 1 : Space K k) ^ n / (n.factorial : K)) •
        (-Space.of K (OnCircles.mk ![[0, 0]] (by decide))) ^ n :=
    ⟨fun c n => ⟨(onlyOn K c (fun _ => (1 : K)) (G 1 : Space K k) ^ n / (n.factorial : K)) •
        (-Space.of K (OnCircles.mk ![[0, 0]] (by decide))) ^ n, by
      rw [neg_pow]
      refine Submodule.smul_mem _ _ ?_
      rcases neg_one_pow_eq_or (Space K 1) n with h | h
      · rw [h, one_mul]
        exact Space.theta_pow_mem_degree K n
      · rw [h, neg_one_mul]
        exact neg_mem (Space.theta_pow_mem_degree K n)⟩, fun _ _ => rfl⟩
  have hunit : ∀ c, IsUnit (e c) := fun c => Space.Completed.isUnit_of_apply_zero _ (by
    rw [he, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul])
  have hfold : (List.finRange k).foldr
      (fun c y => Space.Completed.connectedSum c (e c) y) G =
      (List.finRange k).foldr (fun c y => Space.Completed.connectedSum c (e c) y) G' := by
    funext n
    apply Subtype.ext
    rw [← deframe_apply_of_comul G h0 hG _ (fun _ => rfl) e he n,
      ← deframe_apply_of_comul G' h0' hG' _ (fun c => (hself c).symm) e he n,
      ← unframedSection_toReduced, ← unframedSection_toReduced]
    exact congrArg (fun z : ChordDiagram.Completed K k => unframedSection K k (z n : ReducedSpace K k))
      hred
  have hinv : ∀ c, Ring.inverse (e c) * e c = 1 := fun c => Ring.inverse_mul_cancel _ (hunit c)
  have hone : ∀ X : Space.Completed K k, (List.finRange k).foldr
      (fun c y => Space.Completed.connectedSum c (Ring.inverse (e c) * e c) y) X = X := by
    intro X
    simp only [hinv]
    induction List.finRange k with
    | nil => rfl
    | cons c l ih => rw [List.foldr_cons, ih, Space.Completed.connectedSum_one]
  rw [← hone G, ← hone G', Space.Completed.foldr_connectedSum_mul,
    Space.Completed.foldr_connectedSum_mul, hfold]

end ChordDiagram

end
