/-
The saddle relation of three parallels in the plane pictures.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Dots
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Zigzag

/-!
# The saddle relation of three parallels

Beside a parallel `a` a pair may be born at `a + 1`, `a + 2` or, the old parallel moving up, at
`a`, `a + 1`.  Cutting the neck at `a`, `a + 1` and straightening the zigzag, both births followed
by the sum of the dots on `a` and `a + 2` are `X u + u X`, for the birth `u` at `a` and the dot `X`
on the parallel.

## Main results

* `FoamCat.KirbyColour.parallelDot_add_comp_birthMap_eq`: the relation, given the neck.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {i : Fin n} {a : ℕ} {R : Type} [CommRing R] {N : ℕ} {p : ℤ × ℤ}
  (A : Lasagna.Theory.{0} R N)

/-- **The saddle relation of three parallels**, given the neck of the first two. -/
theorem parallelDot_add_comp_birthMap_eq (hj : a ≤ m i) (hj' : a + 1 ≤ m i) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p)
    (hneck : parallelDot T A (pairParallel hj false) x +
        parallelDot T A (pairParallel hj true) x =
      (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) ∘ₗ parallelDot T A (pairParallel hj false) x +
        parallelDot T A (pairParallel hj false) x ∘ₗ (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl)) :
    (parallelDot T A (pairParallel hj false) x +
        parallelDot T A (pairParallel hj' true) x) ∘ₗ birthMap A T hj' rfl =
      (parallelDot T A (pairParallel hj false) x +
        parallelDot T A (pairParallel hj' true) x) ∘ₗ birthMap A T hj rfl := by
  let b : Parallel m := ⟨i, ⟨a, hj'⟩⟩
  have hlow : newParallel i (a + 1) b = pairParallel hj false :=
    parallel_ext rfl (by simp [newParallel, newNumber, skipPair, pairParallel, b])
  have hhigh : newParallel i a b = pairParallel hj' true :=
    parallel_ext rfl (by simp [newParallel, newNumber, skipPair, pairParallel, b])
  have hmid : pairParallel hj true = pairParallel hj' false :=
    parallel_ext rfl (by simp [pairParallel])
  have hold := parallelDot_comp_birthMap (T := T) (A := A) hj' b hp x
  rw [hlow] at hold
  have hold' := parallelDot_comp_birthMap (T := T) (A := A) hj b hp x
  rw [hhigh] at hold'
  have hpair := parallelDot_pair_comp_birthMap (T := T) (A := A) hj' hp x
  rw [← hmid] at hpair
  have hzig := deathMap_succ_comp_birthMap A T hj hj' (rfl : addPair m i = addPair m i)
  have key := congrArg (· ∘ₗ birthMap A T hj' rfl) hneck
  simp only [LinearMap.add_comp, LinearMap.comp_assoc, hold] at key
  rw [hpair, hzig, LinearMap.comp_id,
    ← LinearMap.comp_assoc (parallelDot T A b x) (birthMap A T hj' rfl) (deathMap A T hj rfl),
    hzig, LinearMap.id_comp] at key
  rw [LinearMap.add_comp, LinearMap.add_comp, hold', hold, key, add_comm]

end FoamCat.KirbyColour

end
