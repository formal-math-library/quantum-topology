/-
Torus knots as closures of positive torus words, with both indices arbitrary positive numbers.
-/
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot

/-!
# Positive torus knots as closures of positive braids

For coprime positive `p` and `q` the knot `T(p, q)` is the closure of `(σ₀ ⋯ σ_{p-2}) ^ q`.  The
case of one strand, where the word is empty and the knot is the unknot, is included.

## Main results

* `GridConcordance.exists_isClosure_torusBraid_torusKnot`: the closure of the torus braid.
* `GridConcordance.mk_torusWord`: the positive word of the torus braid.
* `GridConcordance.torusKnot_isotopic_unknot_of_eq_one`: `T(p, q)` is unknotted if `p = 1` or
  `q = 1`.
-/

open scoped Manifold

namespace GridConcordance

/-- `T(p, q)` is isotopic to the unknot when one of `p` and `q` equals one. -/
theorem torusKnot_isotopic_unknot_of_eq_one (p q : ℤ) (h : Int.gcd p q = 1)
    (h₁ : p = 1 ∨ q = 1) : (Knot.torusKnot p q h).IsotopicB Knot.unknot.toSphere :=
  Knot.torusKnot_isotopic_unknot_of_dvd p q h
    (h₁.imp (by rintro rfl; exact one_dvd q) (by rintro rfl; exact one_dvd p))

/-- For coprime positive `p` and `q`, the torus braid with `p` strands and `q` twists closes to
`T(p, q)`; for `p = 1` this is the trivial braid on one strand and the unknot. -/
theorem exists_isClosure_torusBraid_torusKnot (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) q = 1) :
    ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.torusBraid p q) K₀ ∧
        K₀.toSphere.IsotopicB (Knot.torusKnot p q h) := by
  rcases (show p = 1 ∨ 2 ≤ p by omega) with rfl | hp2
  · refine ⟨Knot.unknot, ?_,
      (torusKnot_isotopic_unknot_of_eq_one _ _ h (Or.inl Nat.cast_one)).symm⟩
    rw [show Braid.torusBraid 1 (q : ℤ) = 1 by simp [Braid.torusBraid]]
    exact Braid.ClosedBraid.isClosure_one_unknot
  · have h' : Int.gcd (q : ℤ) p = 1 := by rw [Int.gcd_comm]; exact h
    obtain ⟨K₀, hK, e⟩ := Braid.exists_isClosure_torusBraid p q hp2 hq h'
    exact ⟨K₀, hK, e ▸ Knot.torusKnot_isotopic_swap q p h' h⟩

/-- The word that repeats `σ₀ ⋯ σ_{p-2}` exactly `q` times represents the torus braid. -/
theorem mk_torusWord (p q : ℕ) :
    Braid.BraidGroup.mk p (FreeGroup.mk
      (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten) =
      Braid.torusBraid p q := by
  rw [Braid.ClosedBraid.mk_flatten_replicate, Braid.mk_map_true_eq_prod, Braid.torusBraid_natCast]

end GridConcordance
