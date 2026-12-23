import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Basic

/-!
# Products of cocycles in several pairs of vertices

The product of an `n`-fold and an `m`-fold cocycle with values in a ring is an `(n + m)`-fold
cocycle, whose value is the product of the values at the first `n` and at the last `m` pairs. At the
pairs of successive vertices this is the cup product.

## Main definitions and results

* `ComplementaryLemmas.MultiCocycle.mul`: the product.
* `ComplementaryLemmas.MultiCocycle.steps_mul`: it becomes the cup product of cochains.
-/

universe u

open AlgebraicTopology Function Simplicial

namespace ComplementaryLemmas.MultiCocycle

variable {R : Type u} [CommRing R] {V : Type} {n m k : ℕ}

/-- The product of two cocycles: the product of the values at the first `n` and at the last `m`
pairs. -/
def mul (h : n + m = k) (c : MultiCocycle R V n) (d : MultiCocycle R V m) : MultiCocycle R V k :=
  ⟨fun p => c.1 (fun i => p (Fin.cast h (Fin.castAdd m i))) *
    d.1 fun j => p (Fin.cast h (Fin.natAdd n j)), fun i p x y z => by
      subst h
      induction i using Fin.addCases with
      | left i =>
        have e (q : V × V) : (fun j => update p (Fin.castAdd m i) q (Fin.castAdd m j)) =
            update (fun j => p (Fin.castAdd m j)) i q :=
          update_comp_eq_of_injective p (Fin.castAdd_injective n m) i q
        have e' (q : V × V) : (fun j => update p (Fin.castAdd m i) q (Fin.natAdd n j)) =
            fun j => p (Fin.natAdd n j) :=
          funext fun j => update_of_ne (by simp [Fin.ext_iff]; omega) _ _
        simp only [Fin.cast_eq_self, e, e', c.2 i _ x y z, add_mul]
      | right i =>
        have e (q : V × V) : (fun j => update p (Fin.natAdd n i) q (Fin.natAdd n j)) =
            update (fun j => p (Fin.natAdd n j)) i q :=
          update_comp_eq_of_injective p (Fin.natAdd_injective m n) i q
        have e' (q : V × V) : (fun j => update p (Fin.natAdd n i) q (Fin.castAdd m j)) =
            fun j => p (Fin.castAdd m j) :=
          funext fun j => update_of_ne (by simp [Fin.ext_iff]; omega) _ _
        simp only [Fin.cast_eq_self, e, e', d.2 i _ x y z, mul_add]⟩

/-- At the pairs of successive vertices the product is the cup product. -/
theorem steps_mul (c : (space R n) _⦋n + m⦌) (d : (space R m) _⦋n + m⦌) :
    steps (mul rfl c d) = steps ((space R n).map (frontFace n (n + m)).op c) *
      steps ((space R m).map (backFace m (n + m)).op d) := by
  refine congrArg₂ (fun x y => c.1 x * d.1 y) (funext fun i => ?_) (funext fun i => ?_)
  · exact Prod.ext (Fin.ext (show (i : ℕ) = min (i : ℕ) (n + m) by omega))
      (Fin.ext (show (i : ℕ) + 1 = min ((i : ℕ) + 1) (n + m) by omega))
  · exact Prod.ext (Fin.ext (show n + (i : ℕ) = n + m - (m - i) by omega))
      (Fin.ext (show n + (i : ℕ) + 1 = n + m - (m - (i + 1)) by omega))

end ComplementaryLemmas.MultiCocycle
