/-
Finite products in a prefactorization algebra of elements.
-/
import Canon.FieldTheory.WeissDescent

/-!
# Finite products of elements

In a prefactorization algebra of elements the product of a finite family of disjoint opens is the
iterated product of the elements.

## Main results

* `PrefactorizationAlgebra.IsAlgebraOfElements.map_prod`: the product of a finite family.
-/

open TopologicalSpace

universe u v w

namespace PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {V : Type u} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}

/-- **The product of a finite family** is the iterated product of the elements. -/
theorem IsAlgebraOfElements.map_prod (hF : F.IsAlgebraOfElements e S one mul d) {k : ℕ}
    (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, (F.obj (U i)).X (p i)) :
    e W r (F.prod U hU h hr a) = (List.ofFn fun i => e (U i) (p i) (a i)).foldr mul one := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr.symm
    rw [List.ofFn_zero, List.foldr_nil, ← hF.map_one, PrefactorizationAlgebra.prod, hF.map_extend]
    simp
  | succ k ih =>
    rw [List.ofFn_succ, List.foldr_cons, PrefactorizationAlgebra.prod, hF.map_mul]
    exact congrArg _ (ih _ _ _ _ _)

end PrefactorizationAlgebra
