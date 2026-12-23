/-
Pairs of modules over an E₁-algebra are algebras over AssocRL.
-/
import Canon.FactorizationHomology.IntervalAlgebra.LocallyConstantAlgebras
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.InfinityCat.UnitVertex

/-!
# Pairs of modules and algebras over `AssocRL`: statement

* `ComparisonTheorems.IntervalAlgebra.exists_equivalence_assocRL_algebras`: the ∞-category of algebras
  over `AssocRL` is equivalent to that of locally constant algebras on `[-1, 1]`, and up to
  equivalence these algebras are the pairs of modules over an `E₁`-algebra.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace ComparisonTheorems.IntervalAlgebra

/-- **Pairs of modules over an `E₁`-algebra are algebras over `AssocRL`.**  Let `V` be a symmetric
monoidal ∞-category, presented by `q : V ⟶ N(Fin_*)`.  An algebra `S` over `AssocRL` with values in
`V` amounts to an associative algebra `A` at `M` with a unital module `P` at `L` and a unital module
`Q` at `R`.

* There is an equivalence of ∞-categories `E` from the algebras over `AssocRL` in `V` to the locally
  constant algebras on `[-1, 1]` with values in `V`.  It sends `S` to the locally constant algebra
  `T` that `S` gives: `T(a, b)` is equivalent to `A`, `T[-1, a)` to `P` and `T(b, 1]` to `Q`, and an
  inclusion of disjoint intervals in one interval goes to the multimorphism given by their order
  along `[-1, 1]`.
* Let `T` be the algebra on `[-1, 1]` that `S` gives.  It sends the empty set, which is the unit of
  the disks in `[-1, 1]`, to a unit object of `V`.  Its restriction to `(-1, 1)`, transported to the
  line by an increasing bijection, is the `E₁`-algebra of `A`: there is a `B` for which `(B, T)` is a
  pair, and `(B, T)` is a pair exactly when `B` is the `E₁`-algebra of `A`.
* Pairs up to equivalence correspond exactly to algebras over `AssocRL`: every pair `(B, T)` comes
  from an algebra `S`, and two algebras `S` and `S'` are equivalent if and only if their pairs
  `(B, T)` and `(B', T')` are.

Catalogue: qt-thm-w-std-bridge-1-26-is-module-pair
First proved or stated (we believe): Ayala, Francis and Tanaka (2017), Factorization homology of stratified spaces. -/
theorem exists_equivalence_assocRL_algebras {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    [IsSymmetricMonoidal q] :
    (∃ E : (operadAlgebras assocRL.2 q : SSet.{u + 1}) ⟶
        locallyConstantAlgebras (Set.Icc (-1 : ℝ) 1) q,
      IsEquivalence E ∧ ∀ S : (operadAlgebras assocRL.2 q : SSet.{u + 1}) _⦋0⦌,
        IsAlgebraOf (Set.Icc (-1) 1) q ((SimplicialCategory.homEquiv' _ V).symm S.1)
          ((SimplicialCategory.homEquiv' _ V).symm (E.app _ S).1)) ∧
    (∀ S T, IsAlgebraOf (Set.Icc (-1) 1) q S T →
      (∀ x, IsUnitVertex (IntervalOp (Set.Icc (-1) 1)).2 x → IsUnitVertex q (T.app _ x)) ∧
        (∃ B, IsModulePair q B T) ∧ ∀ B, IsModulePair q B T ↔ IsAlgebraOf Set.univ q S B) ∧
    (∀ B T, IsModulePair q B T → ∃ S, IsAlgebraOf (Set.Icc (-1) 1) q S T) ∧
    ∀ S S' B B' T T', IsAlgebraOf (Set.Icc (-1) 1) q S T → IsAlgebraOf (Set.Icc (-1) 1) q S' T' →
      IsModulePair q B T → IsModulePair q B' T' → (AreNaturallyEquivalentOver q S S' ↔
        AreNaturallyEquivalentOver q B B' ∧ AreNaturallyEquivalentOver q T T') :=
  sorry

end ComparisonTheorems.IntervalAlgebra
