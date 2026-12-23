/-
Unique decomposition of a knot into prime knots: statement.
-/
import Canon.Knot.ConnectedSum

/-!
# Prime decomposition of knots

Schubert's theorem: every knot in `ℝ³` is a connected sum of finitely many nontrivial prime
knots, and the summands are determined by the knot up to their order and up to isotopy.
-/

open scoped Manifold

namespace Knot

/-- **Schubert's theorem on the prime decomposition of knots**.  Let `K` be a knot in `ℝ³`.
There is a finite list `Ps` of prime knots, none of them trivial, such that `K` is a connected
sum of the knots of `Ps`; the list is empty when `K` is trivial.  The list is unique: if `K` is
also a connected sum of the knots of a list `Qs` of nontrivial prime knots, then `Qs` can be
reordered so that it has as many entries as `Ps` and each of its entries is isotopic to the entry
of `Ps` at the same place.  Moreover, if `K` is trivial, then `K` is not a connected sum of two
nontrivial knots.

Catalogue: qt-thm-unique-factorization-theorem-for-knots
First proved or stated (we believe): Schubert (1949), Die eindeutige Zerlegbarkeit eines Knotens in Primknoten. -/
theorem exists_unique_prime_decomposition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ps, IsPrime P ∧ ¬ P.IsotopicB unknot) ∧ IsIteratedConnectedSum Ps K ∧
          ∀ Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
            (∀ Q ∈ Qs, IsPrime Q ∧ ¬ Q.IsotopicB unknot) → IsIteratedConnectedSum Qs K →
              ∃ Qs' : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
                Qs'.Perm Qs ∧ List.Forall₂ Link.IsotopicB Qs' Ps) ∧
      (K.IsotopicB unknot →
        ∀ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          ¬ K₁.IsotopicB unknot → ¬ K₂.IsotopicB unknot → ¬ IsConnectedSum K₁ K₂ K) :=
  sorry

end Knot
