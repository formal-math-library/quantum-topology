/-
Hom's infinite rank summand of the topologically slice knots: statement.
-/
import Canon.Knot.ConcordanceGroup
import Canon.TopManifold.SliceKnot
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finsupp.Basic

/-!
# An infinite rank summand of the topologically slice subgroup

The classes of the topologically slice knots form a subgroup of the smooth knot concordance
group.  Hom's theorem says that this subgroup splits off a free abelian group of countably
infinite rank.

## Main statements

* `Knot.exists_topologicallySlice_summand_addEquiv_finsupp`: the subgroup of topologically slice
  knots is the internal direct sum of a free abelian group of countably infinite rank and another
  subgroup.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Hom's infinite rank summand.**  The smooth concordance group of oriented knots of the
3-sphere exists: an abelian group with a class map from knots that identifies its elements with
the concordance classes and turns connected sum into addition.  For this group, the classes that
are represented by topologically slice knots form a subgroup `T`, and `T` has two subgroups `A`
and `B` with `A ∩ B = 0` and `A + B = T` such that `A` is isomorphic to the direct sum of
countably many copies of `ℤ`.

Catalogue: qt-thm-w-hom-s-infinite-rank-summand-of-the-topologically

Convention: the concordance group is any abelian group with a class map as in `Knot.IsConcordanceGroup`, unique up to isomorphism; its existence is part of the claim, as is that classes of topologically slice knots form a subgroup; topologically slice is asked of the image of the knot.
First proved or stated (we believe): Hom (2013), An infinite rank summand of topologically slice knots (first stated; a step of the argument later withdrawn); Ozsváth, Stipsicz, Szabó (2014), Concordance homomorphisms from knot Floer homology (proof cited in Hom's corrigendum). -/
theorem exists_topologicallySlice_summand_addEquiv_finsupp :
    (∃ (G : Type) (_ : AddCommGroup G)
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G), IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        IsConcordanceGroup G c →
        ∃ T : AddSubgroup G,
          (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier} ∧
            ∃ A B : AddSubgroup G, A ⊓ B = ⊥ ∧ A ⊔ B = T ∧ Nonempty (A ≃+ (ℕ →₀ ℤ)) :=
  sorry

end Knot
