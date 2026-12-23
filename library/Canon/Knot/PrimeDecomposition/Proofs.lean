/-
Unique decomposition of a knot into prime knots: proof.
-/
import Canon.Knot.PrimeDecomposition.Statements
import Canon.Lemmas.Knot.SumPrinciple.OddStep
import Canon.Lemmas.Knot.SumPrinciple.Refinement

/-!
# Prime decomposition of knots: proof

Existence comes from the additivity of the genus (`Knot.exists_isIteratedConnectedSum_isPrime`).
Uniqueness comes from the refinement of two splittings of a knot into two summands
(`Knot.hasSplittingRefinement_of_oddStep`), which is proved by cutting and pasting a splitting
sphere along its curves on the plane of a sum position; the step in which the knot threads the
disc of a curve once is `Knot.SplitsAlong.exists_fewer_of_inside`.
-/

open scoped Manifold

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

/-- **Schubert's theorem on the prime decomposition of knots**, proved.  Every knot `K` in `ℝ³`
is a connected sum of a finite list `Ps` of nontrivial prime knots; every list `Qs` of nontrivial
prime knots of which `K` is a connected sum can be reordered so that its entries are isotopic to
the entries of `Ps` at the same places; and a trivial knot is not a connected sum of two
nontrivial knots.

Route: the source states the theorem without proof and refers to Crowell and Fox for one.  The
proof here is Schubert's, by the genus and by cutting and pasting of splitting spheres, as in
Burde and Zieschang, Knots, Chapter 7.
(1) Existence and the last claim.  The genus is additive and vanishes only on trivial knots
(`Knot.genus_eq_add_of_isConnectedSum`, `Knot.genus_eq_zero_iff_isotopic_unknot`), so the
summands of a trivial knot are trivial (`Knot.IsConnectedSum.isotopic_unknot`) and, by induction
on the genus, every knot is a connected sum of nontrivial prime knots
(`Knot.exists_isIteratedConnectedSum_isPrime`).
(2) Uniqueness.  Two splittings `K = A # B = X # Y` have a common refinement
(`Knot.hasSplittingRefinement_of_oddStep`): four knots of which `A`, `B`, `X`, `Y` are the sums
in rows and columns.  Hence a nontrivial prime summand of `K` is a summand of `X` or of `Y`, with
the matching complement (`Knot.HasSplittingRefinement.primeSummandSplits`); so a nontrivial
prime summand of a sum of prime knots is one of them
(`Knot.exists_perm_cons_of_isPrime_summand`), and two lists of nontrivial prime knots with the
same sum agree up to order and isotopy (`Knot.IsIteratedConnectedSum.exists_perm_forall₂_isotopic`).
(3) The refinement.  The knot is put in sum position for the first splitting, and the second
splitting is realised by a smooth sphere transverse to the plane of the sum position that cuts
the knot in two points (`Knot.exists_isSumPosition_splitsAlong`).  A knot cut in two points by
a smooth sphere is a connected sum of its two arcs closed up on the sphere
(`Knot.IsSmoothSphere.hasFramedSumPrinciple`; the sphere bounds a ball by the smooth Schoenflies
theorem, `Knot.IsSmoothSphere.isPresentedSphere`).  The sphere is then simplified by induction
on the number of its curves on the plane (`Knot.hasCommonRefinement_of_splitsAlong`, over
`Knot.hasCommonRefinement_of_forall_step`): a sphere that misses the plane lies on one side and
splits a summand (`Knot.hasCommonRefinement_of_forall_ne`); a curve whose disc in the plane
misses the sphere and the knot, or whose outer disc does so, is removed by a surgery that keeps
one of the two new spheres (`Knot.exists_fewer_of_free`); and when the knot threads the disc
once, the surgery gives two spheres, each cutting the knot, and the six knots so obtained satisfy
three sum identities (`Knot.SplitsAlong.exists_fewer_of_inside`), from which the refinement
follows by induction on the genus (`Knot.HasCommonRefinement.of_summands`).
Departures.  The identities of the last step are not read off a picture of nested balls: they
are proved by the three-room lemma `Knot.IsThreeRoomPosition.isConnectedSum_of_isotopic_unknot`,
which compares the knot with a trivial knot that crosses the sphere and the disc in the same
germs (`Knot.IsSmoothSphere.exists_unknot_of_surgery`).  The statement is unchanged. -/
theorem exists_unique_prime_decomposition_proved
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
  exists_unique_prime_decomposition_of_oddStep
    (fun _ _ _ _ _ _ _ _ _ hk hS hreg h₁ h₂ hγ hinj hγS hsm hcl hin hone hnot h =>
      SplitsAlong.exists_fewer_of_inside hk hS hreg h₁ h₂ hγ hinj hγS hsm hcl hin hone hnot h) K

end Knot
