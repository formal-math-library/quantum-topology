import Canon.Braid.Homological.HalfTwist.Statements
import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.Homological.Leray.FreeRank
import Canon.Lemmas.Braid.Homological.Rel.KrammerCell

/-!
# The matrices of the homological Lawrence–Krammer representation: the proof

Bigelow's Theorem 4.1, proved by a route that differs from the source's: the homology of the
covering space is computed by a double Mayer–Vietoris argument, and the basis on which the half
twists act by the matrices of the theorem is the orbit of one vector, the class of the cell of
the pairs of points on the edge between the first two punctures.
-/

namespace Braid

/-- **The matrices of the Lawrence–Krammer representation** (Bigelow, Theorem 4.1): for the disc
with its `n ≥ 1` standard punctures, the second homology `H` of the covering space is a free
module of rank `n (n - 1) / 2` over the ring of Laurent polynomials, and over its field of
fractions `K` the vector space `K ⊗ H` has a basis in which every half twist `σ i` has the matrix
`LawrenceKrammer.genMatrix q t n i`.

Route: the published proof (Bigelow, Section 4) cites no numbered result from outside the section:
it shows that the configuration space is homotopy equivalent to the Cayley complex of a presentation
(through the fibre bundle of the ordered pairs over the punctured disc), reads the homology off as
the kernel of the boundary map `C_2 → C_1`, leaves the computation of the kernel as an exercise, and
finds the matrices with standard forks, Claim 4.2 and the pairing with noodles of Lemma 2.1 (the
Basic Lemma). Departure: no two-complex, no forks, no noodles, no pairing. (1) Freeness and rank:
`Braid.Leray.free_rank_coverHomology_standardPunctures`. The cover is cut, in ordered coordinates,
by two pairs of open sets whose intersections are disjoint unions of contractible sheets; the double
Mayer–Vietoris boundary embeds `H_2` into the combinations of sheets, equivariantly for the two
covering transformations (`Braid.Leray.exists_addEquiv_sheetKernel`), and its image, a lattice cut
out by the divisibility conditions of the kernel of the source's boundary map, is free of rank
`n (n - 1) / 2` (`Braid.Leray.exists_equiv_sheetKernel`);
`Braid.Leray.free_rank_coverHomology_of_equiv` passes from the equivariant isomorphism to the module
structure. (2) With at most one puncture there is no pair and no half twist:
`Braid.exists_basis_toMatrix_halfTwist_eq_of_le_one`. (3) For `n ≥ 2`, Artin's braid group maps onto
the braid group of the disc, `σ_i` going to the class of the half twist
(`Braid.exists_braidGroup_hom_surjective`), and `K ⊗ H` contains a non-zero Krammer vector for the
half twists, the class of the cell of the pairs of points on the edge between the first two
punctures (`Braid.LKCover.exists_krammerVector_standard`, from
`Braid.LKCover.relMap_lift_halfTwist_triCell`, `Braid.LKCover.relMap_lift_halfTwist_triCell_of_far`,
`Braid.LKCover.relMap_lift_halfTwist_triCell_succ`, the three facts
`Braid.LKCover.relMap_lift_tripleHalfTwist_triCell_left`,
`Braid.LKCover.relMap_lift_tripleHalfTwist_sqCell`,
`Braid.LKCover.relMap_lift_tripleHalfTwist_triCell_right` on the rigid half turn of three punctures,
`LawrenceKrammer.KrammerVector.of_halfTurn`, and
`Braid.LKCover.exists_pos_forall_smul_triCell_eq_zero_imp` for the non-vanishing). (4) The images
`v_{j,k}` of a non-zero Krammer vector under the products of half twists that the cases 3 and 5 of
the formula prescribe satisfy the six cases of the formula
(`LawrenceKrammer.KrammerVector.krammerMap_mulVec`); they are linearly independent because the
Lawrence–Krammer module over a valued field with `q` a unit and `t` of positive valuation is
irreducible (`LawrenceKrammer.KrammerVector.krammerMap_injective`), and they are `n (n - 1) / 2`
vectors in a space of that dimension, hence a basis:
`LawrenceKrammer.KrammerVector.exists_basis_baseChange_toMatrix_eq`, in the form
`Braid.exists_basis_toMatrix_halfTwist_eq`. -/
theorem coverHomologyRep_halfTwist_proved (n : ℕ) (hn : 0 < n) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (coverHomology (standardPunctures n) 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (coverHomology (standardPunctures n) 2) = (n.choose 2 : Cardinal) ∧
      ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2}
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          (TensorProduct (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
            (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
            (coverHomology (standardPunctures n) 2)),
        ∀ i : Fin (n - 1),
          LinearMap.toMatrix v v
              (LinearMap.baseChange (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (coverHomologyRep (standardPunctures n) 2
                  (QuotientGroup.mk (halfTwist n i))).val) =
            LawrenceKrammer.genMatrix
              (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
              (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
              n i := by
  obtain ⟨hfree, hrank⟩ := Leray.free_rank_coverHomology_standardPunctures n
  refine ⟨hfree, hrank, ?_⟩
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · exact exists_basis_toMatrix_halfTwist_eq_of_le_one 2 _ (by omega) hrank
  · obtain ⟨f, -, hσ⟩ := exists_braidGroup_hom_surjective n
    obtain ⟨y, hy, h⟩ := LKCover.exists_krammerVector_standard
      (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) h2 f hσ
    exact exists_basis_toMatrix_halfTwist_eq f hrank hσ hy h

end Braid
