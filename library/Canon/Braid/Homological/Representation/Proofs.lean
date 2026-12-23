import Canon.Braid.Homological.Representation.Statements
import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.Homological.Rel.KrammerCell

/-!
# Faithfulness of the homological Lawrence–Krammer representation: the proof

Bigelow's theorem, proved by a route that differs from the source's: the braid group of the
punctured disc is a quotient of Artin's braid group, the homology of the covering space contains,
over the field of fractions of the ring of Laurent polynomials, a vector on which the half twists
act as Artin's generators act on the first basis vector of the Lawrence–Krammer module, and the
Lawrence–Krammer module is a faithful representation of Artin's braid group by Krammer's
algebraic theorem.
-/

namespace Braid

/-- For every non-empty finite set `P` of marked interior points of the disc, the
Lawrence–Krammer representation of the braid group of the disc with marked points `P` on the
second homology of the covering space `LKCover P` is faithful.

Route: the published proof (Bigelow, Section 3.3) cites Lemma 2.1 (the Basic Lemma: the pairing of
noodles and forks is well defined and is not changed by a braid in the kernel), Lemma 3.1 (the Key
Lemma: the pairing of a noodle and a fork vanishes exactly when the tine of the fork can be isotoped
off the noodle), Lemma 3.6 (two curves that are not in minimal position cobound a digon;
Paris–Rolfsen, Proposition 3.7, or Fathi–Laudenbach–Poénaru, Proposition 3.10) and the action of the
full twist on the homology by `q^{2n} t^2`.

Departure: none of the four is used, and there are no forks, no noodles and no pairing.

* The position of the marked points does not matter and one marked point gives the trivial group:
  `Braid.coverHomologyRep_injective_of_forall_standard` (from
  `Braid.coverHomologyRep_injective_of_standard`, a homeomorphism of the disc that carries `P` to
  the standard punctures) reduces the claim to the `n ≥ 2` standard punctures on the real axis.
* Artin's braid group maps onto the braid group of that disc, the generator `σ_i` going to the class
  of the half twist `Braid.halfTwist n i`: `Braid.exists_braidGroup_hom_surjective` (the half twists
  generate, because every path of configurations between standard configurations is a product of
  rotation paths, `Braid.isRotWord_of_path`, and they satisfy the braid relations,
  `Braid.mk_halfTwist_braid`).
* Over a field of fractions `F` of the ring of Laurent polynomials, `F ⊗ H_2` contains a non-zero
  Krammer vector for the half twists: `Braid.LKCover.exists_krammerVector_standard`. It is the class
  of the cell of the pairs of points on the edge between the first two punctures, lifted by the
  lower section (`Braid.LKCover.triVec`); it is a class of the homology of the cover relative to the
  part above a neighbourhood of the ends of the configuration space, whose homology is killed by a
  non-zero Laurent polynomial (`Braid.LKCover.exists_smul_subHomology_badSet_eq_zero`), so that
  relative classes are vectors of `F ⊗ H_2` (`Braid.LKCover.fracClass`), and it is not zero
  (`Braid.LKCover.exists_pos_forall_smul_triCell_eq_zero_imp`). The half twists act on the cells by
  `Braid.LKCover.relMap_lift_halfTwist_triCell` (eigenvalue `-t q^2`),
  `Braid.LKCover.relMap_lift_halfTwist_triCell_of_far` (the far half twists fix the cell),
  `Braid.LKCover.relMap_lift_halfTwist_triCell_succ` (the pairs of points on an arc that passes
  below a puncture) and `Braid.LKCover.relMap_lift_tripleHalfTwist_triCell_left`,
  `Braid.LKCover.relMap_lift_tripleHalfTwist_sqCell`,
  `Braid.LKCover.relMap_lift_tripleHalfTwist_triCell_right` (the rigid half turn of three
  punctures); `LawrenceKrammer.KrammerVector.of_halfTurn` turns these into the defining relations of
  a Krammer vector.
* A non-zero Krammer vector spans a copy of the Lawrence–Krammer module, which is faithful by
  Krammer's theorem on positive braids (Krammer, Braid groups are linear, Ann. of Math. 155, 2002;
  here `LawrenceKrammer.rep_injective_of_eval₂Hom_injective` through
  `LawrenceKrammer.KrammerVector.injective_of_isFractionRing`); hence a braid that acts trivially on
  the homology is trivial: `Braid.coverHomologyRep_injective_of_baseChange_krammerVector`. -/
theorem coverHomologyRep_injective_proved (P : Finset (Metric.ball (0 : ℂ) 1))
    (hP : P.Nonempty) : Function.Injective (coverHomologyRep P 2) := by
  refine coverHomologyRep_injective_of_forall_standard 2 (fun n hn => ?_) P hP
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_surjective n
  obtain ⟨y, hy, h⟩ := LKCover.exists_krammerVector_standard
    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) hn f hσ
  exact coverHomologyRep_injective_of_baseChange_krammerVector f hf hy h

end Braid
