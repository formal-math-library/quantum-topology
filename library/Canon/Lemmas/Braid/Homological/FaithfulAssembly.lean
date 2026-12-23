import Canon.Lemmas.Braid.Homological.Transfer
import Canon.Lemmas.Braid.Homological.TwoPunctures
import Canon.Lemmas.LawrenceKrammer.KrammerFaithful

/-!
# Faithfulness of the homological representation: assembly

This file reduces the faithfulness of the homological Lawrence–Krammer representation of the
braid group of a punctured disc to three inputs for the disc with its standard punctures:

* the half twists generate the braid group of the punctured disc and satisfy the braid
  relations, so that the Artin braid group maps onto it;
* the Artin braid group acts on a vector space `W` over the field of fractions of the ring of
  Laurent polynomials, in such a way that every braid whose image acts trivially on the homology
  of the covering space acts trivially on `W`;
* `W` contains a non-zero Krammer vector (`LawrenceKrammer.KrammerVector`) for the half twists.

The Artin braid group then acts faithfully on `W`, because `W` contains a copy of the algebraic
Lawrence–Krammer representation, which is faithful; hence no braid other than the identity acts
trivially on the homology.  The case of one puncture is trivial, and the position of the
punctures does not matter.

## Main results

* `Braid.coverHomologyRep_injective_of_krammerVector`: the three inputs imply faithfulness.
* `Braid.coverHomologyRep_injective_of_forall_standard`: faithfulness for the standard
  punctures, from two punctures on, implies faithfulness for every non-empty set of punctures.
-/

namespace Braid

/-- **Faithfulness from a Krammer vector.**  Let `f` be a homomorphism from the Artin braid group
on `n` strands onto the braid group of the disc with its `n` standard punctures, and let the
Artin braid group act on a vector space `W` over a field of fractions `F` of the ring of Laurent
polynomials `ℤ[q^{±1}, t^{±1}]`, the group ring of `ℤ × ℤ`, through a homomorphism `φ`, in such
a way that every braid whose image under `f` acts trivially on the homology of degree `k` of
the covering space acts trivially on `W`.  If `W` has a non-zero Krammer vector for the images
under `φ` of the Artin generators, with the group elements `(1, 0)` and `(0, 1)` as parameters
`q` and `t`, then the homological representation on the homology of degree `k` is faithful. -/
theorem coverHomologyRep_injective_of_krammerVector {n k : ℕ} {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {W : Type*} [AddCommGroup W]
    [Module F W] (f : BraidGroup n →* DiscBraidGroup (standardPunctures n))
    (hf : Function.Surjective f) (φ : BraidGroup n →* (Module.End F W)ˣ)
    (hker : ∀ b, coverHomologyRep (standardPunctures n) k (f b) = 1 → φ b = 1) {y : W}
    (hy : y ≠ 0)
    (h : LawrenceKrammer.KrammerVector
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
      (fun i => φ (BraidGroup.σNat n i)) y n) :
    Function.Injective (coverHomologyRep (standardPunctures n) k) := by
  have hinj : Function.Injective φ :=
    LawrenceKrammer.KrammerVector.injective_of_isFractionRing φ hy h
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨b, rfl⟩ := hf g
  have hb : φ b = φ 1 := by
    rw [map_one]
    exact hker b hg
  rw [hinj hb, map_one]

/-- Faithfulness from a Krammer vector, when the braid group of the punctured disc itself acts
on the vector space `W`: if every braid that acts trivially on the homology of degree `k` of the
covering space acts trivially on `W`, and `W` has a non-zero Krammer vector for the images of
the Artin generators, then the homological representation is faithful. -/
theorem coverHomologyRep_injective_of_krammerVector_of_hom {n k : ℕ} {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {W : Type*} [AddCommGroup W]
    [Module F W] (f : BraidGroup n →* DiscBraidGroup (standardPunctures n))
    (hf : Function.Surjective f)
    (ρ : DiscBraidGroup (standardPunctures n) →* (Module.End F W)ˣ)
    (hker : ∀ g, coverHomologyRep (standardPunctures n) k g = 1 → ρ g = 1) {y : W} (hy : y ≠ 0)
    (h : LawrenceKrammer.KrammerVector
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
      (fun i => ρ (f (BraidGroup.σNat n i))) y n) :
    Function.Injective (coverHomologyRep (standardPunctures n) k) :=
  coverHomologyRep_injective_of_krammerVector f hf (ρ.comp f) (fun _ hb => hker _ hb) hy h

/-- With exactly one marked point the homological representation is faithful: the braid group
of the disc with one marked point is trivial. -/
theorem coverHomologyRep_injective_of_card_eq_one {P : Finset (Metric.ball (0 : ℂ) 1)}
    (hP : P.card = 1) (k : ℕ) : Function.Injective (coverHomologyRep P k) := by
  have := subsingleton_discBraidGroup_of_card_eq_one hP
  exact Function.injective_of_subsingleton _

/-- **Reduction of faithfulness to the standard punctures.**  If the homological representation
of the braid group of the disc with `n` standard punctures is faithful for every `n ≥ 2`, then
the homological representation of the braid group of the disc with any non-empty finite set of
marked points is faithful. -/
theorem coverHomologyRep_injective_of_forall_standard (k : ℕ)
    (h : ∀ n, 2 ≤ n → Function.Injective (coverHomologyRep (standardPunctures n) k))
    (P : Finset (Metric.ball (0 : ℂ) 1)) (hP : P.Nonempty) :
    Function.Injective (coverHomologyRep P k) := by
  have hcard : 0 < P.card := Finset.card_pos.2 hP
  rcases Nat.lt_or_ge P.card 2 with h1 | h2
  · exact coverHomologyRep_injective_of_card_eq_one (by omega) k
  · exact coverHomologyRep_injective_of_standard P k (h P.card h2)

end Braid
