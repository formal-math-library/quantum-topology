import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.Homological.Rel.KrammerCell

/-!
# The Artin braid group is the braid group of the punctured disc

The homomorphism from Artin's braid group onto the braid group of the disc with its standard
punctures that sends each generator to a half twist is injective: composed with the action on
the homology of the covering space, over a field of fractions of the Laurent polynomials, it has
a non-zero Krammer vector, so it contains the faithful Lawrence–Krammer representation.

## Main results

* `Braid.exists_braidGroup_hom_bijective`: the isomorphism.
-/

namespace Braid

/-- With fewer than two strands the braid group is trivial. -/
theorem BraidGroup.subsingleton_of_lt_two {n : ℕ} (h : n < 2) : Subsingleton (BraidGroup n) := by
  have he : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
  refine ⟨fun a b => ?_⟩
  have hid : MonoidHom.id (BraidGroup n) = 1 := PresentedGroup.ext fun i => isEmptyElim i
  rw [show a = 1 from DFunLike.congr_fun hid a, show b = 1 from DFunLike.congr_fun hid b]

/-- **The Artin braid group is the braid group of the punctured disc.** Some bijective
homomorphism sends each generator to the class of its half twist. -/
theorem exists_braidGroup_hom_bijective (n : ℕ) :
    ∃ f : BraidGroup n →* DiscBraidGroup (standardPunctures n),
      Function.Bijective f ∧ ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i) := by
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_surjective n
  refine ⟨f, ⟨?_, hf⟩, hσ⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := BraidGroup.subsingleton_of_lt_two hn
    exact Function.injective_of_subsingleton _
  · obtain ⟨y, hy, h⟩ := LKCover.exists_krammerVector_standard
      (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) hn f hσ
    have := LawrenceKrammer.KrammerVector.injective_of_isFractionRing
      ((coverHomologyRepBaseChange (standardPunctures n) 2
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))).comp f) hy h
    exact Function.Injective.of_comp (f := coverHomologyRepBaseChange (standardPunctures n) 2
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))) this

end Braid
