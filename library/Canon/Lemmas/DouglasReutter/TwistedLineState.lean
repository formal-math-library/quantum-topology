import Canon.Lemmas.Bicategory.GradedWords.TwistedSpherical
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Lemmas.DouglasReutter.QuarterChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Line states of the 2-category of words twisted by a character

For the pivotal structure of the 2-category of words of `G`-graded finite sets twisted by a
character `χ` of `G` whose fourth power is `1`, the line of an element `g` has the dimension
`χ g ^ 2`, a sign.  So a product of the dimensions of the 1-morphisms of the line states on
the triangles of a complex, summed over the states, is a power of the sum of the squares of
the values of `χ`, which vanishes unless the square of `χ` is trivial.

## Main results

* `DouglasReutter.dimT_hom_lineState`: the dimension of the 1-morphism of a line state.
* `DouglasReutter.finsum_finprod_comp_eq_pow`: a sum over functions of a product of values.
* `DouglasReutter.sum_sq_addChar_eq_zero`: the sum of the squares of the values of a character
  whose square is not trivial.

For the character `j ↦ i ^ j` of `ℤ/4` see `Canon.Lemmas.DouglasReutter.QuarterChar`.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe v u u₁

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The sum over the functions `g` on a finite set with values in a finite set of the product
of the values of a function `f` at the values of `g` is a power of the sum of the values of
`f`. -/
theorem finsum_finprod_comp_eq_pow {ι G R : Type*} [Finite ι] [Fintype G] [CommSemiring R]
    (f : G → R) : ∑ᶠ g : ι → G, ∏ᶠ t : ι, f (g t) = (∑ a, f a) ^ Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun g _ => finprod_eq_prod_of_fintype _

/-- The squares of the values of a character of a finite group with values in a field add up
to zero when one of them is not `1`. -/
theorem sum_sq_addChar_eq_zero {G k : Type*} [AddCommGroup G] [Fintype G] [Field k]
    (χ : AddChar G k) {g : G} (hg : χ g ^ 2 ≠ 1) : ∑ a, χ a ^ 2 = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ψ := χ ^ 2) fun h =>
    hg (by rw [← AddChar.pow_apply, h, AddChar.one_apply])

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (c : Bichar G k) (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1)
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- For the pivotal structure twisted by a character `χ`, the 1-morphism of a line state at a
triangle with the value `g` has the dimension `χ g ^ 2`. -/
theorem dimT_hom_lineState (g : K.OrdTriangle → G) (t : K.OrdTriangle) :
    h.dim (pivotalT c χ hχ) ((lineState c K g).hom t) = χ (g t) ^ 2 := by
  rw [dimT_eq_sum, Ix_lineState_hom, Finset.sum_singleton, deg_singleton,
    char_neg_mul_char_neg_of_pow_four hχ, sq]

end DouglasReutter
