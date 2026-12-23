import Canon.Lemmas.NonAssocWordSubst
import Canon.Lemmas.Tangle.Parenthesized
import Canon.Tangle.Parenthesized

/-!
# From words of signs to monomials in one variable

A pair of non-associative words in the symbols `+` and `-` that give the signs of a tangle on its
two boundary lines becomes a pair of monomials in one variable when the signs are forgotten, and
these make the tangle a parenthesized tangle.
-/

namespace ComplementaryLemmas.ParenthesizedTangle

variable {a c : ℕ}

/-- The monomial in one variable with the parentheses of a word in the symbols `+` and `-`. -/
def forgetSigns : NonAssocWord Bool →* NonAssocWord Unit :=
  WithOne.mapMulHom (FreeMagma.map fun _ => ())

/-- The degree of the monomial is the number of signs. -/
theorem length_forgetSigns (w : NonAssocWord Bool) :
    (forgetSigns w).length = (FreeMonoid.toList (NonAssocWord.toFreeMonoid w)).length := by
  refine WithOne.cases_on w rfl fun m => ?_
  rw [NonAssocWord.length_toList_toFreeMonoid_coe]
  induction m with
  | ih1 x => rfl
  | ih2 x y hx hy => exact congrArg₂ (· + ·) hx hy

/-- Words that give the signs of a tangle on its two boundary lines make it a parenthesized
tangle. -/
theorem exists_upper_lower (T : TangleB a c) {u v : NonAssocWord Bool}
    (hu : FreeMonoid.toList (NonAssocWord.toFreeMonoid u) = T.topWord)
    (hv : FreeMonoid.toList (NonAssocWord.toFreeMonoid v) = T.botWord) :
    ∃ P : ParenthesizedTangleB a c,
      P.tangle = Quot.mk _ T ∧ P.upper = forgetSigns u ∧ P.lower = forgetSigns v := by
  refine ⟨⟨Quot.mk _ T, forgetSigns u, forgetSigns v, fun S h => ?_, fun S h => ?_⟩, rfl, rfl, rfl⟩
  · rw [length_forgetSigns, hu, TangleB.ncard_carrier_top_of_quot_mk_eq h]
  · rw [length_forgetSigns, hv, TangleB.ncard_carrier_bot_of_quot_mk_eq h]

end ComplementaryLemmas.ParenthesizedTangle
