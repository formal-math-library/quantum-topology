import Canon.Lemmas.Bicategory.GradedWords.TwistedPivotal

/-!
# The structures of the 2-category of words twisted by the trivial character

For the trivial character the automorphisms of the words are identities, so the twisted
coevaluation, evaluation, adjunctions, planar pivotal structures and pivotal structure of the
2-category of words of graded finite sets are those of `GradedWords.planar G k`,
`GradedWords.planarMonoidal c` and `GradedWords.pivotal c`.

## Main results

* `GradedWords.planarT_one`, `GradedWords.planarMonoidalT_one`: the planar pivotal structures.
* `GradedWords.pivotalT_one_heq`: the pivotal structure.
-/

universe u v

open CategoryTheory Bicategory MonoidalCategory

namespace GradedWords

open SemistrictMonoidal

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The automorphism of a word for the trivial character is the identity. -/
theorem degTwist_one (X : Word G k) : degTwist (1 : AddChar G k) X = Iso.refl X :=
  Iso.ext rfl

/-- The coevaluation of a word twisted by the trivial character is the coevaluation. -/
theorem cupT_one (l : Word G k) : cupT (1 : AddChar G k) l = cup l := by
  rw [cupT, degTwist_one, Iso.refl_hom, MonoidalCategory.id_whiskerRight]
  exact Category.comp_id _

/-- The evaluation of a word twisted by the trivial character is the evaluation. -/
theorem capT_one (l : Word G k) : capT (1 : AddChar G k) l = cap l := by
  rw [capT, degTwist_one, Iso.refl_inv, MonoidalCategory.whiskerLeft_id]
  exact Category.id_comp _

/-- The adjunction of a word and its dual twisted by the trivial character is the adjunction of
the word and its dual. -/
theorem adjunctionT_one {a b : Deloop G k} (f : a ⟶ b) :
    adjunctionT (1 : AddChar G k) f = adjunction f :=
  Bicategory.Adjunction.ext (cupT_one _) (capT_one _)

/-- The planar pivotal structure of the 2-category of words twisted by the trivial character is
the planar pivotal structure of the 2-category of words. -/
theorem planarT_one : planarT (1 : AddChar G k) = planar G k := by
  have h : ∀ P Q : Bicategory.PlanarPivotal (Deloop G k), @PlanarPivotal.dual _ _ P = @PlanarPivotal.dual _ _ Q →
      HEq (@PlanarPivotal.adj _ _ P) (@PlanarPivotal.adj _ _ Q) → P = Q := by
    rintro ⟨d, a, _, _, _, _, _, _, _, _⟩ ⟨d', a', _, _, _, _, _, _, _, _⟩ hd ha
    obtain rfl : @d = @d' := hd
    obtain rfl : @a = @a' := eq_of_heq ha
    rfl
  exact h _ _ rfl (heq_of_eq (funext fun a => funext fun b => funext fun f => adjunctionT_one f))

variable (c : Bichar G k)

/-- The monoidal planar pivotal structure of a bicharacter twisted by the trivial character is
the monoidal planar pivotal structure of the bicharacter. -/
theorem planarMonoidalT_one : planarMonoidalT c (1 : AddChar G k) = planarMonoidal c := by
  have h : ∀ P Q : (semistrict c).PlanarPivotal, P.toPlanarPivotal = Q.toPlanarPivotal →
      P = Q := by
    rintro ⟨P, _, _, _, _, _, _⟩ ⟨Q, _, _, _, _, _, _⟩ hPQ
    obtain rfl : P = Q := hPQ
    rfl
  exact h _ _ planarT_one

/-- The pivotal structure of the 2-category of words twisted by the trivial character is the
pivotal structure of the 2-category of words. -/
theorem pivotalT_one_heq :
    HEq (pivotalT c (1 : AddChar G k) fun _ => one_pow 4) (pivotal c) := by
  have h : ∀ (P Q : (semistrict c).PlanarPivotal) (_ : P = Q) (S : Pivotal P) (S' : Pivotal Q),
      S.dualObj = S'.dualObj → HEq S.coev S'.coev → HEq S.ev S'.ev → HEq S.cuspC S'.cuspC →
      HEq S.cuspD S'.cuspD → HEq S S' := by
    rintro P _ rfl ⟨d, i, e, cC, cD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      ⟨d', i', e', cC', cD', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ hd hi he hC hD
    obtain rfl : d = d' := hd
    obtain rfl : i = i' := eq_of_heq hi
    obtain rfl : e = e' := eq_of_heq he
    obtain rfl : cC = cC' := eq_of_heq hC
    obtain rfl : cD = cD' := eq_of_heq hD
    rfl
  exact h _ _ (planarMonoidalT_one c) _ _ rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end GradedWords
