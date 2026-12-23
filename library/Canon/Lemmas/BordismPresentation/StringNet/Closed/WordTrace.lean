import Canon.Lemmas.BordismPresentation.StringNet.Words.Glue
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide

/-!
# Values closed along all their legs

Two values on opposite words close to an endomorphism of the unit.  When the values are unbent
morphisms this is the trace of their composite over the word, and in a cyclic pairing the order of
the two values does not matter.

## Main definitions and results

* `LetterPairing.closed`: two values composed along all their legs.
* `LetterPairing.wordTrace`: the trace over a word.
* `LetterPairing.closed_unbend`, `LetterPairing.closed_comm`: the two rules.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- Two values on opposite words composed along all their legs. -/
def closed {Z Z' : List ι} (e : Z' = revFlip flip Z) (a : listObj o [] ⟶ listObj o Z)
    (b : listObj o [] ⟶ listObj o Z') : listObj o [] ⟶ listObj o [] :=
  a ≫ P.bend Z (e.trans (List.append_nil _).symm) b

/-- The trace of an endomorphism of a word, closed on the left. -/
def wordTrace (X : List ι) (φ : listObj o X ⟶ listObj o X) : listObj o [] ⟶ listObj o [] :=
  P.unbend φ ≫
    (castIso o (congrArg (revFlip flip X ++ ·) (P.revFlip_revFlip' X).symm)).hom ≫
      P.cap (revFlip flip X)

/-- Two unbent morphisms close to the trace of their composite. -/
theorem closed_unbend {X A : List ι} (f : listObj o X ⟶ listObj o A)
    (g : listObj o A ⟶ listObj o X)
    (e : revFlip flip A ++ X = revFlip flip (revFlip flip X ++ A)) :
    P.closed e (P.unbend f) (P.unbend g) = P.wordTrace X (f ≫ g) := by
  rw [closed, P.bend_append _
      (show revFlip flip A ++ X = revFlip flip A ++ (revFlip flip (revFlip flip X) ++ []) by
        simp [P.revFlip_revFlip'])
      (by simp) (by simp) (by simp) (by simp),
    P.bend_target (show revFlip flip (revFlip flip X) ++ [] = X by simp [P.revFlip_revFlip'])
      _ rfl,
    bend_unbend, wordTrace]
  simp only [unbend, inWord_of_comp, inWord_castIso, Category.assoc, castIso_comp_inWord]
  congr 1
  simp [inWord_whole, inWord_comp_castIso_assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ HEq.rfl)) <;> simp [P.revFlip_revFlip']

variable {P}

/-- The closed composite does not depend on the order of the two values. -/
theorem closed_comm (hP : P.IsCyclic) {Z Z' : List ι} (e : Z' = revFlip flip Z)
    (e' : Z = revFlip flip Z') (a : listObj o [] ⟶ listObj o Z)
    (b : listObj o [] ⟶ listObj o Z') : P.closed e a b = P.closed e' b a := by
  subst e
  have h0 : P.turn [] Z rfl (List.append_nil Z).symm a = a := by
    rw [P.turn_nil Z rfl (List.append_nil Z).symm a]
    simp
  have h1 : P.turn (revFlip flip Z) [] (List.append_nil _).symm rfl b = b := by
    have := hP [] (revFlip flip Z) rfl (List.append_nil _).symm b
    rw [P.turn_nil (revFlip flip Z) rfl (List.append_nil _).symm b] at this
    simpa using this
  have key := glue_comm (P := P) [] Z [] (A := Z) (A' := revFlip flip Z) (M := []) a
    (b ≫ (castIso o (List.append_nil _).symm).hom) (e'.trans (List.append_nil _).symm)
    (List.append_nil Z).symm (by simp) (by simp) (by simp) (by simp) (by simp) rfl
  rw [P.turn_castIso_left, h1, h0, P.turn_nil] at key
  simp only [List.nil_append, castIso_refl, Iso.refl_hom, Category.comp_id,
    inWord_whole, Category.id_comp, P.bend_castIso] at key
  exact key

end LetterPairing

end BordismPresentation.StringNets
