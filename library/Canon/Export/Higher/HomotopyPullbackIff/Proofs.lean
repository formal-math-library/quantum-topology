import Canon.Export.Higher.HomotopyPullbackIff.Statements
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Proof of the invariance of homotopy pullback squares
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- The two commuting squares are homotopy pullback squares together.

Route: `HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence`, the library's invariance lemma,
which compares the comparison maps into the homotopy fibre products of a common functorial Kan
replacement. This does not need
the eight simplicial sets to be Kan complexes. -/
theorem isHomotopyPullback_iff_isHomotopyPullback_proved {W X Y Z W' X' Y' Z' : SSet.{u}}
    [SSet.KanComplex W] [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [SSet.KanComplex W'] [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z']
    {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : p ≫ f = q ≫ g)
    {p' : W' ⟶ X'} {q' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (sq' : p' ≫ f' = q' ≫ g')
    (d : W ⟶ W') (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (hp : p ≫ a = d ≫ p')
    (hq : q ≫ b = d ≫ q') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hd : HigherCat.IsWeakEquivalence d) (ha : HigherCat.IsWeakEquivalence a)
    (hb : HigherCat.IsWeakEquivalence b) (hc : HigherCat.IsWeakEquivalence c) :
    HigherCat.IsHomotopyPullback p q f g ↔ HigherCat.IsHomotopyPullback p' q' f' g' :=
  HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence hd ha hb hc hp hq hf hg sq sq'

end Export
