import Canon.HigherCat.HomotopyPullback

/-!
# Invariance of homotopy pullback squares
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- Let two commutative squares of Kan complexes be related by a map of squares all four
components of which are weak homotopy equivalences.  One of them is a homotopy pullback square
if and only if the other is.

Catalogue: qt-thm-w-export-ishomotopypullback-iff-of-isweakequivalence -/
theorem isHomotopyPullback_iff_isHomotopyPullback {W X Y Z W' X' Y' Z' : SSet.{u}}
    [SSet.KanComplex W] [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [SSet.KanComplex W'] [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z']
    {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : p ≫ f = q ≫ g)
    {p' : W' ⟶ X'} {q' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (sq' : p' ≫ f' = q' ≫ g')
    (d : W ⟶ W') (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (hp : p ≫ a = d ≫ p')
    (hq : q ≫ b = d ≫ q') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hd : HigherCat.IsWeakEquivalence d) (ha : HigherCat.IsWeakEquivalence a)
    (hb : HigherCat.IsWeakEquivalence b) (hc : HigherCat.IsWeakEquivalence c) :
    HigherCat.IsHomotopyPullback p q f g ↔ HigherCat.IsHomotopyPullback p' q' f' g' :=
  sorry

end Export
