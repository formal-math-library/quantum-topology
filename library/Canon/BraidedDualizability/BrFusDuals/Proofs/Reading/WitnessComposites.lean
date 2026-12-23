/-
Composites of arrows read off witnesses.
-/
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent

/-!
# Composites from witnesses

In a complete space an arrow of the homotopy category whose point is, up to isomorphism, the long
side of a witness over two others is their composite.

* `BraidedDualizability.Reading.homMk_comp_of_witness`, with its cases for 2-fold and 3-fold
  spaces.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

/-- An arrow whose point is the long side of a witness over two others is their composite. -/
theorem homMk_comp_of_witness {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {x y z : V.Obj} {p : (V.homSpace x y).Obj}
    {q : (V.homSpace y z).Obj} {r : (V.homSpace x z).Obj} (w : hoCat (V.compSpace x y z))
    (h₁ : (hoCat.map (V.compFirst x y z)).obj w ≅ hoCat.mk p)
    (h₂ : (hoCat.map (V.compSecond x y z)).obj w ≅ hoCat.mk q)
    (h₃ : (hoCat.map (V.compComposite x y z)).obj w ≅ hoCat.mk r) :
    hoCat.homMk p ≫ hoCat.homMk q = hoCat.homMk r := by
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 w
  have e : ∀ {p q : V.Obj} {a b : (V.homSpace p q).Obj}, (hoCat.mk a ≅ hoCat.mk b) →
      hoCat.homMk a = hoCat.homMk b := fun i => hoCat.homMk_eq_of_isEquivalentObj
    (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hV _ _) i)
  rw [← e h₁, ← e h₂, ← e h₃]
  exact hoCat.homMk_comp t

/-- The same for a 2-fold space, at a named length of indices. -/
theorem homMk_comp_of_witness_two {V : NUpleSimplicialSpace.{v} 2}
    (hV : IsCompleteNFoldSegal V) {x y z : V.Obj} {p : (V.homSpace x y).Obj}
    {q : (V.homSpace y z).Obj} {r : (V.homSpace x z).Obj} (w : hoCat (V.compSpace x y z))
    (h₁ : (hoCat.map (V.compFirst x y z)).obj w ≅ hoCat.mk p)
    (h₂ : (hoCat.map (V.compSecond x y z)).obj w ≅ hoCat.mk q)
    (h₃ : (hoCat.map (V.compComposite x y z)).obj w ≅ hoCat.mk r) :
    hoCat.homMk p ≫ hoCat.homMk q = hoCat.homMk r :=
  homMk_comp_of_witness (n := 0) hV w h₁ h₂ h₃

/-- The same for a 3-fold space, at a named length of indices. -/
theorem homMk_comp_of_witness_three {V : NUpleSimplicialSpace.{v} 3}
    (hV : IsCompleteNFoldSegal V) {x y z : V.Obj} {p : (V.homSpace x y).Obj}
    {q : (V.homSpace y z).Obj} {r : (V.homSpace x z).Obj} (w : hoCat (V.compSpace x y z))
    (h₁ : (hoCat.map (V.compFirst x y z)).obj w ≅ hoCat.mk p)
    (h₂ : (hoCat.map (V.compSecond x y z)).obj w ≅ hoCat.mk q)
    (h₃ : (hoCat.map (V.compComposite x y z)).obj w ≅ hoCat.mk r) :
    hoCat.homMk p ≫ hoCat.homMk q = hoCat.homMk r :=
  homMk_comp_of_witness (n := 1) hV w h₁ h₂ h₃

end BraidedDualizability.Reading
