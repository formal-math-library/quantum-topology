import Canon.Export.Higher.HofibMap.Statements
import Canon.Lemmas.Export.Higher.CospanMaps

/-!
# Proof of the invariance of homotopy fibre products
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- A map of cospans of Kan complexes induces exactly one map of homotopy fibre products, a weak
homotopy equivalence when its components are.

Route: uniqueness by `Export.CospanMaps.existsUnique_map`; invariance by
`Export.CospanMaps.isWeakEquivalence_of_components`, that is by
`HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence`. Departure: the invariance is
the library's factorisation through a change of base and of the two sources, in place of the
earlier `Canon.isWeakEquivalence_hofibMap`. -/
theorem isWeakEquivalence_hoPullbackMap_proved {X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex Z'] (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z') (a : X ⟶ X')
    (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (∃! F : HigherCat.hoPullback f g ⟶ HigherCat.hoPullback f' g',
        IsInducedMap f g f' g' a b c F) ∧
      (HigherCat.IsWeakEquivalence a → HigherCat.IsWeakEquivalence b →
        HigherCat.IsWeakEquivalence c →
        ∀ F : HigherCat.hoPullback f g ⟶ HigherCat.hoPullback f' g',
          IsInducedMap f g f' g' a b c F → HigherCat.IsWeakEquivalence F) :=
  ⟨CospanMaps.existsUnique_map hf hg, fun ha hb hc _ ⟨h₁, h₂, h₃⟩ =>
    CospanMaps.isWeakEquivalence_of_components hf hg ha hb hc h₁ h₂ h₃⟩

end Export
