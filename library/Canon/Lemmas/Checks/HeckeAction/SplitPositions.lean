import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Canon.Lemmas.InfinityCat.ElementsModule
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Positions of colours with several clusters

## Main definition

* `LanglandsStatement.ConstantAction.splitPositions`
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

/-- At most one position, with a colour of several clusters. -/
def splitPositions :
    Subfunctor (FactorisationOperad.toFinPtd.{u} ⋙ ElementsModule.pointMaps) where
  obj P := {s | ∀ a, s.down (0 : Fin 1) = some a → ∃ i j, ¬ (P.colour a).cluster i j}
  map {P Q} f s hs b hb := by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨i, j, hij⟩ := hs a ha
    exact ⟨_, _, fun h' => hij (f.reflects a b h i j h')⟩

end LanglandsStatement.ConstantAction

end
