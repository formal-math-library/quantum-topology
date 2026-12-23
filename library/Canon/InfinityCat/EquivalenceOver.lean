import Canon.InfinityCat.EquivalentOver

/-!
# Equivalences over a base

## Main definition

* `InfinityCat.IsEquivalenceOver q q' e`: `e` is an equivalence over the base from `q` to `q'`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {X Y S : SSet.{u}}

/-- A map `e : X ⟶ Y` is an *equivalence over `S`* between `q : X ⟶ S` and `q' : Y ⟶ S` if it
lies over `S` and has an inverse over `S` up to natural equivalences over `S`.

See more: lurie-htt p.174 ; lurie-htt p.229
Convention: for inner fibrations q and q', the source's domain; both composites are compared by natural transformations over S that are pointwise equivalences in the fibres. The source's marking of Cartesian or coCartesian edges is left out: maps with inverses over S keep these edges unasked. -/
def IsEquivalenceOver (q : X ⟶ S) (q' : Y ⟶ S) (e : X ⟶ Y) : Prop :=
  e ≫ q' = q ∧ ∃ g : Y ⟶ X, g ≫ q = q' ∧
    AreNaturallyEquivalentOver q (𝟙 X) (e ≫ g) ∧ AreNaturallyEquivalentOver q' (g ≫ e) (𝟙 Y)

end InfinityCat
