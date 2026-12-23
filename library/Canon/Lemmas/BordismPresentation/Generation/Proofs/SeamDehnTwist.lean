/-
The whiskered twist of a circle of a seam of a closed surface is a Dehn twist about it.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.CollarTurnTwist
import Canon.Lemmas.BordismPresentation.Generation.Twists.SeamCollar

/-!
# Seam twists as Dehn twists

For 1-cells `f` and `g` of the bordism bicategory whose composite is a closed surface, the twist
of a circle of the 1-manifold between them, whiskered by `f` and `g`, is the mapping cylinder of a
diffeomorphism which, or whose inverse, is a Dehn twist about that circle, pushed a little into
`f`.

## Main results

* `BordismPresentation.exists_isDehnTwist_seamTwist`: the seam twist is a Dehn twist.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

/-- **The seam twist of a closed surface**: the twist of the circle `j`, whiskered by `f` and
`g`, is the mapping cylinder of a diffeomorphism `L` such that `L` or its inverse is a Dehn twist
about the copy of `j` at half the width of the collar of `f`. -/
theorem exists_isDehnTwist_seamTwist {X Y Z : CobBicat 1} [IsEmpty X.as.carrier]
    [IsEmpty Z.as.carrier] (f : X ⟶ Y) (g : Y ⟶ Z) {j : Circle → Y.as.carrier}
    (hj : Function.Injective j)
    (hjl : IsLocalDiffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) ∞ j)
    {D : CollarDiffeo (cylinder Y.as) (cylinder Y.as)}
    (hD : IsCylinderTurn j twistCollarProfile D) {x : 𝟙 Y ⟶ 𝟙 Y} (hx : x = Class.ofDiffeo D) :
    ∃ L q : CollarDiffeo (f ≫ g) (f ≫ g),
      ((ρ_ f).inv ≫ f ◁ x ≫ (ρ_ f).hom) ▷ g = (mapCyl L).hom ∧ (q = L ∨ q = L.symm) ∧
      Surface.IsDehnTwist (glue f g).orientation ∅
        (range fun z => glueL f g (BordismB.outCollar f (halfLineMk (collarWidth / 2), j z)))
        (QuotientGroup.mk (toMember q)) := by
  obtain ⟨L, hL, e⟩ := exists_seamTwist f g isCollarProfile_twistCollarProfile hD hx
  obtain ⟨q, hq, hq'⟩ := exists_isDehnTwist_of_collarTurn (injective_seamCollar f g hj)
    (fun _ h => isLocalDiffeomorphAt_seamCollar f g hjl h) hL
  exact ⟨L, q, e, hq, hq'⟩

end BordismPresentation
