import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossArc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop
import Canon.Lemmas.BordismPresentation.StringNet.Marked.DiscSource

/-!
# A crossing joined to a marked polygon

The vertex at which a loop crosses the edge from a marked point, joined along this edge to the
vertex of the polygon, is the vertex of the polygon with a strand round it that crosses its source.

## Main results

* `BordismPresentation.StringNets.rotateLine_glueLines_eq`: a value joined to the last leg of
  another one is a morphism on this leg.
* `BordismPresentation.StringNets.rotateLine_glueLines_letterCrossing`: the crossing joined to the
  vertex of the polygon.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **A value joined to the last leg of another one** is a morphism on this leg, also after the
first leg is turned round. -/
theorem rotateLine_glueLines_eq {Y a b : C × Bool} {L : List (C × Bool)}
    (g : lineLetter Y ⟶ lineObj L) (c : 𝟙_ C ⟶ lineObj ([a, opposite Y, b] ++ [Y])) :
    rotateLine a ([opposite Y, b] ++ L) (glueLines [a, opposite Y, b] [Y] L c
        (letterCoeval Y ≫ lineLetter (opposite Y) ◁ g)) =
      rotateLine a [opposite Y, b, Y] c ≫ inWord (o := lineLetter) (X := [Y]) (Y := L)
        [opposite Y, b] [a] rfl rfl ((ρ_ (lineLetter Y)).hom ≫ g) := by
  have hb : linePairing.bend [Y] (V := L) rfl (letterCoeval Y ≫ lineLetter (opposite Y) ◁ g) =
    (ρ_ (lineLetter Y)).hom ≫ g := bend_letterCoeval Y g
  rw [glueLines_eq _ _ _ _ _ rfl rfl (by simp), rotateLine_eq _ _ _ rfl rfl,
    rotateLine_eq _ _ _ rfl rfl, ← hb]
  exact linePairing.turn_comp (U := [a]) (V := [opposite Y, b, Y]) (V' := [opposite Y, b] ++ L)
    (L' := [opposite Y, b, Y, a]) (T := [opposite Y, b]) (W := []) rfl rfl rfl rfl _ _ rfl rfl rfl
    rfl rfl (by simp) c _

/-- A morphism on the third leg of a crossing acts after the crossing. -/
theorem crossing_comp_inWord {Y : C} {a b : C × Bool} {L : List (C × Bool)}
    (u : 𝟙_ C ⟶ lineObj [a, b]) (c : Y ⊗ lineLetter a ⟶ lineLetter a ⊗ Y) (g : Y ⟶ lineObj L) :
    (turnOn (Y, false) ≫ insertLine [(Y, false), (Y, true)] [] u ≫
        (Yᘁ : C) ◁ ((α_ Y (lineLetter a) (lineObj [b])).inv ≫ c ▷ lineObj [b] ≫
          (α_ (lineLetter a) Y (lineObj [b])).hom)) ≫
      inWord (o := lineLetter) (X := [(Y, true)]) (Y := L) (L := [(Y, false), a, (Y, true), b])
        (L' := (Y, false) :: a :: (L ++ [b])) [(Y, false), a] [b] rfl rfl ((ρ_ Y).hom ≫ g) =
      letterCoeval (Y, true) ≫ (Yᘁ : C) ◁ ((ρ_ Y).inv ≫ Y ◁ u ≫
        (α_ Y (lineLetter a) (lineObj [b])).inv ≫ c ▷ lineObj [b] ≫
          (α_ (lineLetter a) Y (lineObj [b])).hom ≫ lineLetter a ◁ (g ▷ lineObj [b] ≫
            (appIso lineLetter L [b]).inv)) := by
  simp only [turnOn, letterCoeval, insertLine, inWord, onLeft, onRight, castIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv,
    appIso_nil_inv, List.cons_append, List.nil_append]
  monoidal

/-- **The crossing with the edge from a marked point, joined to the vertex of the polygon**, is the
vertex with a strand round it. -/
theorem rotateLine_glueLines_letterCrossing (A : C) (y : Center C) {L : List (C × Bool)}
    (g : y.1 ⟶ lineObj L)
    (c₁ : 𝟙_ C ⟶ lineObj ([(A, true), (y.1, false), (A, false)] ++ [(y.1, true)]))
    (h₁ : rotateLine (A, true) [(y.1, false), (A, false), (y.1, true)] c₁ =
      letterCrossing y (A, false)) :
    rotateLine (A, true) ([(y.1, false), (A, false)] ++ L)
        (glueLines [(A, true), (y.1, false), (A, false)] [(y.1, true)] L c₁
          (bendDisc (some y) g)) =
      bendDisc (some y) (crossArc A y g true) :=
  (rotateLine_glueLines_eq (Y := (y.1, true)) g c₁).trans ((congrArg (· ≫ _) h₁).trans
    (crossing_comp_inWord (turnOn (A, false)) (y.2.β (Aᘁ : C)).hom g))

end BordismPresentation.StringNets
