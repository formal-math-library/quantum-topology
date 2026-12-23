import Canon.Lemmas.BordismPresentation.StringNet.Marked.DiscVertex
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Reading

/-!
# The source of the vertex of a marked face as a line

The vertex of a face with a boundary value starts at the strand from the marked point.  The colour
of the drawn vertex, bent at this strand, is the vertex again.

## Main definitions and results

* `BordismPresentation.StringNets.discLine`, `discLineMap`: the source of a vertex as a line.
* `BordismPresentation.StringNets.discLineMap_bend`: the drawn vertex, bent.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open _root_.StringNet (discSource walk boundaryWord)

universe v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The strand from the marked point of a face with the given boundary value, if there is one. -/
def discLine : Option (Center C) → List (C × Bool)
  | none => []
  | some y => [(y.1, true)]

variable [RightRigidCategory C]

/-- The source of the vertex of a face as the product over this line. -/
def discLineMap : ∀ y : Option (Center C), discSource y ⟶ lineObj (discLine y)
  | none => 𝟙 _
  | some y => (ρ_ y.1).inv

variable [PivotalCategoryB C]

/-- **A coevaluation before a morphism**, bent at its first strand, is the morphism. -/
theorem bend_letterCoeval (a : C × Bool) {V : List (C × Bool)} (φ : lineLetter a ⟶ lineObj V) :
    linePairing.bend [a] rfl (letterCoeval a ≫ lineLetter (opposite a) ◁ φ :
      listObj lineLetter [] ⟶ listObj lineLetter (revFlip opposite [a] ++ V)) =
      (ρ_ (lineLetter a)).hom ≫ φ := by
  refine Eq.trans (congrArg _ ?_) (linePairing.bend_unbend rfl _)
  have key : ∀ {X Y : List (C × Bool)} (g : lineObj X ⟶ lineObj Y) (l : opposite a :: X = _)
      (l' : opposite a :: Y = _), inWord (o := lineLetter) [opposite a] [] l l' g =
        lineLetter (opposite a) ◁ g := fun g l l' => by
    rw [show inWord (o := lineLetter) [opposite a] [] l l' g = onRight [opposite a] g by
      simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]]
    simp [onRight]
  rw [LetterPairing.unbend, cup_singleton]
  refine Eq.trans ?_ (congrArg (CategoryStruct.comp (letterCoeval a ≫ lineLetter (opposite a) ◁
    (ρ_ (lineLetter a)).inv)) (key (X := [a]) (Y := V) ((ρ_ (lineLetter a)).hom ≫ φ) rfl
      (by simp))).symm
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp

/-- **The colour of a drawn vertex**, bent at the strand from the marked point, is the vertex. -/
theorem discLineMap_bend : ∀ (y : Option (Center C)) {W : C} {V : List (C × Bool)}
    (φ : discSource y ⟶ W) (hW : W = lineObj V)
    (h : discTarget y W = lineObj (oppositeLine (discLine y) ++ V)),
    discLineMap y ≫ linePairing.bend (discLine y) rfl (bendDisc y φ ≫ eqToHom h) = φ ≫ eqToHom hW
  | none, _, V, φ, rfl, h => by
    refine (Category.id_comp _).trans ((linePairing.bend_nil _ _).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (Category.id_comp _))
  | some y, _, V, φ, rfl, h => by
    refine (congrArg (fun z => (ρ_ y.1).inv ≫ linePairing.bend [(y.1, true)] rfl z)
      (Category.comp_id _)).trans ?_
    refine (congrArg (CategoryStruct.comp (ρ_ y.1).inv)
      (bend_letterCoeval (y.1, true) φ)).trans ?_
    exact ((Iso.inv_hom_id_assoc (ρ_ y.1) φ)).trans (Category.comp_id φ).symm

end BordismPresentation.StringNets
