import Canon.DGGPR.StateSpace.Proofs.Bichrome.Word
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Cofilling

/-!
# Words in the closings of the standard surfaces

The outside of the handlebody has room for a word beside the links of the loops: the ends of the red
cycles of the word are at the feet of these links, and its strands go down to the surface.

## Main definitions

* `FieldTheoryResults.DGGPR.linkedWord`: the word up to the row of the feet.
* `FieldTheoryResults.DGGPR.wordPlace`, `FieldTheoryResults.DGGPR.closingImage`: its place in the outside.
* `FieldTheoryResults.DGGPR.footedFigure`, `FieldTheoryResults.DGGPR.guideFigure`: the figure with its strands.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open DefectTQFT.HandlebodyModel (footColour linkRow cubePlace)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- The place of a word in the cube of a closing, `δ` thick. -/
def wordPlace (g : ℕ) (δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + δ * (p.1 - 1 / 2), cubePlace g (16 / 5 * p.2.1 - 5 / 2), 9 / 16 + p.2.2 / 32)

/-- The cube of a word. -/
def wordCube : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The part of the column below a word, up to the height `h` in it, about its last two strands. -/
def guideBlock (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (5 / 8 : ℝ) 1 ×ˢ Ioc (-18 : ℝ) h

/-- The place of the first or second end of the red cycle `j` at the top of a word. -/
def linkSpot (g : ℕ) (b : Bool) (j : ℕ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 - (if b then 5 / 8 else 7 / 8) / 2 ^ (g - j), 1)

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of an expression on straight ribbons of length 18. -/
def footedFigure {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) : Figure C :=
  ({z ∈ ((RibbonDiagramB.boundary X).cylinder.map fun p => (p.1, p.2.1, 18 * p.2.2 - 18)).1 ∪
    E.figure.1 | -18 < z.1.2.2}, E.figure.2)

/-- Two strands `A+`, `A-` beside a word, up to the height `h` in it, with the cap `E`. -/
def guideFigure (A : C) (E : RibbonDiagramB C (guideRow (.of (A, true)) (.of (A, false))) .unit)
    (h r : ℝ) : Figure C :=
  ({z ∈ ((RibbonDiagramB.boundary (guideRow (.of (A, true)) (.of (A, false)))).cylinder.map fun p =>
      (p.1, 1 / 2 + p.2.1 / 2, (h + 18) * p.2.2 - 18)).1 | -18 < z.1.2.2}, ∅) ⊔
    E.figure.map fun p => (p.1, 1 / 2 + p.2.1 / 2, h + r * p.2.2)

open scoped Manifold in
/-- A figure in the cube of a closing, in the outside of the handlebody. -/
def closingImage (g : ℕ) (s : Shrink) (Γ : Figure C) :
    BordismFigure C (Complement.bordism g).carrier :=
  Figure.image (𝓡∂ (2 + 1)) (cofillingChart g s) Γ

/-- The row of a word as the row of the linking feet. -/
def linkStruct (c : ℕ → C) : (n : ℕ) → (P : FreeMonoidalCategory (C × Bool)) →
    (wordRow c n P ⟶ P.tensor (labelRow (footColour c c) (linkRow n)))
  | 0, P => (ρ_ P).inv
  | n + 1, P => linkStruct c n (P.tensor (cyclePair (c n))) ≫
    (α_ P (cyclePair (c n)) (labelRow (footColour c c) (linkRow n))).hom

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {L R : FreeMonoidalCategory (C × Bool)}

/-- **The word of a closing**, up to the row of the linking feet. -/
def linkedWord (cap : RibbonDiagramB C (guideRow L R) .unit) {c : ℕ → C}
    (b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L))
    (n : ℕ) (x : RibbonDiagramB.obj (blueRow F n .unit) ⟶ 𝟙_ C) :
    RibbonDiagramB C ((FreeMonoidalCategory.unit.tensor .unit).tensor (guideRow L R))
      (labelRow (footColour c c) (linkRow n)) :=
  (cycleWord i cap b n .unit .unit x).comp
    (.struct (linkStruct c n .unit ≫ (λ_ (labelRow (footColour c c) (linkRow n))).hom))

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The cap of no strands. -/
def emptyCap : RibbonDiagramB C (guideRow .unit .unit) .unit :=
  .struct (X := guideRow .unit .unit) (Y := .unit)
    ((λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ▷
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ≫ (λ_ _).hom)

end

end FieldTheoryResults.DGGPR

end
