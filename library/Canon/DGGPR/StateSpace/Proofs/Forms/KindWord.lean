import Canon.DGGPR.StateSpace.Proofs.Bichrome.Steps
import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordClosing
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Family

/-!
# Words with a colour for each red cycle

The red cycles of a word get labels of their own: the colours are families of objects indexed by the
labels of the cycles. Next to a strand some of the cycles have turned blue: there is a coupon in the
place of the little arc.

## Main definitions

* `DGGPR.LabelColour.leg`: the structure morphisms of the coend for families.
* `DGGPR.LabelColour.blueCoupon`, `DGGPR.LabelColour.turnCoupon`: the coupons of a word.
* `DGGPR.kindWord`, `DGGPR.kindFigure`: the words and their figures in a closing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open DefectTQFT.HandlebodyModel (footColour linkRow)
open RibbonDiagramB (obj)

universe v u

noncomputable section

namespace DGGPR

namespace LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {J : Type}

/-- The structure morphisms of the coend for families. -/
def leg (X : LabelColour J C) : X ⊗ (ᘁX : LabelColour J C) ⟶ blue F :=
  Discrete.natTrans fun a => i (X.obj a)

theorem obj_blueRow (a : Discrete (J → C)) : ∀ (n : ℕ) {B : FreeMonoidalCategory (C × Bool)}
    {B' : FreeMonoidalCategory (LabelColour J C × Bool)}, (obj B').obj a = obj B →
      (obj (blueRow (blue F) n B')).obj a = obj (blueRow F n B)
  | 0, _, _, h => h
  | n + 1, _, _, h => obj_blueRow a n (congrArg (· ⊗ F) h)

/-- A coupon on blue strands, with the same morphism for all labels. -/
def blueCoupon {n : ℕ} (x : obj (blueRow F n .unit) ⟶ 𝟙_ C) :
    obj (blueRow (blue F : LabelColour J C) n .unit) ⟶ 𝟙_ (LabelColour J C) :=
  Discrete.natTrans fun a => eqToHom (obj_blueRow a n rfl) ≫ x

variable [Preadditive C] {A G : C}

open Classical in
/-- The coupon that takes the place of a little arc of the kind `j` beside a strand: for the label
`G` it is the morphism `f`. -/
def turnCoupon (j : J) (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) :
    obj (FreeMonoidalCategory.unit.tensor (.of (blue A, true))) ⟶
      obj ((cyclePair (red C j)).tensor (.of (blue A, true))) :=
  Discrete.natTrans fun a => if h : a.as j = G then
    f ≫ eqToHom (congrArg (fun X : C => ((Xᘁ : C) ⊗ X) ⊗ A) h.symm) else 0

end LabelColour

open LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) [Preadditive C] {A G : C} {g : ℕ}

/-- The graphs in the boxes of the cycles: the first `m` cycles have turned blue. -/
def turnedPieces (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (m j : ℕ) :
    RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (FreeMonoidalCategory.unit.tensor (.of (blue A, true)))
      ((cyclePair (red C (Fin.ofNat (g + 1) j))).tensor (.of (blue A, true))) :=
  if j < m then .coupon _ _ (turnCoupon (Fin.ofNat (g + 1) j) f) else littleArc _ _

variable (cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
    (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit)
  (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) (m : ℕ)

/-- **The word** with a colour for each red cycle, where the first `m` cycles have turned blue. -/
abbrev kindWord : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
    ((FreeMonoidalCategory.unit.tensor .unit).tensor
      (guideRow (.of (blue A, true)) (.of (blue A, false))))
    (labelRow (footColour (fun j => red C (Fin.ofNat (g + 1) j))
      fun j => red C (Fin.ofNat (g + 1) j)) (linkRow (g + 1))) :=
  linkedWord (leg i) cap (turnedPieces f m) (g + 1) (blueCoupon x)

/-- The figure of the word in a closing. -/
abbrev kindFigure (s : Shrink) (δ : ℝ) :
    BordismFigure (LabelColour (Fin (g + 1)) C) (Complement.bordism g).carrier :=
  wordFigure (leg i) cap g s δ (linkLoops g) (blueCoupon x) fun j =>
    ⟨red C (Fin.ofNat (g + 1) j), turnedPieces f m j⟩

end DGGPR

end
