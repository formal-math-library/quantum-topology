/-
The cells of a surface cut twice, read in bimodule functors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Surfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BimoduleReading

/-!
# Surfaces cut twice

Four vertices in order have six cells, and by the triangles the long one is the pasting of the
three short ones.  A reading of 1-morphisms carries this pasting to the pasting of the images, up
to one isomorphism which is natural in the middle part.  So the vector of a surface cut twice
along circles is the pasting of the vectors of its three parts.

## Main results

* `FusionFieldTheory.Handles.HomReading.map_paste`: **readings carry pastings to pastings.**
* `FusionFieldTheory.Handles.HomReading.cutIso_natural`: naturally in the middle part.
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHom_cutMove`: **a surface cut twice.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.HomReading

variable {S T : Type*} [Bicategory S] [Bicategory T] {ι : Type*} {a : ι → S} {c : ι → T}
  (E : HomReading a c) {i j l m n : ι} (p : a i ⟶ a j) {d d' : a j ⟶ a l} (q : a l ⟶ a m)

/-- The image of a composite of three parts as the composite of the images. -/
abbrev cutIso (d : a j ⟶ a l) : (E.hom i m).obj (p ≫ d ≫ q) ≅
    (E.hom i j).obj p ≫ (E.hom j l).obj d ≫ (E.hom l m).obj q :=
  (E.compIso p (d ≫ q)).symm ≪≫ whiskerLeftIso _ (E.compIso d q).symm

/-- **The comparison of a composite of three parts is natural in the middle part.** -/
theorem cutIso_natural (η : d ⟶ d') :
    (E.hom i m).map (p ◁ η ▷ q) ≫ (E.cutIso p q d').hom =
      (E.cutIso p q d).hom ≫ (E.hom i j).obj p ◁ (E.hom j l).map η ▷ (E.hom l m).obj q := by
  have h₁ : (E.hom i m).map (p ◁ η ▷ q) ≫ (E.compIso p (d' ≫ q)).inv =
      (E.compIso p (d ≫ q)).inv ≫ (E.hom i j).obj p ◁ (E.hom j m).map (η ▷ q) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, E.compIso_natural_right]
  have h₂ : (E.hom j m).map (η ▷ q) ≫ (E.compIso d' q).inv =
      (E.compIso d q).inv ≫ (E.hom j l).map η ▷ (E.hom l m).obj q := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, E.compIso_natural_left]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, reassoc_of% h₁,
    ← whiskerLeft_comp, h₂]
  simp only [whiskerLeft_comp, Category.assoc]

/-- **A reading carries a pasting to the pasting of the images.** -/
theorem map_paste {x : a i ⟶ a m} {b₁ : a j ⟶ a m} {b₂ : a l ⟶ a m} (gp : x ⟶ p ≫ b₁)
    (γ : b₁ ⟶ d ≫ b₂) (gq : b₂ ⟶ q) :
    (E.hom i m).map (gp ≫ p ◁ (γ ≫ d ◁ gq)) ≫ (E.cutIso p q d).hom =
      ((E.hom i m).map gp ≫ (E.compIso p b₁).inv) ≫ (E.hom i j).obj p ◁
        (((E.hom j m).map γ ≫ (E.compIso d b₂).inv) ≫
          (E.hom j l).obj d ◁ (E.hom l m).map gq) := by
  have h₁ : ∀ {y y' : a j ⟶ a m} (θ : y ⟶ y'),
      (E.hom i m).map (p ◁ θ) ≫ (E.compIso p y').inv =
        (E.compIso p y).inv ≫ (E.hom i j).obj p ◁ (E.hom j m).map θ := fun θ => by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, E.compIso_natural_right]
  have h₂ : (E.hom j m).map (d ◁ gq) ≫ (E.compIso d q).inv =
      (E.compIso d b₂).inv ≫ (E.hom j l).obj d ◁ (E.hom l m).map gq := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, E.compIso_natural_right]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Functor.map_comp, Category.assoc,
    reassoc_of% (h₁ (γ ≫ d ◁ gq)), ← whiskerLeft_comp, h₂]

end FusionFieldTheory.Handles.HomReading

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  (D : RectangleData F ⦋N⦌) {hW : IsMarked (pinnedMark (stepSpace Y))}

variable (hW) in
/-- The side between two vertices as a 1-morphism. -/
def sideHom (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    V.circleObj (hW := hW) D i ⟶ V.circleObj D j :=
  V.sideArr D f i j hij hj

variable (hW) in
/-- The edge of a vertex as a 1-morphism. -/
def circleHom (i : Fin (N + 1)) : V.circleObj (hW := hW) D i ⟶ V.lastObj D :=
  V.circleArr D i i le_rfl

variable (hW) in
/-- The cell of two vertices as a 2-morphism. -/
def surfaceHom (i j : Fin (N + 1)) (hij : i ≤ j) :
    V.circleHom D hW i ⟶ V.sideHom D hW j i j hij le_rfl ≫ V.circleHom D hW j :=
  V.surfaceCell D i j hij

/-- The long side of a triangle with its end as the composite of the short ones. -/
def triangleMove (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)
    [IsIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)] :
    V.sideHom D hW l i l (hij.trans hjl) le_rfl ≫ V.circleHom D hW l ≅
      V.sideHom D hW j i j hij le_rfl ≫ V.sideHom D hW l j l hjl le_rfl ≫ V.circleHom D hW l :=
  whiskerRightIso
      (isoOfCell (f := V.sideArr D l i l (hij.trans hjl) le_rfl)
          (g := compArr (V.sideArr D l i j hij hjl) (V.sideArr D l j l hjl le_rfl))
          (V.sideIsoComp D i j l hij hjl) ≪≫
        whiskerRightIso
          (isoOfCell (f := V.sideArr D l i j hij hjl) (g := V.sideArr D j i j hij le_rfl)
            (asIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)).symm)
          (V.sideHom D hW l j l hjl le_rfl)) _ ≪≫
    α_ _ _ _

/-- The triangle in the bicategory. -/
theorem surfaceHom_triangleMove (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)
    [IsIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)] :
    V.surfaceHom D hW i l (hij.trans hjl) ≫ (V.triangleMove D i j l hij hjl).hom =
      V.surfaceHom D hW i j hij ≫
        V.sideHom D hW j i j hij le_rfl ◁ V.surfaceHom D hW j l hjl :=
  V.surfaceCell_triangle D i j l hij hjl

/-- The long side of a surface cut twice, with its end, as the composite of the three parts. -/
def cutMove (i₀ i₁ i₂ i₃ : Fin (N + 1)) (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    [IsIso (V.moveSide (hW := hW) D i₂ i₃ i₁ i₂ h₂₃ h₁₂ le_rfl)]
    [IsIso (V.moveSide (hW := hW) D i₁ i₃ i₀ i₁ (h₁₂.trans h₂₃) h₀₁ le_rfl)] :
    V.sideHom D hW i₃ i₀ i₃ (h₀₁.trans (h₁₂.trans h₂₃)) le_rfl ≫ V.circleHom D hW i₃ ≅
      V.sideHom D hW i₁ i₀ i₁ h₀₁ le_rfl ≫ V.sideHom D hW i₂ i₁ i₂ h₁₂ le_rfl ≫
        V.sideHom D hW i₃ i₂ i₃ h₂₃ le_rfl ≫ V.circleHom D hW i₃ :=
  V.triangleMove D i₀ i₁ i₃ h₀₁ (h₁₂.trans h₂₃) ≪≫
    whiskerLeftIso _ (V.triangleMove D i₁ i₂ i₃ h₁₂ h₂₃)

/-- **A surface cut twice.** Up to the isomorphism of the surface with the composite of its three
parts, its cell is the pasting of theirs. -/
theorem surfaceHom_cutMove (i₀ i₁ i₂ i₃ : Fin (N + 1)) (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂)
    (h₂₃ : i₂ ≤ i₃) [IsIso (V.moveSide (hW := hW) D i₂ i₃ i₁ i₂ h₂₃ h₁₂ le_rfl)]
    [IsIso (V.moveSide (hW := hW) D i₁ i₃ i₀ i₁ (h₁₂.trans h₂₃) h₀₁ le_rfl)] :
    V.surfaceHom D hW i₀ i₃ (h₀₁.trans (h₁₂.trans h₂₃)) ≫
        (V.cutMove D i₀ i₁ i₂ i₃ h₀₁ h₁₂ h₂₃).hom =
      V.surfaceHom D hW i₀ i₁ h₀₁ ≫ V.sideHom D hW i₁ i₀ i₁ h₀₁ le_rfl ◁
        (V.surfaceHom D hW i₁ i₂ h₁₂ ≫
          V.sideHom D hW i₂ i₁ i₂ h₁₂ le_rfl ◁ V.surfaceHom D hW i₂ i₃ h₂₃) := by
  rw [← V.surfaceHom_triangleMove D i₁ i₂ i₃ h₁₂ h₂₃, whiskerLeft_comp, ← Category.assoc,
    cutMove, Iso.trans_hom, whiskerLeftIso_hom, ← Category.assoc]
  exact congrArg (· ≫ _) (V.surfaceHom_triangleMove D i₀ i₁ i₃ h₀₁ (h₁₂.trans h₂₃))

end FusionFieldTheory.CosliceTwo.SquareValues
