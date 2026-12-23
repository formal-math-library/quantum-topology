/-
Two different arrows between values are carried along a path of pinned squares.
-/
import Canon.FusionFieldTheory.Proofs.Extension.CellRelation
import Canon.FusionFieldTheory.Proofs.Extension.SignRows

/-!
# Values along a path of pinned squares

The rows of a path of pinned squares give invertible cells which carry the first square to the
last. If boundaries at the ends have values on the rows which agree along these cells, up to
invertible cells of the boundaries, then two different arrows across the first square are the
same as two different arrows across the last.

* `FusionFieldTheory.Extension.hasTwoCells_iff_of_natural_boundary`: conjugate squares and values.
* `FusionFieldTheory.Extension.hasTwoCells_iff_of_squarePath`: along a path of pinned squares.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Natural

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {e x x' : LabelBicat hC oneLabel}

/-- Cells between the rows of two squares and between their boundaries which carry the one square
and the values on its rows to the other keep two different arrows between the values. -/
theorem hasTwoCells_iff_of_natural_boundary {F F' : e ⟶ x} {G G' : e ⟶ x'} (wa : F ≅ F')
    (wb : G ≅ G') {f g f' g' : x ⟶ x'} {u : f ⟶ g} {u' : f' ⟶ g'} (a : f ≅ f') (b : g ≅ g')
    (hu : u ≫ b.hom = a.hom ≫ u') {A : F ≫ f ⟶ G} {B : F ≫ g ⟶ G} {A' : F' ≫ f' ⟶ G'}
    {B' : F' ≫ g' ⟶ G'} (hA' : A ≫ wb.hom = wa.hom ▷ f ≫ F' ◁ a.hom ≫ A')
    (hB' : B ≫ wb.hom = wa.hom ▷ g ≫ F' ◁ b.hom ≫ B') :
    HasTwoCells hA hs ht A (F ◁ u ≫ B) ↔ HasTwoCells hA hs ht A' (F' ◁ u' ≫ B') := by
  let j : F ≫ f ≅ F' ≫ f' :=
    Bicategory.whiskerRightIso wa f ≪≫ Bicategory.whiskerLeftIso F' a
  rw [← hasTwoCells_conj_iff hs ht j wb A (F ◁ u ≫ B)]
  have h₁ : j.inv ≫ A ≫ wb.hom = A' := by
    rw [hA']
    simp [j]
  have h₂ : j.inv ≫ (F ◁ u ≫ B) ≫ wb.hom = F' ◁ u' ≫ B' := by
    rw [Category.assoc, hB', Bicategory.whisker_exchange_assoc,
      ← Bicategory.whiskerLeft_comp_assoc F' u, hu, Bicategory.whiskerLeft_comp_assoc]
    simp [j]
  rw [h₁, h₂]

end Natural

section Path

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e x x' : LabelBicat hZ oneLabel}

/-- **Along a path of pinned squares.** When the values on the rows agree along the cells of the
paths of the rows, two different arrows across the first square are two across the last. -/
theorem hasTwoCells_iff_of_squarePath {F F' : e ⟶ x} {G G' : e ⟶ x'} (wa : F ≅ F')
    (wb : G ≅ G') {Γ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋1⦌}
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ 1 Γ = k)
    (hk' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌).δ 0 Γ = k') {f g f' g' : x ⟶ x'}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = g.edge)
    (hf' : edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = f'.edge)
    (hg' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k' = g'.edge)
    (A : F ≫ f ⟶ G) (B : F ≫ g ⟶ G) (A' : F' ≫ f' ⟶ G') (B' : F' ≫ g' ⟶ G')
    (hA' : ∀ a : f.point ≅ f'.point,
      HoPoint.arrow a.hom = (pathArrow (SSet.yonedaEquiv.symm Γ ≫
        (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map
          (constMap (pinned (diagramCells Z) _⦋1⦌)) →
      A ≫ wb.hom = wa.hom ▷ f ≫ F' ◁ (isoOfCell a).hom ≫ A')
    (hB' : ∀ b : g.point ≅ g'.point,
      HoPoint.arrow b.hom = (pathArrow (SSet.yonedaEquiv.symm Γ ≫
        (pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map
          (constMap (pinned (diagramCells Z) _⦋1⦌)) →
      B ≫ wb.hom = wa.hom ▷ g ≫ F' ◁ (isoOfCell b).hom ≫ B') :
    HasTwoCells hA hs ht A
        (F ◁ (HoPoint.edgeHom (p := f.point) (q := g.point) k hf hg : f ⟶ g) ≫ B) ↔
      HasTwoCells hA hs ht A'
        (F' ◁ (HoPoint.edgeHom (p := f'.point) (q := g'.point) k' hf' hg' : f' ⟶ g') ≫ B') := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_rowCells_of_squarePath
    (hrows := isSegalSpace_cells_row hZ (1 : ℕ)) (hcols := isSegalSpace_cells_column hZ (1 : ℕ))
    hk hk' (p := f.point) (q := g.point) (p' := f'.point) (q' := g'.point) hf hg hf' hg'
  exact hasTwoCells_iff_of_natural_boundary hs ht wa wb (isoOfCell a) (isoOfCell b) h (hA' a ha)
    (hB' b hb)

end Path

end FusionFieldTheory.Extension
