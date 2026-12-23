/-
A half moved by a cylinder on its side alone.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfacePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereCut

/-!
# A half moved by a cylinder

Let a surface of length two have one circle at its last two vertices and let a cell of the side
carry the cell of its first part to that of its long face, as along a path of surfaces with
constant vertices.  Then the cell of its second part, moved by any identification of its side with
the identity, moves the first cell only by a cell of the side.  Thus a coloured cylinder moves a
disc only on its side, with no comparison of the sides.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.exists_moved_half`: **the moved half.**
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_surfaceHomAt_path`: the cell of the side along
  a path with constant vertices.
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}

/-- The cell of a triangle between given objects, along an isomorphism of the sides alone. -/
theorem exists_surfaceHomAt_sideIso {N : ℕ} (D : RectangleData F ⦋N⦌) (i j l : Fin (N + 1))
    (hij : i ≤ j) (hjl : j ≤ l) {e : MarkedBicat hW} {fl : e ⟶ o} (ha : V.circleObj D i = a)
    (hb : V.circleObj D j = b) (he : V.circleObj D l = e) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge)
    (hl : fl.edge = (V.circleArr (hW := hW) D l l le_rfl).edge)
    (hmove : IsIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)) :
    ∃ κ : V.sideHomAt D i l (hij.trans hjl) ha he ≅
        V.sideHomAt D i j hij ha hb ≫ V.sideHomAt D j l hjl hb he,
      V.surfaceHomAt D i l (hij.trans hjl) ha he ho hi hl ≫ κ.hom ▷ fl ≫ (α_ _ _ _).hom =
        V.surfaceHomAt D i j hij ha hb ho hi hj ≫
          V.sideHomAt D i j hij ha hb ◁ V.surfaceHomAt D j l hjl hb he ho hj hl := by
  subst ha hb he ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  obtain rfl := MarkedArr.ext' hl
  have hid : ∀ (p q : Fin (N + 1)) (h : p ≤ q),
      V.surfaceHomAt D p q h rfl rfl rfl (fi := V.circleHom D hW p) (fj := V.circleHom D hW q)
        rfl rfl = V.surfaceHom D hW p q h :=
    fun p q h ↦ (Category.id_comp _).trans (Category.comp_id _)
  have := hmove
  refine ⟨isoOfCell (f := V.sideArr D l i l (hij.trans hjl) le_rfl)
      (g := compArr (V.sideArr D l i j hij hjl) (V.sideArr D l j l hjl le_rfl))
      (V.sideIsoComp D i j l hij hjl) ≪≫
    whiskerRightIso (isoOfCell (f := V.sideArr D l i j hij hjl) (g := V.sideArr D j i j hij le_rfl)
      (asIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)).symm)
      (V.sideHom D hW l j l hjl le_rfl), ?_⟩
  exact ((congrArg (· ≫ _) (hid i l (hij.trans hjl))).trans
    (V.surfaceHom_triangleMove D i j l hij hjl)).trans
      (congrArg₂ (fun f g ↦ f ≫ V.sideHom D hW j i j hij le_rfl ◁ g) (hid i j hij) (hid j l hjl)).symm

/-- **The moved half.** When a cell of the side carries the first part to the long face, the
second part, with any identification of its side with the identity, moves the first only by a
cell of the side. -/
theorem exists_moved_half (D : RectangleData F ⦋2⦌) (ha : V.circleObj D 0 = a)
    (hb : V.circleObj D 1 = b) (hb' : V.circleObj D 2 = b) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge)
    (hl : fj.edge = (V.circleArr (hW := hW) D 2 2 le_rfl).edge)
    (hmove : IsIso (V.moveSide (hW := hW) D 1 2 0 1 (by decide) (by decide) le_rfl))
    (σ : V.sideHomAt D 0 1 (by decide) ha hb ⟶ V.sideHomAt D 0 2 (by decide) ha hb')
    (hσ : V.surfaceHomAt D 0 1 (by decide) ha hb ho hi hj ≫ σ ▷ fj =
      V.surfaceHomAt D 0 2 (by decide) ha hb' ho hi hl)
    (ι : V.sideHomAt D 1 2 (by decide) hb hb' ⟶ 𝟙 b) :
    ∃ σ' : V.sideHomAt D 0 1 (by decide) ha hb ⟶ V.sideHomAt D 0 1 (by decide) ha hb,
      V.surfaceHomAt D 0 1 (by decide) ha hb ho hi hj ≫ V.sideHomAt D 0 1 (by decide) ha hb ◁
          (V.surfaceHomAt D 1 2 (by decide) hb hb' ho hj hl ≫ ι ▷ fj ≫ (λ_ fj).hom) =
        V.surfaceHomAt D 0 1 (by decide) ha hb ho hi hj ≫ σ' ▷ fj := by
  obtain ⟨κ, hκ⟩ :=
    V.exists_surfaceHomAt_sideIso D 0 1 2 (by decide) (by decide) ha hb hb' ho hi hj hl hmove
  refine ⟨σ ≫ κ.hom ≫ V.sideHomAt D 0 1 (by decide) ha hb ◁ ι ≫ (ρ_ _).hom, ?_⟩
  rw [whiskerLeft_comp, ← Category.assoc, ← hκ, ← hσ]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, whisker_assoc_symm]
  bicategory

/-- A path with constant vertices gives a cell of the sides which carries the cell of one end to
that of the other. -/
theorem exists_surfaceHomAt_path (P : RectanglePath F ⦋1⦌) (hP : P.IsFixed)
    {D₀ D₁ : RectangleData F ⦋1⦌} (h₀ : P.at_ 0 = D₀) (h₁ : P.at_ 1 = D₁)
    (ha : V.circleObj D₀ 0 = a) (hb : V.circleObj D₀ 1 = b) (ho : V.lastObj D₀ = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D₀ 0 0 le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D₀ 1 1 le_rfl).edge)
    (ha' : V.circleObj D₁ 0 = a) (hb' : V.circleObj D₁ 1 = b) (ho' : V.lastObj D₁ = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) D₁ 0 0 le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) D₁ 1 1 le_rfl).edge) :
    ∃ σ : V.sideHomAt D₀ 0 1 (by decide) ha hb ⟶ V.sideHomAt D₁ 0 1 (by decide) ha' hb',
      V.surfaceHomAt D₀ 0 1 (by decide) ha hb ho hi hj ≫ σ ▷ fj =
        V.surfaceHomAt D₁ 0 1 (by decide) ha' hb' ho' hi' hj' := by
  subst h₀ h₁
  exact ⟨V.sideHomPath P hP 0 1 (by decide) ha hb ha' hb',
    V.surfaceHomAt_path P hP 0 1 _ _ _ _ _ _ _ _ _ _ _⟩

end FusionFieldTheory.CosliceTwo.SquareValues
