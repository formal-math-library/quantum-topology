/-
Values on rows carried back along a section of a map of targets.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowTarget

/-!
# Values on rows along sections

Let `c` be a section of a map of targets `ψ`. Then `ψ` carries the images under `c` of pins, objects
and 1-morphisms back to themselves. So it carries a value on an image row, with image pins at the
head, to a value on the row itself with the given pins. At the constants of a power and the
evaluation at a parameter these are the values of a family at the parameter.

## Main results

* `FusionFieldTheory.Extension.targetPin_section`, `targetMap_section_obj`,
  `targetHom_section_obj`: sections are undone.
* `FusionFieldTheory.Extension.IsRowValue.map_section`: **values on image rows.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M M' : Local.Diagram 2} {c : M ⟶ M'} {ψ : M' ⟶ M}
  (h : c ≫ ψ = 𝟙 M) {m a b n : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}

include h in
/-- Pinned cells come back from their images. -/
theorem targetPin_section (K : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    targetPin ψ (targetPin c K) = K := by
  have h' : pinnedMap (targetCells c m) ≫ pinnedMap (targetCells ψ m) = 𝟙 _ := by
    rw [Bridge.pinnedMap_comp,
      show targetCells c m ≫ targetCells ψ m = targetCells (c ≫ ψ) m from rfl, h]
    exact Bridge.pinnedMap_id _
  exact congrArg (fun t : pinned (labelCells M m) ⟶ pinned (labelCells M m) ↦ imageAt t K) h'

include h in
/-- Objects come back from their images. -/
theorem targetMap_section_obj (x : LabelBicat hM m) :
    (targetMap hM' hM (Functor.curry.map ψ) m).obj
      ((targetMap hM hM' (Functor.curry.map c) m).obj x) = x :=
  (targetMap_obj_trans (hC := hM) (hC' := hM') (hC'' := hM) (Functor.curry.map c)
    (G := Functor.curry.map ψ) rfl x).trans (targetMap_obj_of_eq_id (hC := hM)
      (by rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]) x)

include h in
/-- 1-morphisms come back from their images. -/
theorem targetHom_section_obj {x y : LabelBicat hM m} (f : x ⟶ y) :
    (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
      (targetMap_section_obj h x) (targetMap_section_obj h y)).obj
        ((targetMap hM hM' (Functor.curry.map c) m).map f) = f := by
  have hext : ∀ {g g' : x ⟶ y}, g.edge = g'.edge → g = g' := fun {g g'} hg ↦ by
    obtain ⟨ge, gs, gt⟩ := g
    obtain ⟨ge', gs', gt'⟩ := g'
    cases hg
    rfl
  exact hext ((edge_targetHom _ _ _ _).trans (targetPin_section h f.edge))

/-- A value may be read on an equal row. -/
theorem IsRowValue.congr_row {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
    {u : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {e p q : LabelBicat hM m} {Fa : e ⟶ p} {R R' : p ⟶ q} {Fb : e ⟶ q} {V : Fa ≫ R ⟶ Fb}
    (hR : R' = R) (hV : IsRowValue W u κ V) :
    IsRowValue W u κ (eqToHom (congrArg (Fa ≫ ·) hR) ≫ V) := by
  subst hR
  rwa [eqToHom_refl, Category.id_comp]

include h in
/-- **Values on image rows** are carried to values on the rows, with the pins given. -/
theorem IsRowValue.map_section {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M'}
    {u : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {e x y : LabelBicat hM m} {R : x ⟶ y}
    {P : (targetMap hM hM' (Functor.curry.map c) m).obj e ⟶
      (targetMap hM hM' (Functor.curry.map c) m).obj x}
    {Q : (targetMap hM hM' (Functor.curry.map c) m).obj e ⟶
      (targetMap hM hM' (Functor.curry.map c) m).obj y}
    {V : P ≫ (targetMap hM hM' (Functor.curry.map c) m).map R ⟶ Q}
    (hV : IsRowValue W (targetPin c u) κ V) :
    IsRowValue (W ≫ Functor.whiskerLeft _ ψ) u κ
      (eqToHom (congrArg ((targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
          (targetMap_section_obj h e) (targetMap_section_obj h x)).obj P ≫ ·)
            (targetHom_section_obj h R).symm) ≫
        (targetHomCompNat (hC := hM') (hC' := hM) (Functor.curry.map ψ)
          (targetMap_section_obj h e) (targetMap_section_obj h x)
            (targetMap_section_obj h y)).inv.app (P, _) ≫
        (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
          (targetMap_section_obj h e) (targetMap_section_obj h y)).map V) := by
  have hV' := hV.map_target (hM' := hM) ψ (targetMap_section_obj h e)
    (targetMap_section_obj h x) (targetMap_section_obj h y)
  rw [targetPin_section h u] at hV'
  exact hV'.congr_row (targetHom_section_obj h R).symm

end FusionFieldTheory.Extension
