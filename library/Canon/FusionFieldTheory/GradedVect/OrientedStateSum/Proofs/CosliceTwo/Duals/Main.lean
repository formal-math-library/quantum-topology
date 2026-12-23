import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.BaseAdjoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Composites
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Criterion
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Decomposition
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.PointLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.RowObjects
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Strict

/-!
# Duals of the levels

Every edge of the total space of the levels is, up to homotopy, one of the strict line at the
point of the grid, which splits there into a horizontal edge and a vertical one. Horizontal edges
have left adjoints because the base has them, vertical ones because they come from the line of
top cells, where they are adjointable; with dualizable objects this gives all duals.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_levels`
* `FusionFieldTheory.CosliceTwo.hasDuals_levels`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3}

section Generic

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {r : ℕ}
  {hr : ∀ a, IsSegalSpace ((((familyObj T).obj (r : SegalGamma)).cells 1).obj a)}
  {hc : ∀ b, IsSegalSpace (((familyObj T).obj (r : SegalGamma)).cells 1 ⋙
    (evaluation _ _).obj b)}

/-- A 1-morphism over the long side of a triangle of the strict line has a left adjoint as soon as
the images of the two short sides have one. -/
theorem exists_leftAdjoint_of_strictTriangle (y : levelPoint (lineCells T (r : SegalGamma) 1) 2)
    (h : ∀ i j : Fin 3, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) → ∀ {p q} (hp hq),
      ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc
        (mapPoint (strictTotal T r) (edgeOf _ y i j)) (x := p) (y := q) hp hq)))
    {a b : MarkedBicat (isMarked_pinned hr hc)} (f : a ⟶ b)
    (hf : SSet.π₀.mk (mapPoint (pinnedι _) f.edge) =
      SSet.π₀.mk (mapPoint (strictTotal T r) (edgeOf _ y 0 2))) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f) := by
  have e : ∀ i j, mapPoint (strictTotal T r) (edgeOf _ y i j) =
      edgeOf _ (mapPoint (strictTotal T r) y) i j := fun i j => IsPinned.mapPoint_edgeOf _ y i j
  have side : ∀ i j : Fin 3, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) → ∀ {E} (_ : E =
      edgeOf _ (mapPoint (strictTotal T r) y) i j),
      ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc E
        (rfl : startOf E = startOf E) (rfl : endOf E = endOf E))) := by
    intro i j hij E hE
    obtain rfl : mapPoint (strictTotal T r) (edgeOf _ y i j) = E := (e i j).trans hE.symm
    exact h i j hij _ _
  exact exists_leftAdjoint_of_triangle (mapPoint (strictTotal T r) y)
    (side 0 1 (Or.inl ⟨rfl, rfl⟩) rfl) (side 1 2 (Or.inr ⟨rfl, rfl⟩) rfl) f
    (hf.trans (congrArg SSet.π₀.mk (e 0 2)))

/-- An adjointable edge of a line is a right adjoint in the total spaces. -/
theorem exists_leftAdjoint_valueArr_of_isAdjointable
    (hc₂ : IsCompleteSegalSpace ((((familyObj T).obj (r : SegalGamma)).cells 1) _⦋2⦌))
    {e : levelPoint (((familyObj T).obj (r : SegalGamma)).cells 1) 1}
    (he : IsAdjointable (((familyObj T).obj (r : SegalGamma)).cells 1) e)
    {p q} (hp : startOf e = p) (hq : endOf e = q) :
    ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc e hp hq)) :=
  exists_leftAdjoint hr hc hc₂ (valueArr hr hc e hp hq)
    ((congrArg (IsAdjointable _) (mapPoint_pinnedι_pinAt e)).mpr he)

/-- Left adjoints from splittings of the edges of the strict line. -/
theorem exists_leftAdjoint_of_splits (hC : IsSymmetricMonoidalComplete (familyObj T))
    (hsplit : ∀ e : levelPoint (lineCells T ((1 : ℕ) : SegalGamma) 1) 1,
      ∃ y : levelPoint (lineCells T ((1 : ℕ) : SegalGamma) 1) 2,
        SSet.π₀.mk (edgeOf _ y 0 2) = SSet.π₀.mk e ∧
        ∀ i j : Fin 3, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) → ∀ {p q} (hp hq),
          ∃ l, Nonempty (Bicategory.Adjunction l
            (valueArr (isSegalSpace_cells_row hC ((1 : ℕ) : SegalGamma))
              (isSegalSpace_cells_column hC ((1 : ℕ) : SegalGamma))
              (mapPoint (strictTotal T 1) (edgeOf _ y i j)) (x := p) (y := q) hp hq)))
    {a b : LabelBicat hC oneLabel} (f : a ⟶ b) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f) := by
  obtain ⟨e, he⟩ := exists_strictTotal_edge T 1
    (mapPoint (pinnedι (((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1)) f.edge)
  obtain ⟨y, hy, hsides⟩ := hsplit e
  exact exists_leftAdjoint_of_strictTriangle y hsides f (he.symm.trans
    (π₀_mk_app_eq (((strictTotal T 1).app (op ⦋1⦌)).app (op ⦋0⦌)) hy.symm))

end Generic

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))

include hZ hZ' hd in
/-- A horizontal edge of the strict line is a right adjoint in the total spaces. -/
theorem exists_leftAdjoint_strictTotal_horizontal
    {hr : ∀ a, IsSegalSpace ((((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1 ⋙
      (evaluation _ _).obj b)}
    (e : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1) 1)
    (he : IsHorizontalLine Z 1 e) {p q} (hp : startOf (mapPoint (strictTotal (levels Z) 1) e) = p)
    (hq : endOf (mapPoint (strictTotal (levels Z) 1) e) = q) :
    ∃ l, Nonempty (Bicategory.Adjunction l
      (valueArr hr hc (mapPoint (strictTotal (levels Z) 1) e) hp hq)) :=
  exists_leftAdjoint_valueArr_map (hr₁ := isSegalSpace_levelsLine_column hZ hZ' 1)
    (hc₁ := isSegalSpace_levelsLine_row hZ hZ' 1) (strictTotal (levels Z) 1) e
    (exists_leftAdjoint_horizontal hZ hZ' (hB := isSegalSpace_baseLine_column hZ hZ' 1)
      (hB' := isSegalSpace_baseLine_row hZ hZ' 1) (hS := isSegalSpace_levelsLine_column hZ hZ' 1)
      (hS' := isSegalSpace_levelsLine_row hZ hZ' 1)
      (fun g => exists_leftAdjoint_base hZ hZ' hd (isSegalSpace_baseLine_column hZ hZ' 1)
        (isSegalSpace_baseLine_row hZ hZ' 1) g) _ (mapPoint_pinnedι_pinAt _) he) rfl hp hq

include hZ hZ' hd in
/-- A vertical edge of the strict line is a right adjoint in the total spaces. -/
theorem exists_leftAdjoint_strictTotal_vertical
    (hC : IsSymmetricMonoidalComplete (familyObj (levels Z)))
    (e : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1) 1)
    (he : underEdge Z 1 _ (lineEdge (levels Z) ((1 : ℕ) : SegalGamma) 1 e) ∈
      Set.range (((Codiagonal.verticalTotal (Codiagonal.decalage (pointGrid Z)) 1).app
        (op ⦋1⦌)).app (op ⦋0⦌)))
    {p q} (hp : startOf (mapPoint (strictTotal (levels Z) 1) e) = p)
    (hq : endOf (mapPoint (strictTotal (levels Z) 1) e) = q) :
    ∃ l, Nonempty (Bicategory.Adjunction l
      (valueArr (isSegalSpace_cells_row hC ((1 : ℕ) : SegalGamma))
        (isSegalSpace_cells_column hC ((1 : ℕ) : SegalGamma))
        (mapPoint (strictTotal (levels Z) 1) e) hp hq)) :=
  Exists.elim (exists_verticalEdge_of_strict Z 1 e he) fun _ h =>
    exists_leftAdjoint_valueArr_of_isAdjointable
      (isCompleteSegalSpace_cells_row hC (1 : ℕ) (op ⦋2⦌))
      (h.1 ▸ (isAdjointable_of_isVerticalEdge hZ hZ' hd h.2).map (topTotal (levels Z) 1)) hp hq

include hZ hZ' hd in
/-- The sides of a splitting are right adjoints. -/
theorem exists_split_levels (hC : IsSymmetricMonoidalComplete (familyObj (levels Z)))
    (e : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1) 1) :
    ∃ y : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1) 2,
      SSet.π₀.mk (edgeOf _ y 0 2) = SSet.π₀.mk e ∧
      ∀ i j : Fin 3, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) → ∀ {p q} (hp hq),
        ∃ l, Nonempty (Bicategory.Adjunction l
          (valueArr (isSegalSpace_cells_row hC ((1 : ℕ) : SegalGamma))
            (isSegalSpace_cells_column hC ((1 : ℕ) : SegalGamma))
            (mapPoint (strictTotal (levels Z) 1) (edgeOf _ y i j)) (x := p) (y := q) hp hq)) :=
  Exists.elim (exists_line_split hZ hZ' 1 e) fun y hy => ⟨y, hy.1, by
      rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) p q hp hq
      · exact exists_leftAdjoint_strictTotal_horizontal hZ hZ' hd _ hy.2.1 hp hq
      · exact exists_leftAdjoint_strictTotal_vertical hZ hZ' hd hC _ hy.2.2 hp hq⟩

include hZ hZ' hd in
/-- **Every 1-morphism of the levels has a left adjoint.** -/
theorem exists_leftAdjoint_levels (hC : IsSymmetricMonoidalComplete (familyObj (levels Z)))
    {a b : LabelBicat hC oneLabel} (f : a ⟶ b) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f) :=
  exists_leftAdjoint_of_splits hC (exists_split_levels hZ hZ' hd hC) f

include hZ hZ' hd in
/-- **The levels have duals.** -/
theorem hasDuals_levels : HasDuals (familyObj (levels Z)) :=
  hasDuals_of_leftAdjoints (isSymmetricMonoidalComplete_levels hZ hZ')
    (isDualizable_levels hZ hd (isSymmetricMonoidalComplete_levels hZ hZ').1)
    (exists_leftAdjoint_levels hZ hZ' hd _)

end FusionFieldTheory.CosliceTwo
