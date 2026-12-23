/-
Units at squares of slabs, read in the model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CubeUnit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ModelCells

/-!
# Units at squares of slabs in the model

Over a base whose composite with the strict line of the bases is a map of the total spaces, the
criterion for slabs takes the unit square below as the image of the square of the slab, and gives
the unit in the model of the two-level lax coslice.

## Main results

* `FusionFieldTheory.Colour.isUnitSquare_slab`: **the square of the slab in the model.**
-/

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Codiagonal (CubeCells total lowerTriangle splitEdge shiftTail)
open FusionFieldTheory.CosliceTwo (lineCells lineMap familyObj lineTotal strictTotal linePoint
  cubeLine levels baseLevels toBase firstTwo rowMap firstRow cubeSquare)
open SimplexCategory (σ δ const)

noncomputable section

namespace FusionFieldTheory.Colour

/-- A cell of the strict line goes to its cell of the total space. -/
theorem imageAt_strictTotal {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    {Y₁ : SimplicialObject (SimplicialObject SSet.{0})} {K : SSet.{0}}
    {φ₁ : lineCells T ((1 : ℕ) : SegalGamma) 1 ⟶ Y₁}
    {φ : ((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1 ⟶ Y₁}
    (h : φ₁ = strictTotal T 1 ≫ φ) {n b : ℕ}
    (y : K ⟶ ((T.obj (op ⦋n⦌)).obj ((1 : ℕ) : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋b⦌)))
    {y₂ : K ⟶ ((familyObj T).obj ((1 : ℕ) : SegalGamma)).obj (op (Codiagonal.pairIndex ⦋n⦌ ⦋b⦌))}
    (e : y ≫ lineTotal T 1 ⦋n⦌ ⦋b⦌ = y₂) (t : K _⦋0⦌) :
    imageAt φ₁ (lineCellAt (T := T) (r := 1) y t) =
      imageAt φ (totalCellAt (T := T) (r := 1) y₂ t) := by
  subst h e
  rfl

variable {Z : Canon.GammaSpace.{0} 3} {K : SSet.{0}}

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))
  {Y₁ : SimplicialObject (SimplicialObject SSet.{0})}
  (β : lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1 ⟶ Y₁)
  (hr : ∀ a, IsSegalSpace ((lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1).obj a))
  (hc : ∀ b, IsSegalSpace (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1 ⋙
    (evaluation _ _).obj b))
  (hB : ∀ a, IsSegalSpace ((lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1).obj a))
  (hB' : ∀ b, IsSegalSpace (lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1 ⋙
    (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (hr₂ : ∀ a, IsSegalSpace ((((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1).obj a))
  (hc₂ : ∀ b, IsSegalSpace (((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1 ⋙
    (evaluation _ _).obj b))
  (h₁ : IsEndSquare (lineMap (toBase Z) _ 1 ≫ β) (op ⦋1⦌))
  (h₀ : IsEndSquare (lineMap (toBase Z) _ 1 ≫ β) (op ⦋0⦌))
  (hY₁ : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y₁ _⦋0⦌).map (const ⦋0⦌ ⦋1⦌ j).op))
  (hY₁c : ∀ a, IsCompleteSegalSpace (Y₁.obj a))

include hZ hZ' hd hB hB' h₁ h₀ hY₁ hY₁c in
/-- **The square of the slab in the model carries a unit.** -/
theorem isUnitSquare_slab {c c' : CubeCells (firstTwo.obj Z) 1 K}
    {u : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋2⦌)}
    {p : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋0⦌)}
    (x : K ⟶ ((Codiagonal.rowCells (firstTwo.obj Z)).obj ((1 : ℕ) : SegalGamma)).obj
      (op (Codiagonal.lineFunctor.obj ⦋2⦌)))
    (hu : u ≫ ((Codiagonal.proj (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma)).app
        (op (Codiagonal.lineFunctor.obj ⦋2⦌)) =
      x ≫ ((Codiagonal.baseUnit (Codiagonal.rowCells (firstTwo.obj Z))).app
        ((1 : ℕ) : SegalGamma)).app (op (Codiagonal.lineFunctor.obj ⦋2⦌)))
    (hp₀ : u ≫ (total _ 1).map (const ⦋0⦌ ⦋2⦌ 0).op = p)
    (hp₂ : u ≫ (total _ 1).map (const ⦋0⦌ ⦋2⦌ 2).op = p)
    (e₀ : c.endEdge 0 = p ≫ (total _ 1).map (σ (0 : Fin 1)).op)
    (e₁ : c.endEdge 1 = u ≫ (total _ 1).map (δ (1 : Fin 3)).op)
    (e₁' : c'.endEdge 1 = u ≫ lowerTriangle 1 _ ≫ (total _ 1).map (δ (1 : Fin 3)).op)
    (hcube : c'.cube ≫ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).map
        (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op =
      c.cube ≫ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).map
        (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op)
    (hcolumn : c'.column = c.column)
    {v₁ : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋1⦌)}
    (hv₁ : u ≫ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).map (δ (0 : Fin 3)).op ≫
      splitEdge 1 (Codiagonal.decalage (firstTwo.obj Z)) ≫
        (total (Codiagonal.decalage (firstTwo.obj Z)) 1).map (δ (0 : Fin 3)).op = v₁)
    (t : K _⦋0⦌)
    (φ : ((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1 ⟶ Y₁)
    (hφ : lineMap (toBase Z) _ 1 ≫ β = strictTotal (levels Z) 1 ≫ φ)
    (hunit : IsUnitSquare hr₁ hc₁
      (imageAt φ (totalCellAt (T := levels Z) (r := 1) (n := 1) (b := 1)
        (by with_reducible exact cubeSquare c) t))
      (mapPoint φ (totalPointAt (T := levels Z) (r := 1) (n := 2)
        (by with_reducible exact u ≫ rowMap (levels Z) 1 (firstRow Z) ⦋2⦌) t)))
    (hadj : IsAdjointable Y₁ (edgeOf Y₁ (mapPoint φ (totalPointAt (T := levels Z) (r := 1) (n := 2)
        (by with_reducible exact u ≫ rowMap (levels Z) 1 (firstRow Z) ⦋2⦌) t)) 0 1))
    (hA₀ : ∀ (a₀ a : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1) 1)
      (j₀ : startOf a = endOf a₀) (j₁ : endOf a = startOf a₀),
      a₀ = linePointAt (T := levels Z) (r := 1) (n := 1)
        (by with_reducible exact c'.endEdge 0 ≫ linePoint Z 1 ⦋1⦌) t →
      a = linePointAt (T := levels Z) (r := 1) (n := 1)
        (by with_reducible exact v₁ ≫ linePoint Z 1 ⦋1⦌) t →
      let F := pinnedMarkMap (strictTotal (levels Z) 1) hr hc hr₂ hc₂
      Nonempty (F.pseudofunctor.map (valueArr hr hc a₀ rfl rfl) ⊣
        F.pseudofunctor.map (valueArr hr hc a j₀ j₁)))
    (hr' : ∀ a, IsSegalSpace ((diagramCells (model (familyObj (levels Z)))).obj a))
    (hc' : ∀ b, IsSegalSpace (diagramCells (model (familyObj (levels Z))) ⋙
      (evaluation _ _).obj b)) :
    IsUnitSquare hr' hc' ((cubeSquare c ≫ modelSquare (familyObj (levels Z))).app (op ⦋0⦌) t)
      (mapPoint (Bridge.cellsMap 1
          ((Extension.toModel (familyObj (levels Z))).app ((1 : ℕ) : SegalGamma)))
        (totalPointAt (T := levels Z) (r := 1) (n := 2)
          (by with_reducible exact u ≫ rowMap (levels Z) 1 (firstRow Z) ⦋2⦌) t)) := by
  have ez := CosliceTwo.linePoint_strictLine Z 1 ⦋2⦌
  have hk := imageAt_strictTotal hφ (n := 1) (b := 1) (by with_reducible exact cubeLine c)
    (by with_reducible exact CosliceTwo.cubeLine_strictLine c) t
  have hz := imageAt_strictTotal hφ (n := 2) (b := 0)
    (by with_reducible exact u ≫ linePoint Z 1 ⦋2⦌)
    (by with_reducible exact (Category.assoc _ _ _).trans (congrArg (u ≫ ·) ez)) t
  have hu' := isUnitSquare_cubeSquare hZ hZ' hd β hr hc hB hB' hr₁ hc₁ hr₂ hc₂ h₁ h₀ hY₁ hY₁c x
    hu hp₀ hp₂ e₀ e₁ e₁' hcube hcolumn hv₁ t
    ((congrArg₂ (IsUnitSquare hr₁ hc₁) hk hz).mpr hunit)
    ((congrArg (fun w ↦ IsAdjointable Y₁ (edgeOf Y₁ w 0 1)) hz).mpr hadj) hA₀
  have h := isUnitSquare_modelSquare (levels Z) hr' hc' (t := t) hu'
  with_reducible exact h

end FusionFieldTheory.Colour
