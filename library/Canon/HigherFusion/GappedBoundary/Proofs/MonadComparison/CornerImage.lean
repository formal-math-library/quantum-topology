import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerUnit
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerNatural

/-!
# Endomorphisms at steps, carried along a map

Cells with one more index over a map are carried along a map of spaces, and so are the
endomorphisms that they give at the steps.

## Main results

* `HigherFusion.CornerCells.map_endo`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

namespace CornerCells

variable {X Y : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  {μ μ₁ : S ⋙ discrete ⟶ (truncation 2 1).obj X} {ν ν₁ : S ⋙ discrete ⟶ (truncation 2 1).obj Y}
  (E : CornerCells μ) (E' : CornerCells ν) (G : X ⟶ Y)
  (hμ : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ₁.app k)
  (hν : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ν.app k = ν₁.app k)
  {x y : X.Obj} {x' y' : Y.Obj} (ex : objMap G x = x') (ey : objMap G y = y')
  {A T : (arrowsSpan x y).space.Obj} {A' T' : (arrowsSpan x' y').space.Obj}
  (eA : objMap (homSpaceMapOfEq G ex ey) A = A') (eT : objMap (homSpaceMapOfEq G ex ey) T = T')
  (w : S.obj (op (biIndex 1 1))) (hw : IsOver μ ![x, y] w) (hw' : IsOver ν ![x', y'] w)
  (hA : IsRow μ (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
  (hA' : IsRow ν (arrowsSpan x' y') (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A')
  (hT' : IsRow ν (arrowsSpan x' y') (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T')

/-- The map induced on the steps between two rows. -/
abbrev stepImage : (arrowsSpan x y).space.homSpace A T ⟶ (arrowsSpan x' y').space.homSpace A' T' :=
  homSpaceMapOfEq (X := (arrowsSpan x y).space) (Y := (arrowsSpan x' y').space)
    (homSpaceMapOfEq G ex ey) eA eT

/-- A map that carries the cells carries the cell at a step. -/
theorem stepImage_arrowAt
    (hcell : ∀ {J : MultiSimplex 1} (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel),
      (G.app (op (cubeIndex 1 1 J))).app (op ⦋0⦌) (E.cell w f g) = E'.cell w f g)
    {J : MultiSimplex 1} (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    ((stepImage G ex ey eA eT).app (op J)).app (op ⦋0⦌)
        (E.arrowAt (hasCells_arrowsSpan x y) w hw hA hT f g) =
      E'.arrowAt (hasCells_arrowsSpan x' y') w hw' hA' hT' f g := by
  have hN := hasCells_arrowsSpan x y
  have hN' := hasCells_arrowsSpan x' y'
  have e : (((curryMap G).app (op ⦋1⦌)).app (op ((consFunctor 1).obj (⦋1⦌, J)))).app (op ⦋0⦌)
      (E.cell w f g) = E'.cell w f g := hcell f g
  have ec : (((curryMap (X := (arrowsSpan x y).space) (Y := (arrowsSpan x' y').space)
      (homSpaceMapOfEq G ex ey)).app (op ⦋1⦌)).app (op J)).app (op ⦋0⦌)
      (E.cellAt hN w hw f g) = E'.cellAt hN' w hw' f g := by
    refine Eq.trans (hoPullbackFunctor.map_fibrePoint (f := (arrowsSpan x y).vertices)
      (g := (arrowsSpan x y).objects) (f' := (arrowsSpan x' y').vertices)
      (g' := (arrowsSpan x' y').objects) ((curryMap G).app (op ⦋1⦌))
      ((curryMap G).app (op ⦋0⦌) ⊗ₘ (curryMap G).app (op ⦋0⦌)) (by ext : 1 <;> simp)
      (by subst ex ey; ext : 1 <;> simp [objPoint_comp_curryMap]) (E.cell w f g)
      (E.const_cell_vertices hN w hw f g) ?_)
        (fibrePoint_congr (f := (arrowsSpan x' y').vertices) (g := (arrowsSpan x' y').objects)
          e _ _)
    exact (congrArg (fun t => (SSet.const t : (Δ[0] : SSet.{0}) ⟶ _) ≫ _) e).trans
      (E'.const_cell_vertices hN' w hw' f g)
  refine Eq.trans (hoPullbackFunctor.map_fibrePoint (f := stepEnds (arrowsSpan x y))
    (g := stepRows (arrowsSpan x y) A T) (f' := stepEnds (arrowsSpan x' y'))
    (g' := stepRows (arrowsSpan x' y') A' T')
    ((curryMap (X := (arrowsSpan x y).space) (Y := (arrowsSpan x' y').space)
      (homSpaceMapOfEq G ex ey)).app (op ⦋1⦌))
    ((curryMap (X := (arrowsSpan x y).space) (Y := (arrowsSpan x' y').space)
        (homSpaceMapOfEq G ex ey)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (X := (arrowsSpan x y).space) (Y := (arrowsSpan x' y').space)
        (homSpaceMapOfEq G ex ey)).app (op ⦋0⦌)) (by ext : 1 <;> simp)
    (by subst eA eT; ext : 1 <;> simp <;> exact objPoint_comp_curryMap _ _)
    (E.cellAt hN w hw f g) (E.const_cellAt_ends hN w hw hA hT f g) ?_)
      (fibrePoint_congr (f := stepEnds (arrowsSpan x' y')) (g := stepRows (arrowsSpan x' y') A' T')
        ec _ _)
  exact (congrArg (fun t => (SSet.const t : (Δ[0] : SSet.{0}) ⟶ _) ≫ _) ec).trans
    (E'.const_cellAt_ends hN' w hw' hA' hT' f g)

/-- **The endomorphisms at the steps are carried along the map.** -/
theorem map_endo
    (hcell : ∀ {J : MultiSimplex 1} (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel),
      (G.app (op (cubeIndex 1 1 J))).app (op ⦋0⦌) (E.cell w f g) = E'.cell w f g)
    (f : ⦋1⦌ ⟶ ⦋1⦌) :
    ∃ hs : objMap (stepImage G ex ey eA eT)
        (pairsChart μ μ₁ hμ (arrowsSpan x y) w hw A T hA hT).self =
        (pairsChart ν ν₁ hν (arrowsSpan x' y') w hw' A' T' hA' hT').self,
      eqToHom (congrArg hoCat.mk hs).symm ≫ (hoCat.map (stepImage G ex ey eA eT)).map
          (E.endo (hasCells_arrowsSpan x y) w hw hA hT hμ f) =
        E'.endo (hasCells_arrowsSpan x' y') w hw' hA' hT' hν f ≫
          eqToHom (congrArg hoCat.mk hs).symm := by
  have hs : objMap (stepImage G ex ey eA eT)
      (pairsChart μ μ₁ hμ (arrowsSpan x y) w hw A T hA hT).self =
      (pairsChart ν ν₁ hν (arrowsSpan x' y') w hw' A' T' hA' hT').self := by
    rw [← E.arrowAt_zero (hasCells_arrowsSpan x y) w hw hA hT hμ f (fromZero edgeLevel),
      ← E'.arrowAt_zero (hasCells_arrowsSpan x' y') w hw' hA' hT' hν f (fromZero edgeLevel)]
    exact E.stepImage_arrowAt E' G ex ey eA eT w hw hw' hA hT hA' hT' hcell f _
  exact ⟨hs, eqToHom_comp_map_homOfEdge _ hs _ _
    (E.stepImage_arrowAt E' G ex ey eA eT w hw hw' hA hT hA' hT' hcell f _) _ _⟩

end CornerCells

end HigherFusion
