/-
The kernels of the two resolutions of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Unoriented
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointObjects
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingTriangles
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistAdd

/-!
# The kernels of the resolutions of a crossing

The vertical resolution has the diagonal as kernel and the turn back the component o the cap
twisted by one; at height one in the cube a kernel is shifted by one and twisted by minus one.
Then the unoriented kernel of a crossing, shifted by one, is the cone of a morphism from the
resolution at height zero to that at height one.

## Main definitions and results

* `CautisKamnitzer.resolutionKernel`
* `CautisKamnitzer.exists_distTriang_resolution`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N a : ℕ} (ha₂ : a + 2 ≤ N)

/-- The kernel of a resolution: `turn` is the turn back, `height` the height in the cube. -/
def resolutionKernel (turn height : Bool) (i : Fin (a + 1)) :
    DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
  let K := bif turn then shiftedSheaf (capComponentSheaf ha₂ 2 w i) 0 1
    else (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha₂ 2 w)
  bif height then (shiftTwist _ 1 (-1)).obj K else K

theorem resolutionKernel_height (turn : Bool) (i : Fin (a + 1)) :
    resolutionKernel w ha₂ turn true i =
      (shiftTwist _ 1 (-1)).obj (resolutionKernel w ha₂ turn false i) :=
  rfl

/-- The unoriented kernel of a crossing depends on the strand above alone. -/
theorem unorientedCrossingKernel_crossingType (x y o : Bool) (i : Fin (a + 1)) :
    unorientedCrossingKernel w ha₂ (crossingType x y o) i =
      bif o then shiftedSheaf (crossingSheaf 2 w ha₂ i) 0 0
        else shiftedSheaf (twistedCrossingSheaf 2 w ha₂ i) 0 1 := by
  cases x <;> cases y <;> cases o <;> rfl

/-- **The kernel of a crossing is a cone between those of its resolutions.**  The resolution of
height `s` turns back exactly if `s = o`. -/
theorem exists_distTriang_resolution (x y o : Bool) (i : Fin (a + 1)) :
    ∃ (δ : resolutionKernel w ha₂ (!o) false i ⟶ resolutionKernel w ha₂ o true i)
      (j : resolutionKernel w ha₂ o true i ⟶
        (unorientedCrossingKernel w ha₂ (crossingType x y o) i)⟦(1 : ℤ)⟧)
      (p : (unorientedCrossingKernel w ha₂ (crossingType x y o) i)⟦(1 : ℤ)⟧ ⟶
        (resolutionKernel w ha₂ (!o) false i)⟦(1 : ℤ)⟧),
      Triangle.mk δ j p ∈ distTriang _ := by
  let X := (chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)
  rw [unorientedCrossingKernel_crossingType]
  cases o
  · obtain ⟨ι, π, δ, hT⟩ := exists_distTriang_twistedCrossing ha₂ 2 w i
    have h := rot_of_distTriang _ (rot_of_distTriang _
      ((X.derivedTwist (-1)).map_distinguished _ hT))
    let e₁ : (X.derivedTwist (-1)).obj (inDegreeZero ha₂ 2 w (normalisedCapComponent ha₂ 2 w i)) ≅
        resolutionKernel w ha₂ true false i :=
      ((derivedTwistSingleIso X (-1) 0).app _) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          ((twistAddIso (show (2 : ℤ) + -1 = 1 by norm_num)).app _) ≪≫
        ((derivedTwistSingleIso X 1 0).app _).symm
    let e₂ : ((X.derivedTwist (-1)).obj (inDegreeZero ha₂ 2 w (diagonalSheaf ha₂ 2 w)))⟦(1 : ℤ)⟧ ≅
        resolutionKernel w ha₂ false true i :=
      (((X.derivedTwist (-1)).commShiftIso (1 : ℤ)).app _).symm
    let e₃ : ((X.derivedTwist (-1)).obj
        (inDegreeZero ha₂ 2 w (normalisedTwistedCrossing ha₂ 2 w i)))⟦(1 : ℤ)⟧ ≅
        (shiftedSheaf (twistedCrossingSheaf 2 w ha₂ i) 0 1)⟦(1 : ℤ)⟧ :=
      (shiftFunctor _ (1 : ℤ)).mapIso ((derivedTwistSingleIso X (-1) 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          ((twistAddIso (show (2 : ℤ) + -1 = 1 by norm_num)).app _) ≪≫
        ((derivedTwistSingleIso X 1 0).app _).symm)
    exact exists_distTriang_of_isos h e₁.symm e₂.symm e₃.symm
  · obtain ⟨j, p, δ, hT⟩ := exists_distTriang_crossing ha₂ 2 w i
    have h := rot_of_distTriang _ (rot_of_distTriang _ hT)
    let e₁ : inDegreeZero ha₂ 2 w (diagonalSheaf ha₂ 2 w) ≅ resolutionKernel w ha₂ false false i :=
      Iso.refl _
    let e₂ : (inDegreeZero ha₂ 2 w (capComponentSheaf ha₂ 2 w i))⟦(1 : ℤ)⟧ ≅
        resolutionKernel w ha₂ true true i :=
      ((shiftTwistShiftIso X 1).app _).symm ≪≫
        ((shiftTwistAddIso X (zero_add 1) (show (1 : ℤ) + -1 = 0 by norm_num)).app _).symm ≪≫
        (shiftTwist X 1 (-1)).mapIso ((X.derivedTwist 1).mapIso ((shiftFunctorZero _ ℤ).app _))
    let e₃ : (inDegreeZero ha₂ 2 w (crossingSheaf 2 w ha₂ i))⟦(1 : ℤ)⟧ ≅
        (shiftedSheaf (crossingSheaf 2 w ha₂ i) 0 0)⟦(1 : ℤ)⟧ :=
      (shiftFunctor _ (1 : ℤ)).mapIso ((derivedTwistZeroIso X).app _).symm
    exact exists_distTriang_of_isos h e₁.symm e₂.symm e₃.symm

end CautisKamnitzer

end
