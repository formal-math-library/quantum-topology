import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerParamPaths
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerRound
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersModel

/-!
# The corners of round discs with cuts lie in one component

A path of planes, tilts and intervals gives a homotopy of maps out of the corner into bordisms
with minima, from the corner at its start to that at its end.  The data are connected, so all
these corners give homotopic restrictions.

## Main results

* `CobordismProgram.Oriented.CornerData.insertParam_cornerHom`: the ends of the homotopy.
* `CobordismProgram.Oriented.CornerData.isHomotopic_precomp_cornerAt`: one component.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism
open HigherCat CobordismLow
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (pairCorner part)
open CobordismLow.Sites (intervalReading)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Oriented.CornerData

/-- **The ends of the homotopy of a path of data** are the corners at its ends. -/
theorem insertParam_cornerHom (D : CornerData I) (t : Fin 2) :
    Local.insertParam _ (SSet.stdSimplex.obj₀Equiv.symm t : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        D.cornerHom intervalReading =
      D.cornerAt (if t = 0 then 0 else 1) := by
  refine (cancel_mono minimumSub.ι).1 (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  exact congrArg (fun w ↦ (D.comap w).family
    (z := (y.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) y.2) (read_vertex t l)

/-- A path of data gives homotopic restrictions at its ends. -/
theorem isHomotopic_precomp_cornerAt_ends (D : CornerData I) {F : Local.Diagram 2}
    (u : minimumSub.toDiagram ⟶ F) (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (D.cornerAt 0 ≫ u) G)
      (Canon.mapSpace.precomp (D.cornerAt 1 ≫ u) G) := by
  refine .of_homotopy _
    (Canon.mapSpace.ι₀_precompHomotopy (H := D.cornerHom intervalReading ≫ u) (fun d ↦ ?_) G)
    (Canon.mapSpace.ι₁_precompHomotopy (H := D.cornerHom intervalReading ≫ u) (fun d ↦ ?_) G)
  · rw [show D.cornerAt 0 = _ from (D.insertParam_cornerHom 0).symm]
    rfl
  · rw [show D.cornerAt 1 = _ from (D.insertParam_cornerHom 1).symm]
    rfl

/-- **All corners of tilted discs with cuts give homotopic restrictions**, also after a map out of
the bordisms with minima. -/
theorem isHomotopic_precomp_cornerAt {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    (D : CornerData P) (p : P) (D' : CornerData P') (p' : P') {F : Local.Diagram 2}
    (u : minimumSub.toDiagram ⟶ F) (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (D.cornerAt p ≫ u) G)
      (Canon.mapSpace.precomp (D'.cornerAt p' ≫ u) G) := by
  obtain ⟨v, c, lo, hi, ⟨hu₀, hc₀, ha₀, hb₀⟩, ⟨hu₁, hc₁, ha₁, hb₁⟩, h⟩ :=
    exists_cornerParamPath (N := max D.coords D'.coords) (D.indep p) (D'.indep p')
      (fun j r hr ↦ D.eq_zero p j r (le_of_max_le_left hr))
      (fun j r hr ↦ D'.eq_zero p' j r (le_of_max_le_right hr))
      (D.tilt_le p) (D'.tilt_le p') (D.low_lt_high p) (D.low_sq_le p) (D.high_sq_le p)
      (D'.low_lt_high p') (D'.low_sq_le p') (D'.high_sq_le p')
  let Γ : CornerData I :=
    { plane := v, tilt := c, low := lo, high := hi, coords := max D.coords D'.coords + 2
      indep := fun t ↦ (h t).1
      eq_zero := fun t ↦ (h t).2.1
      tilt_le := fun t ↦ (h t).2.2.1
      low_lt_high := fun t ↦ (h t).2.2.2.1
      low_sq_le := fun t ↦ (h t).2.2.2.2.1
      high_sq_le := fun t ↦ (h t).2.2.2.2.2 }
  rw [D.cornerAt_congr (D' := Γ) (q := 0) hu₀.symm hc₀.symm ha₀.symm hb₀.symm,
    D'.cornerAt_congr (D' := Γ) (q := 1) hu₁.symm hc₁.symm ha₁.symm hb₁.symm]
  exact Γ.isHomotopic_precomp_cornerAt_ends u G

end CobordismProgram.Oriented.CornerData

end
