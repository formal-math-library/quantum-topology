/-
Loops of lines of coloured bordisms with one colour moving along a loop.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConstantPaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ColourlessLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ConstantColour
import Canon.FusionFieldTheory.Proofs.Powers.CircleHomotopy
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# Lines coloured along loops

A surface which avoids the intervals of the first direction, coloured along a loop of colours,
gives a loop of coloured lines whose image without colours is constant, by the lines of families of
cells with unit faces in that direction and their naturality.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_colourLoop`: **the loop of lines of a loop of colours.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Stabilise (paint)
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {a : SimplexCategory}

/-- **The loop of lines of a loop of colours.**  A cell avoiding the intervals of the first
direction, coloured along a loop of colours at `b`, gives a loop of coloured lines at its line
painted with `b`, whose image without colours is constant. -/
theorem exists_colourLoop (q : (lengthCells (planar E) a) _⦋0⦌)
    (hq : AvoidsIntervals (k := 1) (m := 1) (K := lineLevel a) q) {b : B} (γ : C(I, B))
    (h₀ : γ 0 = b) (h₁ : γ 1 = b) :
    ∃ (x : circle ⟶ (relHom (gammaUnit (colouredPlanar E B))).obj (op (lineLevel a)))
      (hp : closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B) (lineLevel a) (paint b q))
      (hσ : HasUnitFaceFamily 1 (n := 1) (colouredPlanar E B) (lineLevel a)
        (SSet.yonedaEquiv.symm (StableStrTuple.colourPath q γ) :
          Δ[1] ⟶ lengthCells (colouredPlanar E B) a)),
      circleProj ≫ x = cellLines _ hσ ∧
        x.app (op ⦋0⦌) circleBase = lineCell (colouredPlanar E B) (paint b q) hp ∧
        x ≫ gammaLinesMap (planarForget E B) (op (lineLevel a)) =
          SSet.const (lineCell (planar E) q (hasUnitFaces_of_avoids hq)) := by
  let K := (op (loopIndex 1 (n := 1) (lineLevel a)) : (Fin 2 → SimplexCategory)ᵒᵖ)
  let η : (lengthCells (colouredPlanar E B) a) _⦋1⦌ := StableStrTuple.colourPath q γ
  have hσa : AvoidsIntervals (k := 1) (m := 1) (K := lineLevel a) η := fun y hy i hi j => by
    obtain ⟨z, hz, rfl⟩ := (GraphInf.support_image_colour _ _).le hy
    exact hq _ ⟨_, hz, rfl⟩ i hi j
  have hpa : AvoidsIntervals (k := 1) (m := 1) (K := lineLevel a)
      (paint b q : (lengthCells (colouredPlanar E B) a) _⦋0⦌) := fun y hy =>
    hq y ((GraphInf.support_image_colour _ _).le hy)
  have hσ := hσa.hasUnitFaceFamily
  have hp := hasUnitFaces_of_avoids hpa
  have hend : ∀ i : Fin 2, intervalVertex i ≫
      (SSet.yonedaEquiv.symm η : Δ[1] ⟶ lengthCells (colouredPlanar E B) a) =
        SSet.const (paint b q) := fun i => by
    rw [intervalVertex, SSet.const_comp]
    refine congrArg SSet.const ?_
    change StableStrTuple.spatial (fun _ : Fin 1 => i) (StableStrTuple.colourPath q γ) = _
    refine (StableStrTuple.spatial_colourPath q γ i).trans
      (StableStrTuple.colour_congr q _ _ fun β z _ => ?_)
    fin_cases i
    exacts [h₀, h₁]
  obtain ⟨x, hx, hxb⟩ := exists_circle_desc (cellLines _ hσ) (x := lineCell _ _ hp) fun i =>
    comp_cellLines_eq_const (intervalVertex i) hσ (hend i) hp
  refine ⟨x, hp, hσ, hx, hxb, circleProj_hom_ext ?_⟩
  rw [← Category.assoc, hx, SSet.comp_const]
  have hf : (SSet.yonedaEquiv.symm η : Δ[1] ⟶ lengthCells (colouredPlanar E B) a) ≫
      ((planarForget E B).app ((1 : ℕ) : SegalGamma)).app K = SSet.const q := by
    rw [SSet.yonedaEquiv_symm_comp, ← FusionFieldTheory.yonedaEquiv_symm_σ]
    refine congrArg SSet.yonedaEquiv.symm ?_
    change StableStrTuple.forgetColour (StableStrTuple.colourPath q γ) =
      StableStrTuple.spatial (SimplexCategory.σ (0 : Fin 1)).toOrderHom q
    exact (StableStrTuple.forgetColour_colour _ _ _).trans
      (congrArg (StableStrTuple.spatial · q) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  have h' : HasUnitFaceFamily 1 (n := 1) (planar E) (lineLevel a)
      (SSet.const q : Δ[1] ⟶ lengthCells (planar E) a) := by
    have := ((hasUnitFaceFamily_const_iff 1 (planar E) (lineLevel a) q).2
      (hasUnitFaces_of_avoids hq)).comp
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))
    rwa [SSet.comp_const] at this
  exact (cellLines_comp_relHomMap _ hσ hf h').trans (cellLines_const _ h')

end FusionFieldTheory.CosliceTwo
