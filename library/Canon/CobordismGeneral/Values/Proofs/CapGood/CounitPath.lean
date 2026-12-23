import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths

/-!
# Counits move along paths

A square carries a counit when one joined to it by a path of squares onto the long sides of a
path of triangles does: read with the second direction backwards, this is the invariance of
units.  Paths over one point of the base of a fibration run backwards.

## Main results

* `CobordismGeneral.Values.exists_path_symm`
* `CobordismGeneral.Values.IsCounitSquare.of_path`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen CobordismLow CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismGeneral.Values

/-- **A path over a point runs backwards.** -/
theorem exists_path_symm {K B : SSet.{0}} (p : K ⟶ B) [Fibration p] {b : B _⦋0⦌} {v w : K _⦋0⦌}
    (R : (Δ[1] : SSet.{0}) ⟶ K) (h₀ : intervalVertex 0 ≫ R = SSet.const v)
    (h₁ : intervalVertex 1 ≫ R = SSet.const w) (hR : R ≫ p = SSet.const b) :
    ∃ R' : (Δ[1] : SSet.{0}) ⟶ K, intervalVertex 0 ≫ R' = SSet.const w ∧
      intervalVertex 1 ≫ R' = SSet.const v ∧ R' ≫ p = SSet.const b := by
  let F := pullback p (SSet.const b : (Δ[0] : SSet.{0}) ⟶ B)
  have := Canon.fibration_pullback_snd p (SSet.const b : (Δ[0] : SSet.{0}) ⟶ B)
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex F := isFibrant_of_fibration (pullback.snd p (SSet.const b : Δ[0] ⟶ B))
  let T : (Δ[1] : SSet.{0}) ⟶ F := pullback.lift R (SSet.stdSimplex.isTerminalObj₀.from _)
    (by rw [hR, SSet.comp_const])
  have hT : SSet.π₀.mk (pathEnd T 1) = SSet.π₀.mk (pathEnd T 0) :=
    (SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv T)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]))).symm
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq hT
  have hend : ∀ i, (SSet.const (pathEnd T i) : Δ[0] ⟶ F) ≫ pullback.fst _ _ =
      intervalVertex i ≫ R := fun i => by
    rw [← eq_const_yonedaEquiv (intervalVertex i ≫ T), Category.assoc, pullback.lift_fst]
  refine ⟨SSet.yonedaEquiv.symm γ.edge ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [← Category.assoc, intervalVertex_zero_comp_edge γ, hend 1, h₁]
  · rw [← Category.assoc, intervalVertex_one_comp_edge γ, hend 0, h₀]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **Counits move along paths.** -/
theorem IsCounitSquare.of_path {U U' : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z z' : levelPoint Y 2}
    (hU : IsCounitSquare hrows hcols U z)
    (τU : (Δ[1] : SSet.{0}) ⟶ (Y _⦋1⦌) _⦋1⦌) (τz : (Δ[1] : SSet.{0}) ⟶ (Y _⦋2⦌) _⦋0⦌)
    (hτ : τU ≫ (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      τz ≫ (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    (hU₀ : intervalVertex 0 ≫ τU = SSet.const U) (hU₁ : intervalVertex 1 ≫ τU = SSet.const U')
    (hz₀ : intervalVertex 0 ≫ τz = SSet.const z) (hz₁ : intervalVertex 1 ≫ τz = SSet.const z') :
    IsCounitSquare hrows hcols U' z' := by
  have hrows' : ∀ a, IsSegalSpace ((revSecond.obj Y).obj a) := fun a =>
    isSegalSpace_revSpace (hrows a)
  have hcols' : ∀ b, IsSegalSpace (revSecond.obj Y ⋙ (evaluation _ _).obj b) := fun b => hcols b
  refine (isUnitSquare_revSecond_iff hrows' hcols').1
    (((isUnitSquare_revSecond_iff (hrows := hrows) (hcols := hcols) hrows' hcols').2 hU).of_path
      (Y := revSecond.obj Y) τU τz ?_ hU₀ hU₁ hz₀ hz₁)
  refine Eq.trans ?_ hτ
  exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => τU ≫ (Y _⦋1⦌).map θ.op) rev_map_const_one

end CobordismGeneral.Values

end
