/-
The structure `T_Z` of a defect theory is a linear Gray category with duals.
-/
import Canon.DefectTQFT.Gray.DualCategory
import Canon.Lemmas.Supplements.DefectGray.LimitDuals

/-!
# The Gray category with duals of a defect theory

The evaluations, coevaluations and triangulators of `T_Z` are the 3-morphisms that agree with the
theory on bent cubes and on the balls in which a Z is pulled straight, so the laws of duals hold.

## Main results

* `DefectTQFT.isLinearGrayCategoryWithDuals_tZ`: `T_Z` is a linear Gray category with duals.
* `DefectTQFT.eq_tZ_ev_iff`, `DefectTQFT.eq_tZ_coev_iff`, `DefectTQFT.eq_tZ_triangulator_iff`: its
  evaluations, coevaluations and triangulators are the values of `Z` on bent cubes and on the balls
  in which a Z is pulled straight.
-/

noncomputable section

open CategoryTheory Supplements.DefectGray

namespace DefectTQFT

open TensorValue

universe v u

variable {D : DefectData.{u} 3} {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
  [Z.Braided]

/-- With folds the compatible families of vectors form a linear Gray category with duals. -/
theorem isLinearGrayCategoryWithDuals_tZ : (tZ Z).IsLinearGrayCategoryWithDuals :=
  isLinearGrayCategoryWithDuals_dualOperationsOf (fun X => (existsUnique_ev Z X).choose_spec.1)
    (fun X => (existsUnique_coev Z X).choose_spec.1)
    fun f => (existsUnique_triangulator Z f).choose_spec.1

variable {Z} {a b : D.reading.data.D3} {f g : SurfaceWord D.reading.data a b}

/-- The evaluation of `X` is the only 3-morphism whose components are the values of `Z` on the cubes
over `X` that are bent into an arch. -/
theorem eq_tZ_ev_iff (X : FoldedSequence f g)
    {φ : threeMorphisms FoldedLabel.glyph Z (X.comp (FoldedSequence.dagger X)) .nil} :
    φ = (tZ Z).ev X ↔ ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
      V.IsBall (evMark X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom :=
  ⟨fun h => h ▸ (existsUnique_ev Z X).choose_spec.1, (existsUnique_ev Z X).choose_spec.2 φ⟩

/-- The coevaluation of `X` is the only 3-morphism whose components are the values of `Z` on the
cubes over `X` that are bent into a valley. -/
theorem eq_tZ_coev_iff (X : FoldedSequence f g)
    {φ : threeMorphisms FoldedLabel.glyph Z .nil (StepSequence.comp (FoldedSequence.dagger X) X)} :
    φ = (tZ Z).coev X ↔ ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
      V.IsBall (coevMark X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom :=
  ⟨fun h => h ▸ (existsUnique_coev Z X).choose_spec.1, (existsUnique_coev Z X).choose_spec.2 φ⟩

/-- The triangulator of `f` is the only 3-morphism whose components are the values of `Z` on the
balls in which the Z of `f` is pulled straight. -/
theorem eq_tZ_triangulator_iff (f : SurfaceWord D.reading.data a b)
    {φ : threeMorphisms FoldedLabel.glyph Z (FoldedSequence.zorro f) (FoldedSequence.straight f)} :
    φ = (tZ Z).triangulator f ↔ ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
      V.IsStraighteningBall f r.chart → φ.1 r = vec Z V.toHom :=
  ⟨fun h => h ▸ (existsUnique_triangulator Z f).choose_spec.1,
    (existsUnique_triangulator Z f).choose_spec.2 φ⟩

end DefectTQFT

end
