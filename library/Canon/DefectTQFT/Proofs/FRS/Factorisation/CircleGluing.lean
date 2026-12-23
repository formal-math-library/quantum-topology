/-
The gluing operation of a circle in a world sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluedUnique
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Exists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Circle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Circle

/-!
# The gluing operation of a circle

For a circle in a world sheet the glued correlators of the sheets cut along it with fields on the
caps exist and form one bilinear map.

## Main results

* `DefectTQFT.FRS.exists_circleGluing`: the bilinear map.
-/

open CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **The gluing operation of a circle exists and is bilinear.** -/
theorem exists_circleGluing (Z : RTTheory k θ d)
    (hW : ∀ W : WorldSheet k A, Nonempty (Double W) ∧ ∀ Wd : Double W, ∃! x, IsCorrelator Z Wd x)
    {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} (hf : IsCircleCollar X f r) (Xd : Double X)
    {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    ∃ G : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] Z.obj Xd.surface,
      ∀ φ φ' w, w = G φ φ' ↔ IsCircleValue Z Xd f r e e' φ φ' w := by
  refine exists_circleValueMap Z (fun W => (hW W).2) Xd e e' ?_ fun φ φ' w w' =>
    IsCircleValue.eq (fun W => (hW W).2) hf
  obtain ⟨Y⟩ := nonempty_circleCut hf (0 : bulkFields k A i j) (0 : bulkFields k A i' j')
  obtain ⟨Yd, P, glue, hH, hfold, -⟩ := Y.exists_isFoldedData_height hf θ e e' Xd (hW _).1.some
  obtain ⟨N, hN⟩ := exists_isFoldedCobordism hfold
  obtain ⟨y, hy, -⟩ := (hW _).2 Yd
  exact ⟨_, Y, Yd, P, glue, N, y, hH, hN, hy, rfl⟩

end DefectTQFT.FRS

end
