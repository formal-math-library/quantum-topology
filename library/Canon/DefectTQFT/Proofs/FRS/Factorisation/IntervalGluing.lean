/-
The gluing operation of an interval in a world sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluedUnique
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Exists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Interval

/-!
# The gluing operation of an interval

For an interval between two points of the boundary of a world sheet the glued correlators of the
sheets cut along it with fields on the caps exist and form one bilinear map.

## Main results

* `DefectTQFT.FRS.exists_intervalGluing`: the bilinear map.
-/

open CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **The gluing operation of an interval exists and is bilinear.** -/
theorem exists_intervalGluing (Z : RTTheory k θ d)
    (hW : ∀ W : WorldSheet k A, Nonempty (Double W) ∧ ∀ Wd : Double W, ∃! x, IsCorrelator Z Wd x)
    {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A} (hf : IsIntervalCollar X f r M N)
    (Xd : Double X) {U U' : C} (e : U ≅ U'ᘁ) :
    ∃ G : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] Z.obj Xd.surface,
      ∀ ψ ψ' w, w = G ψ ψ' ↔ IsIntervalValue Z Xd f r e ψ ψ' w := by
  refine exists_intervalValueMap Z (fun W => (hW W).2) Xd e ?_ fun ψ ψ' w w' =>
    IsIntervalValue.eq (fun W => (hW W).2) hf
  obtain ⟨Y⟩ := nonempty_intervalCut hf (0 : boundaryFields k M N U) (0 : boundaryFields k N M U')
  obtain ⟨Yd, P, glue, hH, hfold, -⟩ := Y.exists_isFoldedData_height hf θ e Xd (hW _).1.some
  obtain ⟨W, hN⟩ := exists_isFoldedCobordism hfold
  obtain ⟨y, hy, -⟩ := (hW _).2 Yd
  exact ⟨_, Y, Yd, P, glue, W, y, hH, hN, hy, rfl⟩

end DefectTQFT.FRS

end
