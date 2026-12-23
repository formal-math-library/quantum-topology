/-
The surgery exact triangle of hat and plus Floer homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusSquare
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusSteps
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.HasPlusTops
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatTriangleOfTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleModels
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# The surgery exact triangle, assembled

The single moves of the plus homology hold, the weighted inputs hold for generic paths and
families, and the tops of the surgery quadruples follow from them.  So the surgery exact triangles
of `ĤF` and `HF⁺` hold.

## Main results

* `FloerAnalysis.Surgery.Plus.surgery_exact_triangle`: the exact triangles.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FloerAnalysis.Surgery.Plus

/-- **The surgery exact triangles of `ĤF` and `HF⁺`.** -/
theorem surgery_exact_triangle
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
    {o₀ : Manifold.Orientation (𝓡 3) M₀}
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
    {o₁ : Manifold.Orientation (𝓡 3) M₁}
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ConnectedSpace M₀ ∧ ConnectedSpace M₁ ∧
    ((∃ A : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₁ C) ∧
    ((∃ A : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₁ C) ∧
    (∀ A B C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A → IsTotalHatHomology o₀ B →
      IsTotalHatHomology o₁ C →
      ∃ (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (h : C →ₗ[ZMod 2] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f) ∧
    ∀ A B C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A → IsTotalPlusHomology o₀ B →
      IsTotalPlusHomology o₁ C →
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f :=
  haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have htri := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface) =>
    Δ.holdsForGenericPaths_triangleFacts (z := z)
  have hI : MinusParity.SystemInputs := MinusParity.systemInputs
  surgery_exact_triangle_of_models
    (plusStepInputs.moveInputs hI) (hasPlusSquareZero hI) hasPlusTriangleFacts
    (fun F => hasTriangleModels_of_fredholm F hp hp' fun _ Δ _ _ _ hij hjl hil =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1)
    (hasPlusTops hp hp' hI hasPlusTriangleFacts) h₀ h₁ (moveInputs_of_triangles htri)
    (exists_hat_triangle_of_triangles htri h₀ h₁).2

end FloerAnalysis.Surgery.Plus

end
