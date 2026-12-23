/-
Finiteness of the spaces of mixed surfaces and the common anomaly.
-/
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedValue
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularRep
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Finite spaces and one anomaly

The spaces of mixed surfaces are finite-dimensional, and roots of the dimensions with one value of
`τ⁺/D` have one anomaly `D/τ⁻`.

## Main definitions and results

* `FieldTheoryResults.RTDefect.finite_mixedSpace`: finite-dimensional spaces.
* `FieldTheoryResults.RTDefect.exists_anomaly`: the common anomaly.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i)) {D : ι → k}
  (hD : ∀ i, D i ^ 2 = premodularDim k (θ i))

include hθ hD in
/-- **The spaces of mixed surfaces are finite-dimensional.** -/
theorem finite_mixedSpace {Z : ∀ r, RTTheory k (θ r) (D r)} (val : ∀ r, WallValues (Z r))
    (hne : ∀ r, HasStates (θ r)) (X : MixedSurface θ) :
    Module.Finite k (mixedSpace val hne X) := by
  have : ∀ r, Module.Finite k (partSpace val hne X r) := fun r =>
    have := RT.finite_obj (hθ r) (hD r) (Z r) ((hne r (X.part r)).some.model.marked true)
    finite_circleSpace (val := val r) (hne r) (X.part r)
  exact inferInstanceAs (Module.Finite k (classProduct k X.classes (partSpace val hne X)))

include hθ hD in
omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **One anomaly.**  With one value of `τ⁺/D` there is one nonzero value of `D/τ⁻`. -/
theorem exists_anomaly (hC : ∀ i j, gaussSum k (θ i) 1 / D i = gaussSum k (θ j) 1 / D j) :
    ∃ κ : k, κ ≠ 0 ∧ ∀ i, D i / gaussSum k (θ i) (-1) = κ := by
  have key : ∀ i, gaussSum k (θ i) (-1) ≠ 0 ∧ D i ≠ 0 ∧
      D i / gaussSum k (θ i) (-1) = gaussSum k (θ i) 1 / D i := fun i => by
    have hne : D i ^ 2 ≠ 0 := by
      rw [hD]
      classical
      have := (hθ i).2.1
      cases nonempty_fintype (TensorCat.SimpleClass (C i))
      exact ((hθ i).isUnit_premodularDim k).ne_zero
    have hd : D i ≠ 0 := fun h => hne (by rw [h]; ring)
    have hm : gaussSum k (θ i) 1 * gaussSum k (θ i) (-1) = D i ^ 2 := by
      rw [hD, (hθ i).gaussSum_mul_gaussSum k]
    refine ⟨fun h => hne (by rw [← hm, h, mul_zero]), hd, ?_⟩
    rw [div_eq_div_iff (fun h => hne (by rw [← hm, h, mul_zero])) hd, hm, sq]
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_ne_zero, fun i => isEmptyElim i⟩
  · exact ⟨D i₀ / gaussSum k (θ i₀) (-1), div_ne_zero (key i₀).2.1 (key i₀).1, fun i => by
      rw [(key i).2.2, (key i₀).2.2, hC i i₀]⟩

end FieldTheoryResults.RTDefect

end
