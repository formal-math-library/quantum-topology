/-
Loops can be added in the wide rings of the model.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.LoopNetwork
import Canon.DefectTQFT.Proofs.FRS.Mark.LoopVectors
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LoopModel

/-!
# Loops in the wide rings

A network which shows the model fragment and the radius of an insertion gets a loop of either
sense in the wide ring without changing its vectors.

Everything here serves the proof that the prescription gives one correlator.

## Main results

* `DefectTQFT.FRS.hasWideLoops`: loops in the wide rings.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Real Metric Clasper DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- **Loops can be added in the wide rings.** -/
theorem hasWideLoops (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (h₀ : IsColumnData D F m κ) (b : X.Bulk) : HasWideLoops Z h₀ b := by
  intro N hN hin hline hcoupon hplanar σ hσ
  obtain ⟨-, hR, -, hWi, -⟩ := (F b).insertionDisc_spec
  have hline' := hline.trans ((F b).lineFigure_eq (by norm_num) (by norm_num))
  obtain ⟨φ, hφ⟩ := exists_loopShear
  obtain ⟨K, hK, hKN, hKL, hKp, hloop⟩ := exists_loopNetwork (F b) hφ (X.bulkField b)
    (fun x hx => height_pos_of_interior D (hWi hx)) hN hline' hcoupon hplanar
    (by rw [hR]; norm_num)
  obtain ⟨hl, hoff⟩ := hloop σ hσ
  exact ⟨_, K, haveEqualVectors_loopNetwork Z hθ hd hμΔ h₀ b hN hK hφ hin hline' hcoupon hplanar
    hKp hKN hKL, hl, hoff⟩

end DefectTQFT.FRS

end
