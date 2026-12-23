import Canon.AGS.ModuliAlgebra
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry

/-!
# The projection on trivial holonomy

The projection `χ⁰` of a monodromy is the member at the unit class of the family of projections
`χ^a = N d(a) ∑_b S_{a b} c(b̄)`.

## Main results

* `AGS.flatnessProjection_eq_characterProjection`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

namespace AGS

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [IsFusion k C] {A : C}

/-- **The projection on trivial holonomy is the member `χ⁰` of the family `χ^a`.** -/
theorem flatnessProjection_eq_characterProjection {κ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon (κ ≪≫ κ).symm)
    (M : Monodromy A) :
    flatnessProjection k κ M = characterProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1 M)
      (SimpleClass.unit k C) := by
  have e (b : TensorCat.SimpleClass C) :
      endScalar k (sPairing (κ ≪≫ κ).symm (SimpleClass.unit k C).out ((b.out)ᘁ : C)) =
        ribbonScalarDim k (κ ≪≫ κ).symm b.out := by
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso k b ((b.out)ᘁ : C)
    rw [sPairing_congr _ (Iso.refl _) j.symm, ← h.ribbonScalarDim_dual_out k b]
    exact sMatrix_unit_left k _ (SimpleClass.dual k b)
  rw [characterProjection, flatnessProjection, traceProjection, ribbonScalarDim_unit_out k _ h.1,
    one_smul]
  simp only [e]

end AGS
