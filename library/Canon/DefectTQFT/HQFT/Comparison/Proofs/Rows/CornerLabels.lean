/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.Crossing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting

/-!
# Representatives resolve the corners of a row

The representatives of a finite set of degrees closed under inverses resolve the products of these
degrees at the corners of a row.

## Main results

* `FieldTheoryResults.SurgeryHQFT.cornerCompleteOn_label`: corner completeness.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open StateSum
open HQFT.StateSum (Reps)
open FieldTheoryResults.HQFTRows

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Corners

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ) {F : Finset G}
  (hF : ∀ g ∈ F, g⁻¹ ∈ F) {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)

include hF hN

/-- **Representatives of finitely many degrees resolve products of these degrees.** -/
theorem cornerCompleteOn_label (col : G → Finset (R.FinLabel F))
    (hcol : ∀ g, col g = Finset.univ.filter fun l => Graded.labelDeg F l = g) :
    CornerCompleteOn (tr := scalarTraceForm k) (Graded.label R.S F)
      (fun j => ((Graded.label R.S F j)ᘁ : C)) R.finTraceDual
      (fun a b c (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F c) i)
      (fun a b c (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F c) i) col (· ∈ F) := by
  have hS := Graded.isLabelFamily_label R.isRepresentative F
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
    fun _ _ f g => scalarTraceForm_comp_comm k f g
  have hB := fun a b c => R.isDualPair_cutoff (hN a b c)
  have hd : ∀ g a, a ∈ col g → Graded.labelDeg F a = g := fun g a ha => by
    simpa [hcol] using ha
  have hi : ∀ {g : G}, g ∈ F → Graded.Covers γ (Graded.labelDeg F) (Graded.label R.S F) g :=
    fun hg => Graded.covers_label R.isRepresentative F hg
  refine ⟨fun g h a c hg ha hc => ?_, fun g h a c hg ha hc => ?_, fun g h a c hg ha hc => ?_,
      fun g h a c hg ha hc => ?_, fun g h a c hg ha hc => ?_⟩ <;>
    obtain ⟨rfl, rfl⟩ := And.intro (hd g a ha) (hd h c hc) <;> rw [hcol]
  · exact hS.sum_covec012_comp_vec012 _ hcyc hB a c (hi hg)
  · exact hS.sum_covec021_comp_vec021 _ hcyc hB (R.covers_inv hF) a c (hi hg)
  · exact hS.sum_covec120_comp_vec120 _ hcyc hB (R.covers_inv hF) a c
      (hi (by simpa using hF _ hg))
  · exact hS.sum_covec102_comp_vec102 _ hcyc hB (R.covers_inv hF) a c (hi hg)
  · exact hS.sum_covec201_comp_vec201 _ hcyc hB (R.covers_inv hF) a c
      (hi (by simpa using hF _ hg))

end Corners

end FieldTheoryResults.SurgeryHQFT

end
