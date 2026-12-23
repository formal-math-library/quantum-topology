/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# Presentations with the same invariants of drawings

Two presentations whose links have components of the same degrees and whose drawings have equal
invariants for equal colours of the links have equal values.

## Main results

* `ShortProofs.SurgeryHQFT.value_eq_of_drawnTrace_eq`: the values.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarDim)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Presentations of two fillings with equal invariants of drawings** and components of equal
degrees have equal values. -/
theorem value_eq_of_drawnTrace_eq {P P' : Filling S φ} (Q : SurgeryPresentation P)
    (Q' : SurgeryPresentation P') (e : Fin Q.components ≃ Fin Q'.components)
    (hdeg : ∀ c, Q'.linkDegree (e c) = Q.linkDegree c) {D : k} {N : G → ℕ}
    {R : ∀ a, Fin (N a) → C} (hR : ∀ a i, S.grading.component a (R a i))
    (htrace : ∀ (B : Fin Q.components → C) (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c))
      (B' : Fin Q'.components → C) (hB' : ∀ c, S.grading.component (Q'.linkDegree c) (B' c)),
      (∀ c, B' (e c) = B c) →
        Q'.drawnTrace P'.colouring.colour_mem hB' P'.colouring.hom =
          Q.drawnTrace P.colouring.colour_mem hB P.colouring.hom) :
    Q'.value D N R hR = Q.value D N R hR := by
  have hm : Q'.components = Q.components :=
    (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  rw [Q.value_eq_sum_drawnTrace, Q'.value_eq_sum_drawnTrace]
  let E : (∀ c, Fin (N (Q.linkDegree c))) ≃ ∀ c, Fin (N (Q'.linkDegree c)) :=
    e.piCongr fun c => finCongr (congrArg N (hdeg c).symm)
  have hcast : ∀ {g g' : G} (h : g = g') (i : Fin (N g)),
      R g' (finCongr (congrArg N h) i) = R g i := by
    rintro g _ rfl i
    rfl
  have hB : ∀ l c, R _ (E l (e c)) = R _ (l c) := fun l c => by
    rw [show E l (e c) = _ from Equiv.piCongr_apply_apply e _ l c]
    exact hcast (hdeg c).symm _
  refine congrArg₂ (· * ·) (congrArg (fun n : ℕ => D ^ (-(n : ℤ) - 1)) hm)
    (Fintype.sum_equiv E _ _ fun l => congrArg₂ (· * ·) ?_ ?_).symm
  · exact Fintype.prod_equiv e _ _ fun c => congrArg (scalarDim k) (hB l c).symm
  · exact (htrace _ _ _ _ (hB l)).symm

end ShortProofs.SurgeryHQFT

end
