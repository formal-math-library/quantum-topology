/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourMirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFour
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourMirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOne
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneMirror

/-!
# The balls of the three patterns of moves

Each of the patterns `{0, 1}`, `{1, 4}` and `{3, 4}` has its ball in both signs.

## Main results

* `DefectTQFT.MoveBall.hasMoveBall`: the balls.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w' v

noncomputable section

namespace DefectTQFT.MoveBall

open SurgeryHQFT (HasMoveBall)

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- **The balls of the three patterns of moves**, in both signs and for all degrees. -/
theorem hasMoveBall (hS : S.IsGModular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ P ∈ [({0, 1} : Finset (Fin 5)), {1, 4}, {3, 4}], ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg,
      HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
        (GModular.isModular_neutral hS) σ P g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro P hP σ g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl <;> cases σ
  · exact hasMoveBall_zeroOne_opposite S c g hg hS
  · exact hasMoveBall_zeroOne S c g hg hS
  · exact hasMoveBall_oneFour S c g hg hS
  · exact hasMoveBall_oneFour_opposite S c g hg hS
  · exact hasMoveBall_threeFour_opposite S c g hg hS
  · exact hasMoveBall_threeFour S c g hg hS

end DefectTQFT.MoveBall

end
