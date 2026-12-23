import Canon.Lemmas.Vertex.ConstantField

/-!
# The functions on a set as a graded vertex algebra

The vertex algebra of the functions on a set is graded with everything in degree zero.
-/

open VertexOperator CFT.ConstantField

noncomputable section

namespace ComplementaryLemmas.VertexModes

variable (κ : Type)

/-- Everything in degree zero. -/
def constantPiece (n : ℤ) : Submodule ℂ (κ → ℂ) := if n = 0 then ⊤ else ⊥

variable {κ}

theorem constantPiece_of_ne {n : ℤ} (hn : n ≠ 0) : constantPiece κ n = ⊥ := if_neg hn

theorem mem_constantPiece_zero (a : κ → ℂ) : a ∈ constantPiece κ 0 := by
  rw [constantPiece, if_pos rfl]
  exact Submodule.mem_top

variable (κ)

/-- The grading of the vertex algebra of functions with everything in degree zero. -/
def constantGrading : (piAlgebra κ).Grading where
  piece := constantPiece κ
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun n => ?_, eq_top_iff.2 fun a _ =>
      Submodule.mem_iSup_of_mem 0 (mem_constantPiece_zero a)⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have h : ⨆ (j : ℤ) (_ : j ≠ 0), constantPiece κ j = ⊥ :=
        iSup₂_eq_bot.2 fun j hj => constantPiece_of_ne hj
      rw [h]
      exact disjoint_bot_right
    · rw [constantPiece_of_ne hn]
      exact disjoint_bot_left
  vacuum_mem := mem_constantPiece_zero _
  translation_mem _ _ _ := Submodule.zero_mem _
  ncoeff_mem k l n a b ha hb := by
    change ((piField κ a)[[n]]) b ∈ _
    rw [ncoeff_piField_apply]
    split_ifs with hn
    · rcases eq_or_ne k 0 with rfl | hk
      · rcases eq_or_ne l 0 with rfl | hl
        · rw [hn]
          exact mem_constantPiece_zero _
        · rw [constantPiece_of_ne hl, Submodule.mem_bot] at hb
          rw [hb, mul_zero]
          exact Submodule.zero_mem _
      · rw [constantPiece_of_ne hk, Submodule.mem_bot] at ha
        rw [ha, zero_mul]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

end ComplementaryLemmas.VertexModes
