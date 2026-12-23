import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.Lemmas.CategoryTheory.GradedMatVec


namespace CategoryTheory.SemisimpleSphericalExample

open MonoidalCategory PivotalCategory Limits
open scoped Canon.Models.GradedMatVec

theorem isSemisimpleSpherical_superSpaces :
    IsSemisimpleSpherical Canon.Models.GradedMatVec.Obj ℚ :=
  { toIsNondegenerateSpherical := Canon.Models.GradedMatVec.isNondegenerateSpherical
    exists_isSimpleRepresentatives :=
      ⟨Canon.Models.GradedMatVec.lines,
        ⟨by
          rintro _ ⟨d, rfl⟩
          exact Canon.Models.GradedMatVec.not_isZero_line d,
        by
          rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ hde
          exact Canon.Models.GradedMatVec.isEmpty_line_iso fun h => hde (congrArg _ h),
        Canon.Models.GradedMatVec.bijective_compSum_lines⟩⟩ }

theorem superSpaces_not_degenerate :
    IsSimpleRepresentatives ℚ Canon.Models.GradedMatVec.lines ∧
      Canon.Models.GradedMatVec.line 0 ∈ Canon.Models.GradedMatVec.lines ∧
      Canon.Models.GradedMatVec.line 1 ∈ Canon.Models.GradedMatVec.lines ∧
      IsEmpty (Canon.Models.GradedMatVec.line 0 ≅ Canon.Models.GradedMatVec.line 1) ∧
      leftDim (Canon.Models.GradedMatVec.line 0) =
        (1 : ℚ) • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      leftDim (Canon.Models.GradedMatVec.line 1) =
        (-1 : ℚ) • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      ¬ IsScalarSimple ℚ Canon.Models.GradedMatVec.both ∧
      Module.finrank ℚ (Canon.Models.GradedMatVec.both ⟶ Canon.Models.GradedMatVec.both) = 2 :=
  ⟨⟨by
      rintro _ ⟨d, rfl⟩
      exact Canon.Models.GradedMatVec.not_isZero_line d,
    by
      rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ hde
      exact Canon.Models.GradedMatVec.isEmpty_line_iso fun h => hde (congrArg _ h),
    Canon.Models.GradedMatVec.bijective_compSum_lines⟩,
    ⟨0, rfl⟩, ⟨1, rfl⟩,
    Canon.Models.GradedMatVec.isEmpty_line_iso Canon.Models.GradedMatVec.one_ne_zero'.symm,
    Canon.Models.GradedMatVec.leftDim_line_zero, Canon.Models.GradedMatVec.leftDim_line_one,
    Canon.Models.GradedMatVec.not_bijective_both, Canon.Models.GradedMatVec.finrank_end_both⟩

open scoped Classical in
theorem compSum_lines_both_id :
    compSum ℚ Canon.Models.GradedMatVec.lines Canon.Models.GradedMatVec.both
        Canon.Models.GradedMatVec.both
      (DirectSum.lof ℚ Canon.Models.GradedMatVec.lines
          (fun a : Canon.Models.GradedMatVec.lines =>
            TensorProduct ℚ (Canon.Models.GradedMatVec.both ⟶ a.1)
              (a.1 ⟶ Canon.Models.GradedMatVec.both))
          ⟨Canon.Models.GradedMatVec.line 0, 0, rfl⟩
          (Canon.Models.GradedMatVec.col (X := Canon.Models.GradedMatVec.both) (0 : ZMod 2) 0 ⊗ₜ
            Canon.Models.GradedMatVec.row (Y := Canon.Models.GradedMatVec.both) (0 : ZMod 2)) +
        DirectSum.lof ℚ Canon.Models.GradedMatVec.lines
          (fun a : Canon.Models.GradedMatVec.lines =>
            TensorProduct ℚ (Canon.Models.GradedMatVec.both ⟶ a.1)
              (a.1 ⟶ Canon.Models.GradedMatVec.both))
          ⟨Canon.Models.GradedMatVec.line 1, 1, rfl⟩
          (Canon.Models.GradedMatVec.col (X := Canon.Models.GradedMatVec.both) (1 : ZMod 2) 1 ⊗ₜ
            Canon.Models.GradedMatVec.row (Y := Canon.Models.GradedMatVec.both) (1 : ZMod 2))) =
      𝟙 Canon.Models.GradedMatVec.both := by
  simp only [compSum, map_add, DirectSum.toModule_lof]
  show Canon.Models.GradedMatVec.col (X := Canon.Models.GradedMatVec.both) (0 : ZMod 2) 0 ≫
      Canon.Models.GradedMatVec.row (Y := Canon.Models.GradedMatVec.both) (0 : ZMod 2) +
    Canon.Models.GradedMatVec.col (X := Canon.Models.GradedMatVec.both) (1 : ZMod 2) 1 ≫
      Canon.Models.GradedMatVec.row (Y := Canon.Models.GradedMatVec.both) (1 : ZMod 2) = _
  refine Canon.Models.GradedMatVec.hom_ext fun a b => ?_
  rw [Canon.Models.GradedMatVec.mat_add]
  erw [Canon.Models.GradedMatVec.mat_comp, Canon.Models.GradedMatVec.mat_comp]
  simp only [Canon.Models.GradedMatVec.mat_id, Fintype.sum_unique]
  erw [Canon.Models.GradedMatVec.mat_col, Canon.Models.GradedMatVec.mat_col,
    Canon.Models.GradedMatVec.mat_row, Canon.Models.GradedMatVec.mat_row]
  revert a b
  show ∀ a b : ZMod 2,
    (if a = 0 ∧ (0 : ZMod 2) = 0 then (1 : ℚ) else 0) * (if b = 0 then 1 else 0) +
      (if a = 1 ∧ (1 : ZMod 2) = 1 then (1 : ℚ) else 0) * (if b = 1 then 1 else 0) =
      if a = b then 1 else 0
  intro a b
  rcases Canon.Models.GradedMatVec.parity_cases a with rfl | rfl <;>
    rcases Canon.Models.GradedMatVec.parity_cases b with rfl | rfl <;>
    simp [Canon.Models.GradedMatVec.one_ne_zero'.symm]

end CategoryTheory.SemisimpleSphericalExample
