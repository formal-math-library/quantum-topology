import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.Lemmas.CategoryTheory.GradedMatVec
import Canon.Models.MatVec


namespace CategoryTheory.SimpleObjectExample

open MonoidalCategory PivotalCategory Limits
open scoped Canon.Models.GradedMatVec Canon.Models.MatVec

theorem isScalarSimpleOverUnit_oddLine :
    IsScalarSimpleOverUnit ℚ (Canon.Models.GradedMatVec.line 1) :=
  ⟨Canon.Models.GradedMatVec.bijective_line 0, Canon.Models.GradedMatVec.bijective_line 1⟩

theorem oddLine_not_degenerate :
    ¬ IsZero (Canon.Models.GradedMatVec.line 1) ∧
      IsEmpty (Canon.Models.GradedMatVec.line 1 ≅ 𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      leftDim (Canon.Models.GradedMatVec.line 1) =
        (-1 : ℚ) • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      leftDim (𝟙_ Canon.Models.GradedMatVec.Obj) =
        (1 : ℚ) • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      leftDim (Canon.Models.GradedMatVec.line 1) ≠ leftDim (𝟙_ Canon.Models.GradedMatVec.Obj) := by
  refine ⟨Canon.Models.GradedMatVec.not_isZero_line 1,
    Canon.Models.GradedMatVec.isEmpty_line_iso Canon.Models.GradedMatVec.one_ne_zero',
    Canon.Models.GradedMatVec.leftDim_line_one, Canon.Models.GradedMatVec.leftDim_line_zero, ?_⟩
  intro h
  rw [Canon.Models.GradedMatVec.leftDim_line_one,
    show leftDim (𝟙_ Canon.Models.GradedMatVec.Obj) = leftDim (Canon.Models.GradedMatVec.line 0)
      from rfl, Canon.Models.GradedMatVec.leftDim_line_zero] at h
  have h1 : (-1 : ℚ) = 1 := (Canon.Models.GradedMatVec.bijective_line 0).1 h
  norm_num at h1

theorem both_not_isScalarSimpleOverUnit :
    (Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj)) ∧
      Module.finrank ℚ (Canon.Models.GradedMatVec.both ⟶ Canon.Models.GradedMatVec.both) = 2 ∧
      ¬ IsScalarSimpleOverUnit ℚ Canon.Models.GradedMatVec.both :=
  ⟨Canon.Models.GradedMatVec.bijective_line 0, Canon.Models.GradedMatVec.finrank_end_both,
    fun h => Canon.Models.GradedMatVec.not_bijective_both h.2⟩

theorem isScalarSimpleOverUnit_unit_matVec :
    IsScalarSimpleOverUnit ℚ (𝟙_ Canon.Models.MatVec.Obj) :=
  haveI := Canon.Models.MatVec.isNondegenerateSpherical
  ⟨IsAdditiveSpherical.bijective_smul_id (C := Canon.Models.MatVec.Obj) (k := ℚ),
    IsAdditiveSpherical.bijective_smul_id (C := Canon.Models.MatVec.Obj) (k := ℚ)⟩

theorem plane_not_isScalarSimpleOverUnit :
    (Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ Canon.Models.MatVec.Obj)) ∧
      Module.finrank ℚ (Canon.Models.MatVec.plane ⟶ Canon.Models.MatVec.plane) = 4 ∧
      ¬ IsScalarSimpleOverUnit ℚ Canon.Models.MatVec.plane :=
  haveI := Canon.Models.MatVec.isNondegenerateSpherical
  ⟨IsAdditiveSpherical.bijective_smul_id (C := Canon.Models.MatVec.Obj) (k := ℚ),
    Canon.Models.MatVec.finrank_end_plane,
    fun h => Canon.Models.MatVec.not_bijective_plane h.2⟩

end CategoryTheory.SimpleObjectExample
