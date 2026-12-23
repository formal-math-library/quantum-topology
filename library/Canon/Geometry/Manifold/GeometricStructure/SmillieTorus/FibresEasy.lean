import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Prelude

namespace SmillieAffine

open Set

variable {v : Fin 4 → ℂ}

/-- The four vertices are one point of the torus when `v 3 ≠ v 0`. -/
theorem proj_vertex_eq (h₃ : v 3 ≠ v 0) (i : Fin 4) :
    proj v ⟨v i, vertex_mem_region i⟩ = proj v ⟨v 0, vertex_mem_region 0⟩ := by
  have a : proj v ⟨v 0, vertex_mem_region 0⟩ = proj v ⟨v 3, vertex_mem_region 3⟩ :=
    Quot.sound (Or.inl ⟨left_mem_segment ℝ _ _, (σ₁_v0 (v := v)).symm⟩)
  have b : proj v ⟨v 0, vertex_mem_region 0⟩ = proj v ⟨v 1, vertex_mem_region 1⟩ :=
    Quot.sound (Or.inr ⟨left_mem_segment ℝ _ _, (σ₂_v0 (v := v)).symm⟩)
  have c := proj_v0_eq_v2 h₃
  fin_cases i
  · rfl
  · exact b.symm
  · exact c.symm
  · exact a.symm

/-- The easy direction of (G6): the pairs it names are one point of the torus. -/
theorem fibres_mpr (h₃ : v 3 ≠ v 0) {z w : quadrilateralRegion v}
    (h : z = w ∨ ((z : ℂ) ∈ range v ∧ (w : ℂ) ∈ range v) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (w : ℂ) = σ₁ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (z : ℂ) = σ₁ v w) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (w : ℂ) = σ₂ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (z : ℂ) = σ₂ v w)) :
    proj v z = proj v w := by
  rcases h with rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨hs, hw⟩ | ⟨hs, hw⟩ | ⟨hs, hw⟩ | ⟨hs, hw⟩
  · rfl
  · have ez : z = ⟨v i, vertex_mem_region i⟩ := Subtype.ext hi.symm
    have ew : w = ⟨v j, vertex_mem_region j⟩ := Subtype.ext hj.symm
    rw [ez, ew, proj_vertex_eq h₃ i, proj_vertex_eq h₃ j]
  · exact Quot.sound (Or.inl ⟨hs, hw⟩)
  · symm; exact Quot.sound (Or.inl ⟨hs, hw⟩)
  · exact Quot.sound (Or.inr ⟨hs, hw⟩)
  · symm; exact Quot.sound (Or.inr ⟨hs, hw⟩)

/-- (G6) reduces to its hard direction: no pair of points is one point of the torus beyond
those it names. -/
theorem fibres_of_mp (h₃ : v 3 ≠ v 0)
    (hmp : ∀ z w : quadrilateralRegion v, proj v z = proj v w →
      z = w ∨ ((z : ℂ) ∈ range v ∧ (w : ℂ) ∈ range v) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (w : ℂ) = σ₁ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (z : ℂ) = σ₁ v w) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (w : ℂ) = σ₂ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (z : ℂ) = σ₂ v w)) :
    Fibres v :=
  fun z w => ⟨hmp z w, fibres_mpr h₃⟩

end SmillieAffine
