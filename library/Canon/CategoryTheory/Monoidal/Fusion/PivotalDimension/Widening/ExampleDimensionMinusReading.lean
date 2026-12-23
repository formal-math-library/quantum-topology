import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension

universe v u

namespace CategoryTheory.K062Example

open MonoidalCategory

/-- Under the reading `d(X) := scalar(Tr_L(φ_{X*}))` the row's two conjuncts contradict each other,
in every category. -/
theorem not_minusReading_eq_two_and_dim_rightDual {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear ℚ C] [IsAbsolutelySimple ℚ (𝟙_ C)]
    [RightRigidCategory C] (φ : PivotalStructure C) (X : C) :
    ¬ (IsAbsolutelySimple.scalar ℚ (leftQuantumTrace (φ.iso Xᘁ).hom) = 2 ∧
      φ.dim Xᘁ = algebraMap ℚ (End (𝟙_ C)) 2⁻¹) := by
  rintro ⟨h1, h2⟩
  have hs := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℚ) (X := 𝟙_ C)
      (leftQuantumTrace (φ.iso Xᘁ).hom))
  change algebraMap ℚ (End (𝟙_ C))
    (IsAbsolutelySimple.scalar ℚ (leftQuantumTrace (φ.iso Xᘁ).hom)) = φ.dim Xᘁ at hs
  rw [h1, h2] at hs
  have : Nontrivial (End (𝟙_ C)) := by
    refine ⟨⟨𝟙 (𝟙_ C), 0, fun h => ?_⟩⟩
    exact Simple.not_isZero (𝟙_ C) ((Limits.IsZero.iff_id_eq_zero (𝟙_ C)).2 h)
  have h3 := (algebraMap ℚ (End (𝟙_ C))).injective hs
  norm_num at h3

end CategoryTheory.K062Example
