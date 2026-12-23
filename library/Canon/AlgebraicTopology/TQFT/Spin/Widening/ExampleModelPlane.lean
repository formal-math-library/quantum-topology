import Canon.AlgebraicTopology.TQFT.Spin

open Bundle
open scoped Manifold TensorProduct

noncomputable section

namespace SpinSanity

/-- Model: the spin^c structure on the Riemann surface `ℂ` with `L₁` the trivial line bundle
`ℂ × ℂ`, `L₂ = Tℂ` the tangent bundle, and the pairing `L₁ ⊗ Tℂ ≅ Tℂ`, `a ⊗ v ↦ a • v`.
Catalogue: qt-def-spin-c-structure. -/
def aModelPlane : SpinCStructure (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)) where
  pairing x := LinearMap.lsmul ℂ (TangentSpace 𝓘(ℂ) x)
  bijective x := by
    have h : TensorProduct.lift (LinearMap.lsmul ℂ (TangentSpace 𝓘(ℂ) x)) =
        (TensorProduct.lid ℂ (TangentSpace 𝓘(ℂ) x)).toLinearMap :=
      TensorProduct.ext' fun a v => by
        rw [TensorProduct.lift.tmul, LinearMap.lsmul_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul]
    exact h ▸ (TensorProduct.lid ℂ (TangentSpace 𝓘(ℂ) x)).bijective
  holomorphic U σ₁ σ₂ h₁ h₂ x hx := by
    have a₁ := (contMDiffWithinAt_totalSpace.mp (h₁ x hx)).2
    have a₂ := (contMDiffWithinAt_totalSpace.mp (h₂ x hx)).2
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      at a₁
    simp only [trivializationAt_model_space_apply] at a₂
    refine contMDiffWithinAt_totalSpace.mpr ⟨contMDiffWithinAt_id, ?_⟩
    simp only [trivializationAt_model_space_apply, LinearMap.lsmul_apply]
    rw [contMDiffWithinAt_iff_contDiffWithinAt] at a₁
    have a₂' : ContDiffWithinAt ℂ 1 (fun y : ℂ ↦ (show ℂ from σ₂ y)) U x :=
      contMDiffWithinAt_iff_contDiffWithinAt.mp a₂
    change ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun y : ℂ ↦ (show ℂ from σ₁ y) * (show ℂ from σ₂ y)) U x
    exact contMDiffWithinAt_iff_contDiffWithinAt.mpr (a₁.mul a₂')

/-- Model: the same structure as a `SpinCStructureOn` the model `𝓘(ℂ)` (no boundary): `L₁`
trivial, `L₂ = Tℂ`, pairing `a ⊗ v ↦ a • v`.
Catalogue: qt-def-spin-c-structure. -/
def aModelPlaneOn :
    SpinCStructureOn 𝓘(ℂ) (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)) where
  pairing := aModelPlane.pairing
  bijective := aModelPlane.bijective
  holomorphic := aModelPlane.holomorphic

end SpinSanity

/-- On the Riemann surface `ℂ` there is a spin^c structure with `L₁` the trivial line bundle and
`L₂ = Tℂ` the tangent bundle whose pairing is `a ⊗ v ↦ a • v` at every point.
Catalogue: qt-def-spin-c-structure. -/
theorem SpinCStructure.exists_plane_tangent_smul :
    ∃ s : SpinCStructure (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ (x : ℂ) (a : ℂ) (v : TangentSpace 𝓘(ℂ) x), s.pairing x a v = a • v :=
  ⟨SpinSanity.aModelPlane, fun _ _ _ ↦ rfl⟩

/-- At the boundaryless model `I = 𝓘(ℂ)` on `Σ = ℂ` there is a spin^c structure with `L₁` the
trivial
line bundle and `L₂ = Tℂ` the tangent bundle whose pairing is `a ⊗ v ↦ a • v` at every point.
Catalogue: qt-def-spin-c-structure. -/
theorem SpinCStructureOn.exists_plane_tangent_smul :
    ∃ s : SpinCStructureOn 𝓘(ℂ) (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ (x : ℂ) (a : ℂ) (v : TangentSpace 𝓘(ℂ) x), s.pairing x a v = a • v :=
  ⟨SpinSanity.aModelPlaneOn, fun _ _ _ ↦ rfl⟩

end
