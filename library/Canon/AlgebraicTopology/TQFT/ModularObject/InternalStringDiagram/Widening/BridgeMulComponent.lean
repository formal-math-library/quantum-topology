import Canon.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram

namespace FusionBasisBridge

open CategoryTheory MonoidalCategory HasLeftDual TensorProduct

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- On the printed carrier: the canonical isomorphism
`ᘁ(L_i ⊗ L_j) ≅ ᘁL_j ⊗ ᘁL_i` maps the `(i, j; l)` component of the multiplication to
`Σ_r e^r ⊗ ᘁê^r`. Here `ᘁê^r : ᘁL_j ⊗ ᘁL_i ⟶ ᘁL_l` is the left adjoint mate of `ê^r` for the
pairing of `ᘁL_j ⊗ ᘁL_i` with `L_i ⊗ L_j` built from the pairings of the factors.
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
theorem mulComponent_printedCarrier (B : FusionBasisData k C) (i j l : B.ι) :
    TensorProduct.congr (LinearEquiv.refl k _)
        (Linear.homCongr k (leftDualTensorIso (B.L i) (B.L j)) (Iso.refl _))
        (B.mulComponent i j l) =
      ∑ r, B.e i j l r ⊗ₜ @leftAdjointMate C _ _ _ _ _
        ⟨leftDual (B.L j) ⊗ leftDual (B.L i)⟩ (B.eHat i j l r) := by
  simp only [FusionBasisData.mulComponent, map_sum, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
  refine Finset.sum_congr rfl fun r _ => congrArg (B.e i j l r ⊗ₜ[k] ·) ?_
  have h := @comp_leftAdjointMate C _ _ _ _ _ _ _
    ⟨leftDual (B.L j) ⊗ leftDual (B.L i)⟩ (B.eHat i j l r) (𝟙 _)
  rw [Category.comp_id] at h
  exact h.symm

end FusionBasisBridge
