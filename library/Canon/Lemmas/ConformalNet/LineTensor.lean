/-
Tensor products with the line.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.TwistedTwoPoint
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert

/-!
# Tensor products with the line

A defect is its tensor product with the identity defect of the trivial net, and `v ↦ v ⊗ 1`
carries a representation to its tensor product with the scalars.

## Main definitions

* `ConformalNet.LineTensor.defectUnitRight`, `ConformalNet.LineTensor.twoPointUnitLeft`: defects
  tensored with the identity defect of the trivial net.
* `ConformalNet.LineTensor.lineIso`, `ConformalNet.LineTensor.lineIso'`: `v ↦ v ⊗ 1` and
  `v ↦ 1 ⊗ v`.
-/

noncomputable section

namespace ConformalNet.LineTensor

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.ScalarBimodule TensorUnit

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar nontrivial_scalarAlgebra

variable {A B : Net}

/-- A defect is its tensor product with the identity defect of the trivial net. -/
def defectUnitRight (D : BicolouredNet A B) :
    BicolouredNet.TensorProduct (unitRight A) (unitRight B) D line D where
  iso I := leftFactorHom (D.alg I).alg scalarAlgebra.alg
  bijective I := ⟨injective_leftFactorHom, surjective_leftFactorHom isScalar_scalarAlgebra⟩
  map_left f z x h := by
    rw [show z = x from injective_leftFactorHom h]
    rfl
  map_right f z y h :=
    leftFactor_map_eq (D.map_oriented f).map_one (line.map_oriented f).map_one h
  white_left g z x h := by
    rw [show z = x from injective_leftFactorHom h]
    rfl
  white_right g z y h :=
    leftFactor_map_eq (D.white_oriented g).map_one (line.white_oriented g).map_one h
  black_left g z x h := by
    rw [show z = x from injective_leftFactorHom h]
    rfl
  black_right g z y h :=
    leftFactor_map_eq (D.black_oriented g).map_one (line.black_oriented g).map_one h

/-- Unital maps respect the agreement of the two factors of a product with scalars on the left. -/
theorem rightFactor_map_eq {M M' : VonNeumannAlgCat.{0}} {φ : M.Elements →ₗ[ℂ] M'.Elements}
    {ψ : scalarAlgebra.Elements →ₗ[ℂ] scalarAlgebra.Elements} (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {z : M.Elements} {y : scalarAlgebra.Elements}
    (h : rightFactor scalarAlgebra.alg z = leftFactor M.alg y) :
    rightFactor scalarAlgebra.alg (φ z) = leftFactor M'.alg (ψ y) := by
  obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_rightFactor h
  rw [map_smul, hφ, map_smul, hψ]
  exact (leftFactor_smul_one c).symm

/-- `ℂ²` tensored from the left with the identity defect of the trivial net. -/
def twoPointUnitLeft :
    BicolouredNet.TensorProduct (unitLeft Net.trivial) (unitLeft Net.trivial) line twoPoint
      twoPoint where
  iso _ := rightFactorHom scalarAlgebra.alg Exchange.alg.alg
  bijective _ := ⟨injective_rightFactorHom, surjective_rightFactorHom isScalar_scalarAlgebra⟩
  map_left f z x h :=
    rightFactor_map_eq (twoPoint.map_oriented f).map_one (line.map_oriented f).map_one h
  map_right f z y h := by
    rw [show z = y from injective_rightFactorHom h]
    rfl
  white_left g z x h :=
    rightFactor_map_eq (twoPoint.white_oriented g).map_one (line.white_oriented g).map_one h
  white_right g z y h := by
    rw [show z = y from injective_rightFactorHom h]
    rfl
  black_left g z x h :=
    rightFactor_map_eq (twoPoint.black_oriented g).map_one (line.black_oriented g).map_one h
  black_right g z y h := by
    rw [show z = y from injective_rightFactorHom h]
    rfl

/-- An isometry from a complete space with all pure tensors in its range is onto. -/
theorem surjective_of_pure {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (T : E →ₗᵢ[ℂ] HilbertTensor X Y)
    (h : ∀ x y, tensorVector x y ∈ Set.range T) : Function.Surjective T := fun z => by
  have hc : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
  have hle : (Submodule.span ℂ (Set.range fun p : X × Y => tensorVector p.1 p.2) : Set _) ⊆
      Set.range T := fun w hw => by
    refine (Submodule.span_le (p := LinearMap.range T.toLinearMap)).2 ?_ hw
    rintro _ ⟨p, rfl⟩
    exact h p.1 p.2
  exact (hc.closure_subset_iff.2 hle) (dense_span z)

/-- The map `v ↦ v ⊗ 1`. -/
def lineIso (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    E ≃ₗᵢ[ℂ] HilbertTensor E ℂ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun v => tensorVector v (1 : ℂ)
      map_add' := fun v w => add_tensorVector v w 1
      map_smul' := fun c v => smul_tensorVector c v 1
      norm_map' := fun v => by simp }
    (surjective_of_pure _ fun x c => ⟨c • x, by
      show tensorVector (c • x) (1 : ℂ) = tensorVector x c
      rw [smul_tensorVector, ← tensorVector_smul, smul_eq_mul, mul_one]⟩)

/-- The map `v ↦ 1 ⊗ v`. -/
def lineIso' (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    E ≃ₗᵢ[ℂ] HilbertTensor ℂ E :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun v => tensorVector (1 : ℂ) v
      map_add' := fun v w => tensorVector_add 1 v w
      map_smul' := fun c v => tensorVector_smul c 1 v
      norm_map' := fun v => by simp }
    (surjective_of_pure _ fun c x => ⟨c • x, by
      show tensorVector (1 : ℂ) (c • x) = tensorVector c x
      rw [tensorVector_smul, ← smul_tensorVector, smul_eq_mul, mul_one]⟩)

/-- A representation and a scalar that agree in a product with scalars act alike. -/
theorem lineIso_rep {M : VonNeumannAlgCat.{0}} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
    {z : M.Elements} (v : X) :
    (∀ x, leftFactorHom M.alg scalarAlgebra.alg z = leftFactor _ x →
        lineIso X (π z v) = leftAmp (π x) (lineIso X v)) ∧
      ∀ y, leftFactorHom M.alg scalarAlgebra.alg z = rightFactor _ y →
        lineIso X (π z v) = rightAmp (act ℂ y) (lineIso X v) := by
  refine ⟨fun x h => ?_, fun y h => ?_⟩
  · rw [← show z = x from injective_leftFactorHom h]
    exact (leftAmp_tensorVector _ _ _).symm
  · obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_leftFactor h
    have e₁ : π (c • 1) = c • 1 := by rw [map_smul, map_one]
    have e₂ : act ℂ (c • 1 : scalarAlgebra.Elements) = c • (1 : ℂ →L[ℂ] ℂ) := by
      show (act ℂ) (c • 1) = _
      rw [map_smul (act ℂ), map_one (act ℂ)]
    show tensorVector (π (c • 1) v) (1 : ℂ) =
      rightAmp (act ℂ (c • 1 : scalarAlgebra.Elements)) (tensorVector v (1 : ℂ))
    rw [rightAmp_tensorVector, e₁, e₂]
    exact (smul_tensorVector c v (1 : ℂ)).trans (tensorVector_smul c v (1 : ℂ)).symm

/-- A representation and a scalar that agree in a product with scalars on the left act alike. -/
theorem lineIso'_rep {M : VonNeumannAlgCat.{0}} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
    {z : M.Elements} (v : X) :
    (∀ x, rightFactorHom scalarAlgebra.alg M.alg z = leftFactor _ x →
        lineIso' X (π z v) = leftAmp (act ℂ x) (lineIso' X v)) ∧
      ∀ y, rightFactorHom scalarAlgebra.alg M.alg z = rightFactor _ y →
        lineIso' X (π z v) = rightAmp (π y) (lineIso' X v) := by
  refine ⟨fun x h => ?_, fun y h => ?_⟩
  · obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_rightFactor h
    have e₁ : π (c • 1) = c • 1 := by rw [map_smul, map_one]
    have e₂ : act ℂ (c • 1 : scalarAlgebra.Elements) = c • (1 : ℂ →L[ℂ] ℂ) := by
      show (act ℂ) (c • 1) = _
      rw [map_smul (act ℂ), map_one (act ℂ)]
    show tensorVector (1 : ℂ) (π (c • 1) v) =
      leftAmp (act ℂ (c • 1 : scalarAlgebra.Elements)) (tensorVector (1 : ℂ) v)
    rw [leftAmp_tensorVector, e₁, e₂]
    exact (tensorVector_smul c (1 : ℂ) v).trans (smul_tensorVector c (1 : ℂ) v).symm
  · rw [← show z = y from injective_rightFactorHom h]
    exact (rightAmp_tensorVector _ _ _).symm

end ConformalNet.LineTensor
