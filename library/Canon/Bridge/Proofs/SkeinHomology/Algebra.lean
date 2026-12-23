/-
The disk algebra of the free cocompletion of a small linear braided category with a twist.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Coherence
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesCells
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesSelections
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardReadings
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Algebra
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.DayLabels
import Canon.Bridge.Proofs.SkeinHomology.DayCompact
import Canon.Bridge.Proofs.SkeinHomology.LFPAlgebraRange

/-!
# The disk algebra of linear presheaves

The linear presheaves on a small linear braided category with a twist, with a Day convolution
extension of its structure, are a balanced braided category with cocontinuous tensor product.
The values of the cocone of the half plane make it a disk algebra, which takes its values in
locally finitely presentable categories since the unit and the products of finitely presentable
presheaves are finitely presentable.

## Main results

* `CategoryTheory.Linear.IsDayConvolutionExtension.isCocontinuousMultilinear_tensor`.
* `CategoryTheory.Linear.IsDayConvolutionExtension.exists_diskAlgebra`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open Canon FactorizationHomology FactorizationHomology.Bridge PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace CategoryTheory.Linear.IsDayConvolutionExtension

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [MonoidalCategory (LeftModule k A)] [BraidedCategory (LeftModule k A)]
  (h : IsDayConvolutionExtension k A)

include h

/-- The tensor product is additive in each variable. -/
theorem monoidalPreadditive : MonoidalPreadditive (LeftModule k A) where
  whiskerLeft_zero {X Y Z} :=
    have := (h.isCocontinuousLinear_tensorLeft X).additive
    (tensorLeft X).map_zero Y Z
  zero_whiskerRight {X Y Z} :=
    have := (h.isCocontinuousLinear_tensorRight X).additive
    (tensorRight X).map_zero Y Z
  whiskerLeft_add {X _ _} _ _ :=
    have := (h.isCocontinuousLinear_tensorLeft X).additive
    (tensorLeft X).map_add
  add_whiskerRight {X _ _} _ _ :=
    have := (h.isCocontinuousLinear_tensorRight X).additive
    (tensorRight X).map_add

/-- The tensor product is linear in each variable. -/
theorem monoidalLinear :
    haveI := h.monoidalPreadditive
    MonoidalLinear k (LeftModule k A) :=
  haveI := h.monoidalPreadditive
  { whiskerLeft_smul := fun X _ _ r f =>
      (h.isCocontinuousLinear_tensorLeft X).linear.map_smul f r
    smul_whiskerRight := fun r _ _ f X =>
      (h.isCocontinuousLinear_tensorRight X).linear.map_smul f r }

variable [IsLocallyPresentable.{w} (LeftModule k A)]

/-- The tensor product is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_tensor :
    IsCocontinuousMultilinear k
      (uncurry₂ (A := (⟨LeftModule k A⟩ : CategoryTheory.Pr.{w, w, w + 1} k))
        (B := ⟨LeftModule k A⟩) (D := ⟨LeftModule k A⟩) (curriedTensor (LeftModule k A))) :=
  isCocontinuousMultilinear_uncurry₂ _
    (fun b => ⟨(h.isCocontinuousLinear_tensorRight b).additive,
      (h.isCocontinuousLinear_tensorRight b).linear,
      (h.isCocontinuousLinear_tensorRight b).preservesColimits⟩)
    fun a => ⟨(h.isCocontinuousLinear_tensorLeft a).additive,
      (h.isCocontinuousLinear_tensorLeft a).linear,
      (h.isCocontinuousLinear_tensorLeft a).preservesColimits⟩

end CategoryTheory.Linear.IsDayConvolutionExtension

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

/-- A balanced braided category with cocontinuous linear tensor product has a disk algebra. -/
theorem exists_isDiskAlgebraOf_balanced {B : CategoryTheory.Pr.{w, w, w + 1} k}
    [MonoidalCategory B.carrier] [BraidedCategory B.carrier] [BalancedBraided B.carrier]
    [MonoidalPreadditive B.carrier] [MonoidalLinear k B.carrier]
    [∀ X : B.carrier, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
    {θ : 𝟭 B.carrier ≅ 𝟭 B.carrier} (hθ : TensorCat.IsTwist θ)
    (hB : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor B.carrier)))
    (hθ' : ∀ X : B.carrier, θ.app X = BalancedBraided.twist X) :
    ∃ Φ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k, IsDiskAlgebraOf Φ B θ := by
  let V := HalfPlane.valComparison (HalfPlane.cocone (A := B.carrier) k)
    (HalfPlane.coconeOneDiscIso k HalfPlane.whole)
  exact V.planesPseudo.exists_isDiskAlgebraOf
    (HalfPlane.ValComparison.hasSelections_planesPseudo V) (V.standardReadings hB hθ') hθ

end FactorizationHomology.Bridge

namespace CategoryTheory.Linear.IsDayConvolutionExtension

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  {θ : 𝟭 A ≅ 𝟭 A} [MonoidalCategory (LeftModule k A)] [BraidedCategory (LeftModule k A)]
  {ϑ : 𝟭 (LeftModule k A) ≅ 𝟭 (LeftModule k A)} (h : IsDayConvolutionExtension k A)
  [IsLocallyPresentable.{w} (LeftModule k A)]

include h

/-- **The disk algebra of the linear presheaves in locally finitely presentable categories.** -/
theorem exists_diskAlgebra (hθ : TensorCat.IsTwist θ)
    (hϑ : ∀ (F : LeftModule k A) (X : A),
      (ϑ.hom.app F).hom.app (op X) = F.obj.map (θ.hom.app X).op) :
    ∃ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ (LFPOp.{w} k : SSet.{w + 2}),
      IsDiskAlgebra false false ((LFPOp k).ι ≫ PrOp.proj k) 𝔸 ∧
        IsDiskAlgebraOf (𝔸 ≫ (LFPOp k).ι) ⟨LeftModule k A⟩ ϑ := by
  let : BalancedBraided (LeftModule k A) := HalfPlane.balancedOfTwist ϑ (h.isTwist hθ hϑ)
  have := h.monoidalPreadditive
  have := h.monoidalLinear
  have := fun X : LeftModule k A => (h.isCocontinuousLinear_tensorLeft X).preservesColimits
  obtain ⟨Φ, hΦ⟩ := exists_isDiskAlgebraOf_balanced
    (B := (⟨LeftModule k A⟩ : CategoryTheory.Pr.{w, w, w + 1} k)) (h.isTwist hθ hϑ)
    h.isCocontinuousMultilinear_tensor fun _ => rfl
  obtain ⟨𝔸, he, h𝔸⟩ := exists_LFPOp_of_isDiskAlgebraOf hΦ
    (isLocallyFinitelyPresentable_leftModule k A) h.isFinitelyPresentable_tensorUnit
    h.isFinitelyPresentable_tensor
  exact ⟨𝔸, h𝔸, he ▸ hΦ⟩

end CategoryTheory.Linear.IsDayConvolutionExtension

end
