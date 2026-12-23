import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Products of affine schemes

The fibre product over the point of the spectra of two algebras, one of them flat, is the spectrum
of their tensor product.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_fibreProduct_toPoint`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The tensor product of two algebras is their pushout over the ground ring. -/
theorem isPushout_tensor (A C : CommAlgCat.{u} k) :
    IsPushout (CommAlgCat.isInitialSelf.to A) (CommAlgCat.isInitialSelf.to C)
      (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft : A ⟶ CommAlgCat.of k (A ⊗[k] C))
      (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) :=
  (IsPushout.of_isColimit_binaryCofan_of_isInitial (CommAlgCat.binaryCofanIsColimit A C)
    CommAlgCat.isInitialSelf).flip

/-- **The product of two affine schemes is the spectrum of the tensor product**, if one of the
algebras is flat. -/
theorem exists_isStronglyInitial_fibreProduct_toPoint [Algebra ℚ k] {X U : Prestack k}
    {A C : CommAlgCat.{u} k} (hA : Module.Flat k A) {x : X.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hxA : X.proj.app _ x = discreteVertex A) {w : U.points _⦋0⦌} (hw : IsStronglyInitial w)
    (hwC : U.proj.app _ w = discreteVertex C) :
    ∃ z : (fibreProduct (toPoint X) (toPoint U)).points _⦋0⦌, IsStronglyInitial z ∧
      (fibreProduct (toPoint X) (toPoint U)).proj.app _ z =
        discreteVertex (CommAlgCat.of k (A ⊗[k] C)) := by
  have sq := fibreProduct.isPullback_of_discrete isDiscreteLeftFibration_point (toPoint X)
    (toPoint U)
  obtain ⟨⟨z, hz, hzD, -⟩, -⟩ := exists_isStronglyInitial_pullback_ofAlgebra
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (p := 𝟙 (animatedAlgebras k)) (MorphismProperty.id_mem leftHornInclusions.rlp _)
    (g := X.proj) (h := U.proj) X.2 U.2 (isStronglyInitial_ofAlgebraFunctor_ground k) hx hw
    (isPushout_tensor A C) (RingHom.flat_algebraMap_iff.2 hA)
    ((ofAlgebraEdge k (CommAlgCat.isInitialSelf.to A)).ofEq
      (congrArg _ (ComposableArrows.ext₀ rfl)) hxA.symm) rfl
    ((ofAlgebraEdge k (CommAlgCat.isInitialSelf.to C)).ofEq
      (congrArg _ (ComposableArrows.ext₀ rfl)) hwC.symm) rfl
  have : IsIso sq.isoPullback.inv := Iso.isIso_inv _
  refine ⟨sq.isoPullback.inv.app _ z,
    (isStronglyInitial_app_iff_of_isIso sq.isoPullback.inv z).2 hz, ?_⟩
  have h : sq.isoPullback.inv ≫ (fibreProduct (toPoint X) (toPoint U)).proj =
      pullback.fst _ _ ≫ X.proj := by
    rw [← Hom.points_proj (fibreProduct.fst (toPoint X) (toPoint U)), sq.isoPullback_inv_fst_assoc]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) z).trans hzD

end DerivedGeometry.Prestack

end
