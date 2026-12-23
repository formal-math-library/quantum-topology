import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Tensor
import Canon.Lemmas.FurtherNotions.ModuleUnit.ExteriorProduct

/-!
# The exterior product of quasi-coherent sheaves

The exterior product for the projections `p` and `q` of a product of prestacks is the functor
`(F, G) ↦ p^* F ⊗ q^* G`, and it exists and is unique as a bilinear functor.

## Main results

* `DerivedGeometry.Prestack.IsExteriorProduct.areNaturallyEquivalent_tensor`: its values.
* `DerivedGeometry.Prestack.IsProduct.exists_forall_isExteriorProduct_iff`: it exists, and the
  others are the bilinear functors naturally equivalent to it.
-/

universe u

open CategoryTheory InfinityCat
open MonoidalCategory CartesianMonoidalCategory FurtherNotions

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}

/-- **The exterior product sends sheaves `F` and `G` to `p^* F ⊗ q^* G`.** -/
theorem IsExteriorProduct.areNaturallyEquivalent_tensor {P : sheafPairs X Y ⟶ sheafModule Z}
    (hP : IsExteriorProduct p q P)
    {T : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ QCoh Z}
    (hT : (sheafTensor Z).IsTensorProduct T) :
    AreNaturallyEquivalent
      (fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.2.comp_toBase (NMarked.pt 0) ≫
        functorModuleFamily (qcohProj Z) (pullback (toPoint Z)) 0)
      (lift (fstFamily _ _ _ _ 0 ≫ underlyingPullback p)
        (sndFamily _ _ _ _ 0 ≫ underlyingPullback q) ≫ T) :=
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  hP.2.areNaturallyEquivalent_tensor (isSymmetricMonoidal_qcohProj hq Z)
    (isSymMonFunctor_pullback hq p) (isSymMonFunctor_pullback hq q) hT

/-- **The exterior product exists and is unique**: for the projections `p` and `q` of a product
there is one, and the others are the functors naturally equivalent to it, over the sheaves on the
point that act. -/
theorem IsProduct.exists_forall_isExteriorProduct_iff (h : IsProduct p q) :
    ∃ (P : sheafPairs X Y ⟶ sheafModule Z) (hP : IsExteriorProduct p q P),
      ∀ P' : sheafPairs X Y ⟶ sheafModule Z, IsExteriorProduct p q P' ↔
        AreNaturallyEquivalentOver hP.2.isCommutativeModule_functorModule.toAlgebraOver P P' := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hu {W : Prestack k} (f : Z ⟶ W) : pullback (toPoint W) ≫ pullback f = pullback (toPoint Z) :=
    (pullback_comp f (toPoint W)).symm.trans (congrArg pullback
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj f))))
  obtain ⟨P, hP⟩ := exists_isExternalTensorProduct (isSymmetricMonoidal_qcohProj hq (point k))
    (isSymmetricMonoidal_qcohProj hq X) (isSymmetricMonoidal_qcohProj hq Y)
    (isSymmetricMonoidal_qcohProj hq Z) (isSymMonFunctor_pullback hq (toPoint X))
    (isSymMonFunctor_pullback hq (toPoint Y)) (isSymMonFunctor_pullback hq p)
    (isSymMonFunctor_pullback hq q) (hu p) (hu q)
  exact ⟨P, ⟨h, hP⟩, fun P' => ⟨fun hP' => hP.areNaturallyEquivalentOver hP'.2,
    fun h' => ⟨h, hP.of_areNaturallyEquivalentOver h'⟩⟩⟩

end DerivedGeometry.Prestack
