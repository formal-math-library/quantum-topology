/-
The zero kernel.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution

/-!
# Tensor products, transforms and convolutions with zero

Derived external and tensor products with a zero object vanish, so the zero kernel has the zero
transform and convolves with everything to zero.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isZero_fourierMukai_obj`,
  `AlgebraicGeometry.GradedRingDiagram.isZero_convolution_obj`.
-/

open CategoryTheory Limits ZeroObject

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

section Products

variable (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)

/-- The derived external product extends that of complexes. -/
private def externalIso :
    (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (derivedExternalProduct X Y) ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) _
    (Localization.lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q DerivedCategory.Q)

/-- The external total complex with a zero complex on the left is zero. -/
theorem isZero_externalTotal {K : CochainComplex X.Modules ℤ} (hK : IsZero K)
    (L : CochainComplex Y.Modules ℤ) : IsZero (((externalTotal X Y).obj K).obj L) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_)
  exact (((externalProduct X Y).map_isZero
    ((HomologicalComplex.eval _ _ p).map_isZero hK)).obj (L.X q)).eq_of_src _ _

/-- The external total complex with a zero complex on the right is zero. -/
theorem isZero_externalTotal_right (K : CochainComplex X.Modules ℤ)
    {L : CochainComplex Y.Modules ℤ} (hL : IsZero L) :
    IsZero (((externalTotal X Y).obj K).obj L) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_)
  exact (((externalProduct X Y).obj (K.X p)).map_isZero
    ((HomologicalComplex.eval _ _ q).map_isZero hL)).eq_of_src _ _

/-- The derived external product with zero on the left is zero. -/
theorem isZero_derivedExternalProduct {A : DerivedCategory X.Modules} (hA : IsZero A)
    (B : DerivedCategory Y.Modules) : IsZero (((derivedExternalProduct X Y).obj A).obj B) := by
  have : DerivedCategory.Q.EssSurj (C := CochainComplex Y.Modules ℤ) :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ _)
  obtain ⟨L, ⟨e⟩⟩ := this.mem_essImage B
  refine IsZero.of_iso ?_ (((derivedExternalProduct X Y).obj A).mapIso e).symm
  let K : CochainComplex X.Modules ℤ := 0
  have eA : A ≅ DerivedCategory.Q.obj K :=
    hA.iso (DerivedCategory.Q.map_isZero (isZero_zero _))
  refine IsZero.of_iso ?_ (((derivedExternalProduct X Y).mapIso eA).app _)
  exact IsZero.of_iso (DerivedCategory.Q.map_isZero (isZero_externalTotal X Y (isZero_zero _) L))
    (((externalIso X Y).app K).app L)

/-- The derived external product with zero on the right is zero. -/
theorem isZero_derivedExternalProduct_right (A : DerivedCategory X.Modules)
    {B : DerivedCategory Y.Modules} (hB : IsZero B) :
    IsZero (((derivedExternalProduct X Y).obj A).obj B) := by
  have : DerivedCategory.Q.EssSurj (C := CochainComplex X.Modules ℤ) :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ _)
  obtain ⟨K, ⟨e⟩⟩ := this.mem_essImage A
  refine IsZero.of_iso ?_ (((derivedExternalProduct X Y).mapIso e).app B).symm
  let L : CochainComplex Y.Modules ℤ := 0
  have eB : B ≅ DerivedCategory.Q.obj L :=
    hB.iso (DerivedCategory.Q.map_isZero (isZero_zero _))
  refine IsZero.of_iso ?_ (((derivedExternalProduct X Y).obj _).mapIso eB)
  exact IsZero.of_iso
    (DerivedCategory.Q.map_isZero (isZero_externalTotal_right X Y K (isZero_zero _)))
    (((externalIso X Y).app K).app L)

/-- The derived tensor product with zero on the left is zero. -/
theorem isZero_derivedTensor {A : DerivedCategory X.Modules} (hA : IsZero A)
    (B : DerivedCategory X.Modules) : IsZero (((derivedTensor X).obj A).obj B) :=
  (derivedPullback (Map.diagonal X)).map_isZero (isZero_derivedExternalProduct X X hA B)

/-- The derived tensor product with zero on the right is zero. -/
theorem isZero_derivedTensor_right (A : DerivedCategory X.Modules)
    {B : DerivedCategory X.Modules} (hB : IsZero B) :
    IsZero (((derivedTensor X).obj A).obj B) :=
  (derivedPullback (Map.diagonal X)).map_isZero (isZero_derivedExternalProduct_right X X A hB)

end Products

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- The transform of the zero kernel is zero. -/
theorem isZero_fourierMukai_obj (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
    (Y : GradedRingDiagram Q) {K : DerivedCategory (X.prod Y).Modules} (hK : IsZero K) :
    IsZero ((fourierMukai X Y).obj K) :=
  Functor.isZero _ fun _ =>
    (derivedPushforwardSnd X Y).map_isZero (isZero_derivedTensor_right _ _ hK)

/-- Convolution with a zero kernel is zero. -/
theorem isZero_convolution_obj (X : GradedRingDiagram P)
    (Y : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Z : GradedRingDiagram R)
    {K : DerivedCategory (Y.prod Z).Modules} (hK : IsZero K) :
    IsZero ((convolution X Y Z).obj K) :=
  Functor.isZero _ fun _ =>
    (derivedPushforwardSnd Y (X.prod Z)).map_isZero
      (isZero_derivedTensor_right _ _ ((derivedPullback (Map.proj₂₃ X Y Z)).map_isZero hK))

end AlgebraicGeometry.GradedRingDiagram

end
