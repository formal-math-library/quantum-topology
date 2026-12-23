import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDirectImage

/-!
# The inverse image along a smooth morphism is left adjoint to the direct image

For `f : X ⟶ Y` smooth of relative dimension `d` between smooth schemes, the derived inverse image
shifted by `-d` is left adjoint to the direct image on objects bounded above: the transfer bimodule
is flat from the right, so the inverse image is the exact tensor product, whose adjoint is `RHom`
out of the transfer bimodule, and this, shifted by `d`, is the direct image.

## Main results

* `SixOperations.nonempty_inverseImage_adjunction_directImage`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory

namespace ClassicalLanglands.SixOperations

open SheafRightQuotient

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- If `RHom(D_{X→Y}, -)[d]` is the direct image on objects bounded above, then `Lf^*[-d]` is left
adjoint to `f_*` on classes of such objects that they map into each other. -/
theorem nonempty_inverseImage_adjunction_of_iso
    [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]
    (e : (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        kInjectiveDerived (transferBimodule f).sheafHom ⋙ shiftFunctor _ (d : ℤ) ≅
      (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        directImage f)
    {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))}
    {Q : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))}
    (hP : P ≤ TStructure.t.minus) (hQ : Q ≤ TStructure.t.minus)
    (hL : ∀ N : P.FullSubcategory,
      Q ((P.ι ⋙ derivedInverseImage f ⋙ shiftFunctor _ (-(d : ℤ))).obj N))
    (hR : ∀ M : Q.FullSubcategory, P ((Q.ι ⋙ directImage f).obj M)) :
    Nonempty (Q.lift (P.ι ⋙ derivedInverseImage f ⋙ shiftFunctor _ (-(d : ℤ))) hL ⊣
      P.lift (Q.ι ⋙ directImage f) hR) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let adj₀ : (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory ⊣
      kInjectiveDerived (transferBimodule f).sheafHom :=
    RelativeBimodule.derivedSheafTensorAdjunction
  let adj := ((adj₀.comp (shiftEquiv' _ (-(d : ℤ)) (d : ℤ) (neg_add_cancel _)).toAdjunction
    ).ofNatIsoRight ((kInjectiveDerived (transferBimodule f).sheafHom).commShiftIso (d : ℤ)))
  refine ⟨adj.restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι ?_ ?_⟩
  · exact Functor.isoWhiskerRight (ObjectProperty.ιOfLECompιIso hP).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (hflat.derivedTensorIsoOfFlat (constantsHom Y)).symm _ ≪≫ Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.ιOfLECompιIso hP) _ ≪≫
      (ObjectProperty.liftCompιIso _ _ hL).symm
  · exact Functor.isoWhiskerRight (ObjectProperty.ιOfLECompιIso hQ).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.ιOfLECompιIso hQ) _ ≪≫
      (ObjectProperty.liftCompιIso _ _ hR).symm

/-- **`Lf^*[-d]` is left adjoint to `f_*`** on classes of objects bounded above that they map
into each other. -/
theorem nonempty_inverseImage_adjunction_directImage [IsAlgClosed k]
    {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))}
    {Q : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))}
    (hP : P ≤ TStructure.t.minus) (hQ : Q ≤ TStructure.t.minus)
    (hL : ∀ N : P.FullSubcategory,
      Q ((P.ι ⋙ derivedInverseImage f ⋙ shiftFunctor _ (-(d : ℤ))).obj N))
    (hR : ∀ M : Q.FullSubcategory, P ((Q.ι ⋙ directImage f).obj M)) :
    Nonempty (Q.lift (P.ι ⋙ derivedInverseImage f ⋙ shiftFunctor _ (-(d : ℤ))) hL ⊣
      P.lift (Q.ι ⋙ directImage f) hR) := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  obtain ⟨e⟩ := nonempty_minus_derivedSheafHom_iso_directImage f d
  exact nonempty_inverseImage_adjunction_of_iso f d e hP hQ hL hR

end ClassicalLanglands.SixOperations

end
