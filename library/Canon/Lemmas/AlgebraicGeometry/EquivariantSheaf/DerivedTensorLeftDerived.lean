/-
The derived tensor product is a left derived functor.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DiagonalResolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorTotal
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedBifunctor

/-!
# The derived tensor product is a left derived functor

The derived tensor product, the derived pullback of the external product along the diagonal, is
the left derived functor of the tensor product over the functions on each open, in both variables
together and with no boundedness.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_isIso_derivedTensor`: the comparison with the tensor
  product of complexes, and where it is an isomorphism.
* `AlgebraicGeometry.GradedRingDiagram.derivedTensor_isLeftDerivedFunctor`
-/

noncomputable section

namespace HomologicalComplex₂

open CategoryTheory ComplexShape

variable {A₁ A₂ A B : Type*} [Category* A₁] [Category* A₂] [Category* A] [Category* B]
  [Abelian A₁] [Abelian A₂] [Abelian A] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [HasDerivedCategory A₁] [HasDerivedCategory A₂] [HasDerivedCategory A] [HasDerivedCategory B]

/-- **A derived totalisation after a derived bifunctor is a left derived functor** of `T` after the
bifunctor, if the augmentation to `T` is a quasi-isomorphism at its values at resolved complexes. -/
theorem exists_isLeftDerivedFunctor_derivedTotalisation
    {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {T : A ⥤ B} [T.Additive]
    (τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0)
    {D : DerivedCategory A ⥤ DerivedCategory B} {h} (hD : D = derivedTotalisation Φ h)
    {R₁ : CochainComplex A₁ ℤ ⥤ CochainComplex A₁ ℤ} (r₁ : R₁ ⟶ 𝟭 _)
    (hr₁ : ∀ K, QuasiIso (r₁.app K))
    {R₂ : CochainComplex A₂ ℤ ⥤ CochainComplex A₂ ℤ} (r₂ : R₂ ⟶ 𝟭 _)
    (hr₂ : ∀ L, QuasiIso (r₂.app L))
    {E : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex A ℤ} {i}
    {E' : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory A}
    (hE' : E' = Localization.lift₂
      (W₁ := HomologicalComplex.quasiIso A₁ (up ℤ)) (W₂ := HomologicalComplex.quasiIso A₂ (up ℤ))
      (E ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) i
      DerivedCategory.Q DerivedCategory.Q)
    {F : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory B}
    (hF : F = E' ⋙ (Functor.whiskeringRight _ _ _).obj D)
    {S : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex B ℤ}
    (θ : E ⋙ (Functor.whiskeringRight _ _ _).obj (T.mapHomologicalComplex (up ℤ)) ≅ S)
    (hτ : ∀ K L, TotalisesToQuasiIso τ ((E.obj (R₁.obj K)).obj (R₂.obj L))) :
    ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj F ⟶
        Functor.uncurry.obj (S ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q),
      (Functor.uncurry.obj F).IsLeftDerivedFunctor α
        ((HomologicalComplex.quasiIso A₁ (up ℤ)).prod (HomologicalComplex.quasiIso A₂ (up ℤ))) ∧
      ∀ K L, TotalisesToQuasiIso τ ((E.obj K).obj L) → IsIso (α.app (K, L)) := by
  subst hD hE' hF
  obtain ⟨α, h₁, h₂⟩ := Localization.exists_isLeftDerivedFunctor_uncurry
    (L₁ := DerivedCategory.Q (C := A₁)) (L₂ := DerivedCategory.Q (C := A₂)) i
    (derivedTotalisationFactors Φ h) (totalAugmentation τ) θ rfl
    r₁ (fun K => (HomologicalComplex.mem_quasiIso_iff _).2 (hr₁ K))
    r₂ (fun L => (HomologicalComplex.mem_quasiIso_iff _).2 (hr₂ L))
    fun K L => (hτ K L).isIso_Q_map
  exact ⟨α, h₁, fun K L h => h₂ K L h.isIso_Q_map⟩

end HomologicalComplex₂

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory CategoryTheory.Linear.RightModule ComplexShape HomologicalComplex₂

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The derived tensor product of two complexes maps to their tensor product, universally; this is
an isomorphism where the bar complex of the diagonal resolves the restriction to the diagonal of
their external product. -/
theorem exists_isIso_derivedTensor :
    ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj (derivedTensor X) ⟶
      Functor.uncurry.obj (tensorTotal X ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q),
      (Functor.uncurry.obj (derivedTensor X)).IsLeftDerivedFunctor α
        ((HomologicalComplex.quasiIso X.Modules (up ℤ)).prod
          (HomologicalComplex.quasiIso X.Modules (up ℤ))) ∧
      ∀ K L, TotalisesToQuasiIso (diagonalAug X) (((externalTotal X X).obj K).obj L) →
        IsIso (α.app (K, L)) :=
  exists_isLeftDerivedFunctor_derivedTotalisation (diagonalAug X)
    (D := derivedPullback (Map.diagonal X)) rfl
    (totalisationCoverAug ℂ X.Site) quasiIso_totalisationCoverAug (R₂ := 𝟭 _) (𝟙 _)
    (fun _ => inferInstance) (E' := derivedExternalProduct X X) rfl (F := derivedTensor X) rfl
    (externalTotalDiagonalIso X) totalisesToQuasiIso_diagonal

/-- **The derived tensor product is the left derived functor of the tensor product over the
functions on each open**, in both variables together, on all complexes, bounded or not.  On
complexes the tensor product is the total complex of the tensor products of the terms, and on
modules its sections on an open `U` are the tensor product of the sections over `X.ring U`,
naturally in both. -/
theorem derivedTensor_isLeftDerivedFunctor :
    (∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj (derivedTensor X) ⟶
        Functor.uncurry.obj (((openwiseTensor X).mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
          (Functor.whiskeringRight _ _ _).obj (totalFunctor X.Modules (up ℤ) (up ℤ) (up ℤ))) ⋙
            (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q),
      (Functor.uncurry.obj (derivedTensor X)).IsLeftDerivedFunctor α
        ((HomologicalComplex.quasiIso X.Modules (up ℤ)).prod
          (HomologicalComplex.quasiIso X.Modules (up ℤ)))) ∧
    ∀ U, Nonempty (openwiseTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (totFunctor U) ≅
      totFunctor U ⋙ MonoidalCategory.curriedTensor (ModuleCat.{0} (X.ring U)) ⋙
        (Functor.whiskeringLeft _ _ _).obj (totFunctor U)) :=
  let ⟨α, h, _⟩ := exists_isIso_derivedTensor X
  ⟨⟨α, h⟩, fun U => ⟨(openwiseSectionsIso X U).symm⟩⟩

end AlgebraicGeometry.GradedRingDiagram

end
