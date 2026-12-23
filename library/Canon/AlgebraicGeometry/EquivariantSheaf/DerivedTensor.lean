/-
Derived external and tensor products of equivariant sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Derived external and tensor products

The external product is exact in both variables, so it extends to derived categories by total
complexes, with no boundedness.  The derived tensor product of two objects on one diagram is the
derived pullback of their external product along the diagonal.

## Main definitions

* `GradedRingDiagram.derivedExternalProduct`: the external product on derived categories.
* `GradedRingDiagram.Map.diagonal`: the diagonal.
* `GradedRingDiagram.derivedTensor`: the derived tensor product.
-/

open CategoryTheory ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

/-- The total external product of a morphism and an identity. -/
theorem externalTotal_map_app {K K' : CochainComplex X.Modules ℤ} (φ : K ⟶ K')
    (L : CochainComplex Y.Modules ℤ) :
    ((externalTotal X Y).map φ).app L =
        HomologicalComplex.mapBifunctorMap φ (𝟙 L) (externalProduct X Y) (up ℤ) :=
  (congrArg (fun f => HomologicalComplex₂.total.map f (up ℤ))
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ L)).trans (Category.comp_id _))).symm

/-- The total external product of an identity and a morphism. -/
theorem externalTotal_obj_map (K' : CochainComplex X.Modules ℤ)
    {L L' : CochainComplex Y.Modules ℤ} (ψ : L ⟶ L') :
    ((externalTotal X Y).obj K').map ψ =
        HomologicalComplex.mapBifunctorMap (𝟙 K') ψ (externalProduct X Y) (up ℤ) :=
  (congrArg (fun f => HomologicalComplex₂.total.map f (up ℤ))
    (by rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp])).symm

/-- The total external product of complexes inverts quasi-isomorphisms in both variables. -/
theorem isInvertedBy₂_externalTotal :
    MorphismProperty.IsInvertedBy₂ (HomologicalComplex.quasiIso X.Modules (up ℤ))
      (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) := by
  rintro ⟨K, L⟩ ⟨K', L'⟩ ⟨φ, ψ⟩ ⟨hφ, hψ⟩
  change K ⟶ K' at φ
  change L ⟶ L' at ψ
  have : QuasiIso φ := (HomologicalComplex.mem_quasiIso_iff φ).1 hφ
  have : QuasiIso ψ := (HomologicalComplex.mem_quasiIso_iff ψ).1 hψ
  have hφ' := quasiIso_externalTotal_map φ (𝟙 L)
  have hψ' := quasiIso_externalTotal_map (𝟙 K') ψ
  have h₁ : IsIso (DerivedCategory.Q.map (((externalTotal X Y).map φ).app L)) := by
    rw [externalTotal_map_app X Y φ L]
    exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2 hφ')
  have h₂ : IsIso (DerivedCategory.Q.map (((externalTotal X Y).obj K').map ψ)) := by
    rw [externalTotal_obj_map X Y K' ψ]
    exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2 hψ')
  exact IsIso.comp_isIso' h₁ h₂

/-- **The external product on derived categories**: `(K, L) ↦ K ⊠ L`, the total complex of the
external products of the terms.  It is the derived tensor product of the derived pullbacks of `K`
and `L` along the two projections
(`AlgebraicGeometry.GradedRingDiagram.nonempty_derivedExternalProduct_iso`).

See more: standard textbooks
Convention: over a field the external product is exact, so it needs no resolution; the torus acts diagonally. -/
def derivedExternalProduct :
    DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules ⥤
      DerivedCategory (X.prod Y).Modules :=
  Localization.lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q DerivedCategory.Q

/-- The diagonal. -/
def Map.diagonal : Map X (X.prod X) :=
  Map.lift (Map.id X) (Map.id X)

/-- **The derived tensor product** of complexes of modules, bounded or not: the left derived
functor, in both variables, of the tensor product over the functions on each open
(`AlgebraicGeometry.GradedRingDiagram.derivedTensor_isLeftDerivedFunctor`).  Where one complex is
K-flat, the sections on an open are the tensor product of the complexes of sections
(`AlgebraicGeometry.GradedRingDiagram.nonempty_sections_derivedTensor_iso`).  It is built as the
derived pullback of the external product along the diagonal, the torus acting diagonally.

See more: standard textbooks
Convention: defined as the derived pullback of the external product along the diagonal, a standard description of the derived tensor product; no boundedness is assumed. -/
def derivedTensor :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  derivedExternalProduct X X ⋙
    (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.diagonal X))

end AlgebraicGeometry.GradedRingDiagram

end
