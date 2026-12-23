import Canon.ClassicalLanglands.DModule.Duality
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalComplex

/-!
# The extraordinary tensor product of D-modules

On a smooth scheme `X` over a field of characteristic zero, with diagonal `Δ : X ⟶ X × X`, the
tensor product `F ⊗^! H = Δ^!(F ⊠ H)` and the internal Hom `𝔻F ⊗^! H` of complexes of left
D-modules.

## Main definitions

* `ComplementaryLemmas.shriekTensor`: the functor `(F, H) ↦ F ⊗^! H`.
* `ComplementaryLemmas.internalHomDModule`: the functor `(F, H) ↦ 𝔻F ⊗^! H`, for `F` coherent.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands

namespace ComplementaryLemmas

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The square of a smooth scheme is smooth. -/
theorem smooth_square [Smooth X.hom] : Smooth (X ⨯ X).hom := by
  have : Smooth (prod.snd : X ⨯ X ⟶ X).left := MorphismProperty.of_isPullback (P := @Smooth)
    (LanglandsSatake.isPullback_prod_left X X) inferInstance
  rw [← Over.w (prod.snd : X ⨯ X ⟶ X)]
  infer_instance

/-- The tensor product `F ⊗^! H = Δ^!(F ⊠ H)` of complexes of left D-modules: the extraordinary
inverse image of their external product along the diagonal `Δ : X ⟶ X × X`.
See more: Bernstein, Algebraic theory of D-modules, 11–12
Catalogue: rt-def-tensor-product-internal-hom-d-modules.
Convention: `X` is smooth over a field of characteristic zero and quasi-compact; the complexes need not be bounded or quasi-coherent. -/
def shriekTensor [CharZero k] [Smooth X.hom] [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
        DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ X)))
  haveI := smooth_square X
  SatakeTheory.derivedExternalProduct X X ⋙
    (Functor.whiskeringRight _ _ _).obj (shriekPullback (diag X))

/-- The internal Hom `𝔻F ⊗^! H` of complexes of left D-modules, for `F` with bounded coherent
cohomology and `𝔻` the duality.
See more: Bernstein, Algebraic theory of D-modules, 11–12
Catalogue: rt-def-tensor-product-internal-hom-d-modules. -/
def internalHomDModule [CharZero k] [Smooth X.hom] [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).FullSubcategoryᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
        DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (ObjectProperty.ι _).op ⋙ duality X ⋙ shriekTensor X

end ComplementaryLemmas

end
