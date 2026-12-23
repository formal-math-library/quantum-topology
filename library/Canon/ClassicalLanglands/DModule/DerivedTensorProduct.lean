import Canon.ClassicalLanglands.DModule.BidifferentialBimodule
import Canon.ClassicalLanglands.DModule.Constants
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Mathlib.CategoryTheory.Localization.Prod

/-!
# The derived tensor product over the functions

On a scheme over a field the tensor product over `k` of complexes of left `D_X`-modules respects
quasi-isomorphisms. Its derived tensor product over `D_X ⊗_k D_X` with the bimodule of
bidifferential operators is the derived tensor product over `O_X` with the induced connection:
the inverse image of the external product along the diagonal.

## Main definitions

* `ClassicalLanglands.derivedTensorProduct`: the functor `(M, N) ↦ M ⊗^L_{O_X} N`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The constants as a map `k → D_X ⊗_k D_X` of presheaves of rings. -/
def biConstantsHom : constRing X.left.toTopCat k ⟶ (biOperatorSheaf X).obj :=
  constantsHom X ≫ (firstFactor X).hom

/-- A functor of pairs followed by `G` inverts the pairs of maps which it takes to maps that `G`
inverts. -/
theorem isInvertedBy_prod_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {W : MorphismProperty C} {W' : MorphismProperty D} {F : C × C ⥤ D} {G : D ⥤ E}
    (hG : W'.IsInvertedBy G) (h : ∀ {K K' L L' : C} (φ : K ⟶ K') (ψ : L ⟶ L'), W φ → W ψ →
      W' (F.map (show (K, L) ⟶ (K', L') from (φ, ψ)))) : (W.prod W).IsInvertedBy (F ⋙ G) :=
  fun _ _ φ hφ => hG _ (h φ.1 φ.2 hφ.1 hφ.2)

/-- Over a field the tensor product of complexes takes pairs of quasi-isomorphisms to
isomorphisms of the derived category. -/
theorem externalTensor_isInvertedBy
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (biOperatorSheaf X))] :
    ((HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
        (ComplexShape.up ℤ)).prod (HomologicalComplex.quasiIso
          (SheafOfModules.{u} (differentialOperatorSheaf X)) (ComplexShape.up ℤ))).IsInvertedBy
      (externalTensor X ⋙ DerivedCategory.Q) :=
  isInvertedBy_prod_comp (C := OperatorComplex X)
    (W' := HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    fun φ ψ (_ : QuasiIso φ) (_ : QuasiIso ψ) => quasiIso_externalTensor_map φ ψ

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived tensor product `M ⊗^L_{O_X} N` of complexes of left D-modules, on which vector
fields act by the Leibniz rule: the derived tensor product over `D_X ⊗_k D_X` of `M ⊗_k N` with
the bidifferential operators.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I (Spring 2024), Lecture 11, Construction 3.1; Remark
3.8
Convention: this is the inverse image of the external product along the diagonal, unshifted; it is the tensor product over `O_X` when `X` is smooth in characteristic zero, and is defined for every scheme over a field. -/
def derivedTensorProduct :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ×
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  Localization.lift (externalTensor X ⋙ DerivedCategory.Q) (externalTensor_isInvertedBy X)
      (DerivedCategory.Q.prod DerivedCategory.Q) ⋙
    RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)

end ClassicalLanglands
