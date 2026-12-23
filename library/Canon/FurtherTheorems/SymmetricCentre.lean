/-
Deligne products of braided categories and of monoidal bimodules, and symmetric monoidal functors
from multifusion categories to nondegenerate braided fusion categories.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.CentralBimoduleIdentity
import Canon.TensorCat.CentralBimoduleProduct
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.TC.Composite

/-!
# Symmetric monoidal functors from multifusion categories to braided fusion categories

Over a field `k`, indecomposable multifusion categories and equivalence classes of nonzero
semisimple bimodule categories form a symmetric monoidal category under the Deligne tensor
product, and so do nondegenerate braided fusion categories and equivalence classes of closed
multifusion bimodules. Composites and products are given by their universal properties in this
library. This file describes the product of the second category and the symmetric monoidal
functors from the first to the second in these terms.

* `FurtherTheorems.SymmetricCentre.BraidedProduct k A A' B`: a presentation of the braided category
  `B` as the Deligne tensor product `A ⊠ A'`.
* `FurtherTheorems.SymmetricCentre.BimoduleProduct S T P P' Q`: a presentation of the monoidal
  bimodule `Q` as the product of the monoidal bimodules `P` and `P'`.
* `FurtherTheorems.SymmetricCentre.SymmetricMonoidalFunctor k obj map`: a symmetric monoidal functor
  with the value `obj C` at a multifusion category `C` and the value `map M` at a bimodule category
  `M`.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat BraidedDualizability

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u' u

/-- A presentation of the `k`-linear braided monoidal category `B` as the Deligne tensor product of
the `k`-linear braided monoidal categories `A` and `A'`: a functor `A × A' ⥤ B`,
`(a, a') ↦ a ⊠ a'`, that is universal among the functors out of `A × A'` that are right exact and
linear in each variable, with a monoidal structure for the componentwise tensor product of
`A × A'` under which the braiding of `B` at `a ⊠ a'` and `b ⊠ b'` is the pair of the braidings
`c_{a,b}` and `c_{a',b'}`. The tensor product of `B` is right exact and linear in each variable, so
that its values at the objects `a ⊠ a'` determine it.

See more: shimizu-non-degeneracy-conditions p.7
See more: kong-zheng-center-functor-fully p.16 -/
structure BraidedProduct (k : Type w) [Field k]
    (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A]
    (A' : Type u) [Category.{v} A'] [Preadditive A'] [Linear k A'] [MonoidalCategory A']
    [BraidedCategory A']
    (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] where
  /-- The functor `(a, a') ↦ a ⊠ a'`. -/
  functor : A × A' ⥤ B
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is braided for the componentwise braiding. -/
  isProdBraided : IsProdBraided functor
  /-- The functor is a universal right exact bilinear functor. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k (Functor.curry.obj functor)
  /-- The tensor product of `B` is right exact and linear in each variable. -/
  tensor_bilinear : IsRightExactBilinear k (curriedTensor B)

section BimoduleProduct

variable {k : Type w} [Field k]
  {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  [BraidedCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  [BraidedCategory A₂]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [BraidedCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]

instance BraidedProduct.instMonoidal (S : BraidedProduct k A₁ A₂ A) : S.functor.Monoidal :=
  S.monoidal

attribute [local instance] prodFstMonoidal prodSndMonoidal

/-- A presentation of the monoidal `A`–`B`-bimodule `Q` as the Deligne tensor product of the
monoidal `A₁`–`B₁`-bimodule `P` and the monoidal `A₂`–`B₂`-bimodule `P'`, where the braided
categories `A` and `B` are presented as `A₁ ⊠ A₂` and `B₁ ⊠ B₂` by `S` and `T`. It consists of

* a functor `(x, x') ↦ x ⊠ x'` of two variables that exhibits the carrier of `Q` as the Deligne
  tensor product of the carriers of `P` and `P'`, monoidal for the componentwise tensor product;
* a monoidal isomorphism `φ_P (a, b) ⊠ φ_P' (a', b') ≅ φ_Q (a ⊠ a', b ⊠ b')` under which the
  half-braiding of `φ_Q (a ⊠ a', b ⊠ b')` at `x ⊠ x'` is the pair of the half-braidings of
  `φ_P (a, b)` at `x` and of `φ_P' (a', b')` at `x'`.

This is the product of `P` and `P'` as morphisms between braided fusion categories.

See more: kong-zheng-center-functor-fully p.29
See more: brochier-jordan-snyder-dualizability p.43 -/
structure BimoduleProduct (S : BraidedProduct k A₁ A₂ A) (T : BraidedProduct k B₁ B₂ B)
    (P : CentralBimodule.{w, v, u} k A₁ B₁) (P' : CentralBimodule.{w, v, u} k A₂ B₂)
    (Q : CentralBimodule.{w, v, u} k A B) where
  /-- The functor `(x, x') ↦ x ⊠ x'`. -/
  functor : P.carrier × P'.carrier ⥤ Q.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is a universal right exact bilinear functor. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k (Functor.curry.obj functor)
  /-- The isomorphism `φ_P (a, b) ⊠ φ_P' (a', b') ≅ φ_Q (a ⊠ a', b ⊠ b')`. -/
  centralIso :
    (P.functor ⋙ DrinfeldCenter.forget P.carrier).prod
        (P'.functor ⋙ DrinfeldCenter.forget P'.carrier) ⋙ functor ≅
      ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S.functor).prod'
          ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T.functor) ⋙
        Q.functor ⋙ DrinfeldCenter.forget Q.carrier
  /-- The isomorphism is monoidal. -/
  centralIso_isMonoidal : NatTrans.IsMonoidal centralIso.hom
  /-- The half-braiding of `φ_Q (a ⊠ a', b ⊠ b')` at `x ⊠ x'` is the pair of half-braidings. -/
  centralIso_halfBraiding (p : A₁ × B₁) (p' : A₂ × B₂) (x : P.carrier) (x' : P'.carrier) :
    centralIso.hom.app (p, p') ▷ functor.obj (x, x') ≫
        (DrinfeldCenter.halfBraiding
          (Q.functor.obj (S.functor.obj (p.1, p'.1), T.functor.obj (p.2, p'.2)))
          (functor.obj (x, x'))).hom =
      μ functor ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
          (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) (x, x') ≫
        functor.map (Prod.mkHom (DrinfeldCenter.halfBraiding (P.functor.obj p) x).hom
          (DrinfeldCenter.halfBraiding (P'.functor.obj p') x').hom) ≫
          δ functor (x, x') ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
            (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) ≫
            functor.obj (x, x') ◁ centralIso.hom.app (p, p')

end BimoduleProduct

/-- `M` is a nonzero semisimple bimodule category between indecomposable multifusion categories,
which are the morphisms of the source of a `SymmetricMonoidalFunctor`. -/
def IsSourceMorphism {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k}
    (M : FinBimodCat k C D) : Prop :=
  IsIndecomposableMultifusion k C.carrier ∧ IsIndecomposableMultifusion k D.carrier ∧
    IsSemisimple M.carrier ∧ ∃ m : M.carrier, ¬ IsZero m

attribute [local instance] monoidalProdSwap

/-- A symmetric monoidal functor `(F, J)` from the category of indecomposable multifusion
categories, with the equivalence classes of nonzero semisimple bimodule categories as morphisms, to
the category of nondegenerate braided fusion categories, with the equivalence classes of closed
multifusion bimodules as morphisms, both with the Deligne tensor product. It has the value `Z C` at
`C` and the class of `F M` at the class of `M`. The structure consists of

* the laws of a functor: `obj C` is a nondegenerate braided fusion category and `map M` a closed
  multifusion bimodule, whose class depends only on the class of `M`; identities go to identities
  and composites `M ⊠_D N` to composites `F M ⊠_{Z D} F N`;
* the isomorphism `J` between `Z C ⊠ Z C'` and `Z (C ⊠ C')`: for every presentation of `E` as
  `C ⊠ C'` one of `Z E` as `Z C ⊠ Z C'`. It is natural, which means that `F (M ⊠ M')` is the product
  of `F M` and `F M'`, and compatible with the associativity constraints, the unit and the symmetry.

Convention: the morphisms of both categories are equivalence classes, so the laws of `(F, J)` (identities, composites, naturality, the associativity and unit axioms, the symmetry) are equalities of classes, each stated as the existence of an equivalence. Composites, products and constraints are given by their universal properties, none is chosen. Categories are small, as every multifusion category and every finite semisimple bimodule category is equivalent to a small one; the values of `Z` and `F` elsewhere do not matter.

See more: kong-zheng-center-functor-fully p.29
See more: egno-tensor-categories p.47
See more: egno-tensor-categories p.213 -/
structure SymmetricMonoidalFunctor (k : Type w) [Field k]
    (obj : FinTensorCat.{w, v, v} k → LinearMonoidalCat.{w, v', max u' v'} k)
    [∀ C, BraidedCategory (obj C)] [∀ C (X : obj C), PreservesFiniteColimits (tensorLeft X)]
    (map : ∀ {C D : FinTensorCat.{w, v, v} k}, FinBimodCat k C D →
      CentralBimodule.{w, v', max u' v'} k (obj C) (obj D)) where
  /-- The values at objects are nondegenerate braided fusion categories. -/
  isNondegenerate {C : FinTensorCat k} (hC : IsIndecomposableMultifusion k C.carrier) :
    IsFusion k (obj C) ∧ HasTrivialMugerCenter (obj C)
  /-- The values at morphisms are closed multifusion bimodules. -/
  isClosed {C D : FinTensorCat k} {M : FinBimodCat k C D} (hM : IsSourceMorphism M) :
    IsMultifusion k (map M).carrier ∧ (map M).IsClosed
  /-- The value at a morphism depends only on the equivalence class. -/
  map_congr {C D : FinTensorCat k} {M N : FinBimodCat k C D} (hM : IsSourceMorphism M)
    (h : M.IsEquivalent N) : (map M).IsEquivalent (map N)
  /-- Identities are preserved. -/
  map_id {C : FinTensorCat k} (hC : IsIndecomposableMultifusion k C.carrier) :
    (map (FinBimodCat.regular C)).IsEquivalent (CentralBimodule.identity (obj C))
  /-- Composites are preserved. -/
  map_comp {C D E : FinTensorCat k} {M : FinBimodCat k C D} {N : FinBimodCat k D E}
    {P : FinBimodCat k C E} (hM : IsSourceMorphism M) (hN : IsSourceMorphism N)
    (h : FinBimodCat.Composite M N P) :
      Nonempty (CentralBimodule.RelativeProduct (map M) (map N) (map P))
  /-- The isomorphism between `obj C ⊠ obj C'` and `obj (C ⊠ C')`. -/
  μIso {C C' E : FinTensorCat k} (hC : IsIndecomposableMultifusion k C.carrier)
    (hC' : IsIndecomposableMultifusion k C'.carrier) (T : FinTensorCat.Product C C' E) :
      BraidedProduct k (obj C) (obj C') (obj E)
  /-- The isomorphism is natural. -/
  μIso_natural {C₁ C₂ C D₁ D₂ D : FinTensorCat k} {M : FinBimodCat k C₁ D₁}
    {M' : FinBimodCat k C₂ D₂} {P : FinBimodCat k C D} (hM : IsSourceMorphism M)
    (hM' : IsSourceMorphism M') {S : FinTensorCat.Product C₁ C₂ C}
    {T : FinTensorCat.Product D₁ D₂ D} (h : FinBimodCat.ExternalProduct M M' S T P) :
      Nonempty (BimoduleProduct (μIso hM.1 hM'.1 S)
        (μIso hM.2.1 hM'.2.1 T) (map M) (map M') (map P))
  /-- The isomorphism is compatible with the associativity constraints. -/
  associativity {C₁ C₂ C₃ C₁₂ C₂₃ E : FinTensorCat k}
    (h₁ : IsIndecomposableMultifusion k C₁.carrier) (h₂ : IsIndecomposableMultifusion k C₂.carrier)
    (h₃ : IsIndecomposableMultifusion k C₃.carrier)
    (h₁₂ : IsIndecomposableMultifusion k C₁₂.carrier)
    (h₂₃ : IsIndecomposableMultifusion k C₂₃.carrier)
    {T₁₂ : FinTensorCat.Product C₁ C₂ C₁₂} {T₂₃ : FinTensorCat.Product C₂ C₃ C₂₃}
    {T : FinTensorCat.Product C₁ C₂₃ E} {T' : FinTensorCat.Product C₁₂ C₃ E}
    (h : IsAssociatedProduct T₁₂.functor T₂₃.functor T.functor T'.functor) :
      IsAssociatedProduct (μIso h₁ h₂ T₁₂).functor (μIso h₂ h₃ T₂₃).functor (μIso h₁ h₂₃ T).functor
        (μIso h₁₂ h₃ T').functor
  /-- The value at the unit object is the unit object. -/
  unit {V : FinTensorCat k} (hV : IsTensorEquivalent k V.carrier (FGModuleCat.{w} k)) :
    IsBraidedEquivalent k (obj V) (FGModuleCat.{w} k)
  /-- The isomorphism is compatible with the unit constraint. -/
  left_unitality {V C : FinTensorCat k} (hV : IsIndecomposableMultifusion k V.carrier)
    (hC : IsIndecomposableMultifusion k C.carrier)
    (hV' : IsTensorEquivalent k V.carrier (FGModuleCat.{w} k))
    {T : FinTensorCat.Product V C C} (h : IsLeftUnitProduct T.functor) :
      IsLeftUnitProduct (μIso hV hC T).functor
  /-- The isomorphism is compatible with the symmetry. -/
  braided {C C' E : FinTensorCat k} (hC : IsIndecomposableMultifusion k C.carrier)
    (hC' : IsIndecomposableMultifusion k C'.carrier) (T : FinTensorCat.Product C C' E) :
      ∃ e : CategoryTheory.Prod.swap (obj C') (obj C) ⋙ (μIso hC hC' T).functor ≅
        (μIso hC' hC T.swap).functor, NatTrans.IsMonoidal e.hom

end FurtherTheorems.SymmetricCentre
