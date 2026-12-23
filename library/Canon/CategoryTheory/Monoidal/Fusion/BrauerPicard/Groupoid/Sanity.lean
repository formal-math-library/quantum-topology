import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Groupoid
import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Sanity
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.GradedObject.Single

universe w v₁ u₁ v₂ u₂ v₃

open CategoryTheory MonoidalCategory Filter Topology Pointwise

open scoped InnerProductSpace ComplexOrder

namespace CategoryTheory.BrauerPicardGroupoid

variable {k : Type w} [Field k] (G : BrauerPicardGroupoid.{w, v₁, u₁, v₂, u₂, v₃} k)
  {C : FusionCat.{w, v₁, u₁} k}

/-- In `BrPic(C)` the product of the classes of `M` and `N` is the class of `M ⊠_C N`. -/
theorem brPic_mul_eq (M N P : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C)
    (ι : BalancedFunctor k C.carrier M.carrier N.carrier P.carrier)
    (h : Nonempty (ι.BimoduleRelativeTensor C.carrier C.carrier P.carrier)) :
    ((G.homEquiv C C).symm (Quot.mk _ M) : G.BrPic C) * (G.homEquiv C C).symm (Quot.mk _ N) =
      (G.homEquiv C C).symm (Quot.mk _ P) :=
  (G.homEquiv C C).injective ((G.homEquiv_comp M N P ι h).trans (Equiv.apply_symm_apply _ _).symm)

end CategoryTheory.BrauerPicardGroupoid

noncomputable section

namespace BrauerPicardModels

open _root_.CategoryTheory MonoidalCategory Limits

/-- The regular `Vec_ℚ`-`Vec_ℚ`-bimodule `Vec_ℚ` (middle associator `α_`), invertible with
inverse itself: the identity 1-morphism of `Vec_ℚ` in `BrPic`. -/
def regularBimodule : InvertibleBimoduleCat.{0, 0, 1, 0, 1} vecFusionCat vecFusionCat where
  carrier := FGModuleCat.{0} ℚ
  isSemisimple := Regular.isSemisimpleBimoduleCategory_self ℚ (FGModuleCat.{0} ℚ)
  isInvertible := Regular.isInvertibleBimodule_self ℚ (FGModuleCat.{0} ℚ)

end BrauerPicardModels

namespace CategoryTheory

open BrauerPicardModels Limits MonoidalCategory

/-- Every invertible `(C, D)`-bimodule category `M` has an inverse `N` that is itself an invertible
`(D, C)`-bimodule category, with a balanced functor exhibiting `C` as `M ⊠_D N`. -/
theorem InvertibleBimoduleCat.exists_inverse {k : Type w} [Field k]
    {C D : FusionCat.{w, v₁, u₁} k} (M : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C D) :
    ∃ (N : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} D C)
      (ι : BalancedFunctor k D.carrier M.carrier N.carrier C.carrier),
      Nonempty (ι.BimoduleRelativeTensor C.carrier C.carrier C.carrier) := by
  obtain ⟨N, _, _, _, _, _, _, ι, κ, hN, hι, hκ⟩ := M.isInvertible
  exact ⟨{ carrier := N, isInvertible := ⟨M.carrier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, κ, ι, inferInstance, hκ, hι⟩ }, ι, hι⟩

namespace BrauerPicardGroupoid

variable {k : Type w} [Field k] {C : FusionCat.{w, v₁, u₁} k}

/-- In every truncated Brauer–Picard groupoid, `𝟙 Vec_ℚ` is the class of the regular bimodule. -/
theorem homEquiv_id_vecFusionCat (G : BrauerPicardGroupoid.{0, 0, 1, 0, 1, v₃} ℚ) :
    letI := G.groupoid
    G.homEquiv _ _ (𝟙 vecFusionCat) = Quot.mk _ regularBimodule := by
  letI := G.groupoid
  set x := (G.homEquiv vecFusionCat vecFusionCat).symm (Quot.mk _ regularBimodule) with hxdef
  have h := G.homEquiv_comp regularBimodule regularBimodule regularBimodule
    (Regular.tensorBalanced ℚ (FGModuleCat.{0} ℚ))
    ⟨Regular.tensorRelativeTensor ℚ (FGModuleCat.{0} ℚ)⟩
  have hx : x ≫ x = x := (G.homEquiv _ _).injective (h.trans (Equiv.apply_symm_apply _ _).symm)
  have h1 : x = 𝟙 _ := (cancel_epi x).1 (hx.trans (Category.comp_id x).symm)
  rw [← h1]
  exact (G.homEquiv _ _).apply_symm_apply _

/-- An invertible `(C, C)`-bimodule category as an object of the Picard groupoid of `Witt`. -/
def toPicardObj (M : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C) :
    PicardObj.{w, v₁, u₁, v₂, u₂} k C.carrier :=
  { carrier := M.carrier, isInvertibleBimodule := M.isInvertible }

/-- An object of the Picard groupoid of `Witt` as an invertible `(C, C)`-bimodule category. -/
def ofPicardObj (P : PicardObj.{w, v₁, u₁, v₂, u₂} k C.carrier) :
    InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C :=
  { carrier := P.carrier, isInvertible := P.isInvertibleBimodule }

/-- Equivalent invertible bimodule categories have equivalent `PicardObj`s. -/
theorem bimoduleEquivalent_toPicardObj {M N : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C}
    (h : M.Equivalent N) : (toPicardObj M).BimoduleEquivalent (toPicardObj N) := by
  obtain ⟨F, -, hL, hl, hr, he, h⟩ := h
  exact ⟨F, hL, hl, hr, he, h⟩

/-- Conversely, `PicardObj`s equivalent as bimodules come from equivalent invertible bimodule
categories: an equivalence between preadditive categories with finite biproducts (here
semisimple) is additive. -/
theorem equivalent_of_bimoduleEquivalent
    {M N : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C}
    (h : (toPicardObj M).BimoduleEquivalent (toPicardObj N)) : M.Equivalent N := by
  obtain ⟨F, hL, hl, hr, he, h⟩ := h
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  exact ⟨F, Functor.additive_of_preserves_binary_products F, hL, hl, hr, he, h⟩

/-- Invertible `(C, C)`-bimodule categories are the objects of the Picard groupoid of `Witt`. -/
def picardObjEquiv :
    InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C ≃ PicardObj.{w, v₁, u₁, v₂, u₂} k C.carrier where
  toFun := toPicardObj
  invFun := ofPicardObj
  left_inv _ := rfl
  right_inv _ := rfl

/-- The classes of invertible `(C, C)`-bimodule categories are the classes of
`PicardObj`s under bimodule equivalence. -/
def homQuotEquiv : BrauerPicardHom.{w, v₁, u₁, v₂, u₂} C C ≃
    Quot (PicardObj.BimoduleEquivalent.{w, v₁, u₁, v₂, u₂} (k := k) (C := C.carrier)) :=
  Quot.congr picardObjEquiv fun _ _ =>
    ⟨bimoduleEquivalent_toPicardObj, equivalent_of_bimoduleEquivalent⟩

/-- `BrPic(C)` is in bijection with the classes of `PicardObj`s: the class of `M`
goes to the class of `M` as a `PicardObj`. -/
def brPicToPicard (G : BrauerPicardGroupoid.{w, v₁, u₁, v₂, u₂, v₃} k)
    (C : FusionCat.{w, v₁, u₁} k) :
    G.BrPic C ≃ Quot (PicardObj.BimoduleEquivalent.{w, v₁, u₁, v₂, u₂} (k := k) (C := C.carrier)) :=
  (G.homEquiv C C).trans homQuotEquiv

theorem brPicToPicard_mk (G : BrauerPicardGroupoid.{w, v₁, u₁, v₂, u₂, v₃} k)
    (M : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C C) :
    brPicToPicard G C ((G.homEquiv C C).symm (Quot.mk _ M)) = Quot.mk _ (toPicardObj M) := by
  change homQuotEquiv (G.homEquiv C C ((G.homEquiv C C).symm (Quot.mk _ M))) = _
  exact (congrArg homQuotEquiv ((G.homEquiv C C).apply_symm_apply _)).trans rfl

/-- Every class of `PicardObj`s is reached. -/
theorem brPicToPicard_surjective (G : BrauerPicardGroupoid.{w, v₁, u₁, v₂, u₂, v₃} k) :
    Function.Surjective (brPicToPicard G C) :=
  (brPicToPicard G C).surjective

end BrauerPicardGroupoid

end CategoryTheory

end

namespace CategoryTheory.InvertibleBimoduleCat

open BrauerPicardModels.EquivalentPrep

/-- Every invertible bimodule category is equivalent to itself, through the identity functor. -/
theorem equivalent_refl {k : Type w} [Field k]
    {C D : FusionCat.{w, v₁, u₁} k} (M : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C D) :
    InvertibleBimoduleCat.Equivalent M M := by
  refine ⟨𝟭 _, inferInstance, inferInstance, idLeftLinear, idRightLinear, inferInstance, ?_⟩
  intro c m d
  simp

/-- The regular `Vec_ℚ`-bimodule is equivalent to itself, so `Equivalent` is not ⸤always False⸥
on it. Only this positive direction is constructible here: every invertible bimodule the library
builds is the regular one (`BrPic(Vec_ℚ)` is trivial), so ⸤always True⸥ stays unexcluded.
Catalogue: qt-def-brauer-picard-groupoid. -/
theorem equivalent_test_regularBimodule :
    InvertibleBimoduleCat.Equivalent BrauerPicardModels.regularBimodule
      BrauerPicardModels.regularBimodule :=
  equivalent_refl _

end CategoryTheory.InvertibleBimoduleCat

