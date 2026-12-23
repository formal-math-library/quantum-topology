import Canon.CategoryTheory.Bicategory.Shadow
import Canon.CategoryTheory.Presentable.DGCategory.Duality
import Canon.InfinityCat.AssociativeFunctor
import Canon.InfinityCat.EnvelopingAlgebra
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.UnderlyingMap

universe w u w₁ v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace SSet

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- The data of the categorical trace of `F : C → C ⊗ D` (`C ⊗ D` the tensor product `pairD`,
`C` dualizable with datum `Dd`): `ev ⊗ Id_D : (C ⊗ D) × C^∨ → D`, `(c ⊠ d, ξ) ↦ ξ(c) · d`, and
the continuous `(ev ⊗ Id_D) ∘ (F ⊗ Id) : C ⊗ C^∨ → D`, `c ⊠ ξ ↦ (ev ⊗ Id_D)(F(c), ξ)`.
See more: Arinkin et al., The stack of local systems with restricted variation, §22.5.5, unnumbered.
Catalogue: rt-con-categorical-trace. -/
structure DGCat.DualityDatum.TraceDatum {C : DGCat.{w} V μ} (Dd : C.DualityDatum)
    (D : DGCat.{w} V μ) {CD : SSet.{u}} (pairD : C.carrier ⊗ D.carrier ⟶ CD)
    (F : C.carrier ⟶ CD) where
  isTensorProduct : DGCat.IsTensorProduct Dd.symmetric C D pairD
  continuous_F : PreservesSmallColimits.{w} F
  /-- `ev ⊗ Id_D`. -/ evD : CD ⊗ Dd.dual.carrier ⟶ D.carrier
  continuous_evD (ξ : Dd.dual.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 CD) (const ξ) ≫ evD)
  pair_evD : IsNatEquiv (pairD ▷ Dd.dual.carrier ≫ evD)
    (lift (lift (snd (C.carrier ⊗ D.carrier) Dd.dual.carrier)
      (fst (C.carrier ⊗ D.carrier) Dd.dual.carrier ≫ fst C.carrier D.carrier) ≫ Dd.ev)
      (fst (C.carrier ⊗ D.carrier) Dd.dual.carrier ≫ snd C.carrier D.carrier) ≫ D.action.act)
  /-- `(ev ⊗ Id_D) ∘ (F ⊗ Id)`. -/ trFun : Dd.tensor ⟶ D.carrier
  continuous_trFun : PreservesSmallColimits.{w} trFun
  pair_trFun : IsNatEquiv (Dd.pair ≫ trFun) (F ▷ Dd.dual.carrier ≫ evD)

/-- The categorical trace `Tr(F, C) ∈ D`, the composite `Vect_e → C ⊗ C^∨ → C ⊗ D ⊗ C^∨ → D` of
the unit, `F ⊗ Id` and `ev ⊗ Id_D`, applied to `𝟙`: the image of `u_C`. For `D = Vect_e` it is
the usual trace.
See more: Arinkin et al., The stack of local systems with restricted variation, §22.5.5, unnumbered.
Catalogue: rt-con-categorical-trace. -/
def DGCat.DualityDatum.TraceDatum.trace {C D : DGCat.{w} V μ} {Dd : C.DualityDatum}
    {CD : SSet.{u}} {pairD : C.carrier ⊗ D.carrier ⟶ CD} {F : C.carrier ⟶ CD}
    (T : Dd.TraceDatum D pairD F) : D.carrier _⦋0⦌ :=
  T.trFun.app _ Dd.unit

end SSet

namespace ComplementaryLemmas

open InfinityCat SymmetricMonoidalInfinityCategory

/-- A *continuous tensor functor*: a symmetric monoidal functor whose underlying functor preserves
small colimits. -/
structure IsContinuousTensorFunctor (A B : SymmetricMonoidalInfinityCategory.{u})
    (F : A.total ⟶ B.total) : Prop where
  isSymmetricMonoidal : IsSymmetricMonoidalFunctor A B F
  preservesSmallColimits : SSet.PreservesSmallColimits.{w} (underlyingMap F isSymmetricMonoidal.1)

/-- The underlying monoidal functor of a continuous tensor functor. -/
abbrev IsContinuousTensorFunctor.assoc {A B : SymmetricMonoidalInfinityCategory.{u}}
    {F : A.total ⟶ B.total} (h : IsContinuousTensorFunctor.{w} A B F) :
    associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj :=
  FurtherTheory.associativeFunctor F h.isSymmetricMonoidal.1

/-- The tensor square `A ⊗_V A` of a symmetric monoidal `A` over `V`, with the functors
`a ↦ a ⊠ 𝟙` and `a ↦ 𝟙 ⊠ a` and the multiplication `a ⊠ b ↦ a ⊗ b`.  All three are symmetric
monoidal and continuous, and `V` and `A` are presentable and stable, such as `Vect` and a symmetric
monoidal DG category.  Both functors followed by the multiplication are the identity of `A` as maps,
not only up to equivalence; a square can be replaced by an equivalent one for which this holds.
See more: Arinkin et al., The stack of local systems with restricted variation, §7.10.1, unnumbered.
Catalogue: rt-def-twisted-hochschild-homology. -/
structure RelativeTensorSquare {V A : SymmetricMonoidalInfinityCategory.{u}}
    (i : V.total ⟶ A.total) where
  /-- `A ⊗_V A`. -/ cat : SymmetricMonoidalInfinityCategory.{u}
  /-- `a ↦ a ⊠ 𝟙`. -/ inl : A.total ⟶ cat.total
  /-- `a ↦ 𝟙 ⊠ a`. -/ inr : A.total ⟶ cat.total
  /-- `a ⊠ b ↦ a ⊗ b`. -/ mult : cat.total ⟶ A.total
  presentable_base : V.IsPresentablyStableSymmetricMonoidal.{w}
  presentable : A.IsPresentablyStableSymmetricMonoidal.{w}
  presentable_cat : cat.IsPresentablyStableSymmetricMonoidal.{w}
  continuous_base : IsContinuousTensorFunctor.{w} V A i
  continuous_inl : IsContinuousTensorFunctor.{w} A cat inl
  continuous_inr : IsContinuousTensorFunctor.{w} A cat inr
  continuous_mult : IsContinuousTensorFunctor.{w} cat A mult
  inl_mult : inl ≫ mult = 𝟙 A.total
  inr_mult : inr ≫ mult = 𝟙 A.total
  isEnvelopingAlgebra : IsEnvelopingAlgebra.{w} (associativeMonoidal V.proj)
    (associativeMonoidal A.proj) (associativeMonoidal cat.proj) continuous_base.assoc
    continuous_inl.assoc continuous_inr.assoc continuous_mult.assoc

end ComplementaryLemmas

namespace SSet.SymmetricMonoidalDGCat

open InfinityCat ComplementaryLemmas

/-- `HH_•(F_A, A) = A ⊗_{A ⊗ A} A`, the Hochschild chains of a symmetric monoidal `A` twisted by a
symmetric monoidal endofunctor `F_A`: the tensor product of `A` with itself over `A ⊗ A`, which acts
on the first factor through the multiplication `mult` and on the second one through
`mult ∘ (Id ⊗ F_A)`, so that `(x ⊗ (a ⊗ b)) ⊠ y ≃ x ⊠ ((a ⊗ F_A(b)) ⊗ y)`.  The functor
`pair : (x, y) ↦ x ⊠ y` starts at the two-sided bar construction, so it carries these equivalences
with all their coherence, and it is universal among such functors to presentable stable
infinity-categories.  For the identity of `A` this is in general not `A` itself: for sheaves on a
space it is the sheaves on the loop space.

Tensor products are taken over `V`, which is `Vect_e` in the source and may be any base here; `F_A`
is linear over it, as the fields imply.  The infinity-category is given up to equivalence, without
its own tensor product and without the action of `V`.  If `A` is semi-rigid it is the one of
§C.7.1.
See more: Arinkin et al., The stack of local systems with restricted variation, §7.10.1 and §C.7.1,
unnumbered.
Catalogue: rt-def-twisted-hochschild-homology, rt-con-hochschild-homology. -/
structure TwistedHochschild {V A : SymmetricMonoidalInfinityCategory.{u}} (i : V.total ⟶ A.total)
    (F : A.total ⟶ A.total) where
  /-- `A ⊗ A`. -/ square : RelativeTensorSquare.{w} i
  /-- `Id ⊗ F_A`. -/ idTensor : square.cat.total ⟶ square.cat.total
  continuous_idTensor : IsContinuousTensorFunctor.{w} square.cat square.cat idTensor
  inl_idTensor : square.inl ≫ idTensor = square.inl
  inr_idTensor : square.inr ≫ idTensor = F ≫ square.inr
  /-- The infinity-category `HH_•(F_A, A)`. -/ cat : SSet.{u}
  /-- `(x, y) ↦ x ⊠ y`. -/ pair : functorBar (associativeMonoidal A.proj)
    (associativeMonoidal A.proj) square.continuous_mult.assoc
      (continuous_idTensor.assoc ≫ square.continuous_mult.assoc) ⟶ cat
  isStableRelativeTensor : IsStableRelativeTensor.{w} (associativeMonoidal square.cat.proj)
    (rightModuleOfFunctor.toAlgebra _ _) (leftModuleOfFunctor.toAlgebra _ _) pair

end SSet.SymmetricMonoidalDGCat

namespace CategoryTheory.Bicategory

/-- The class `cl(F, α) ∈ Tr(T, C)` of a compact `F` with `α : F → T(F)`: for `Φ : a ⟶ b`
(`F : Vect → C`) with right adjoint `Ψ` (`F` compact) and `α : Φ ⟶ Φ ≫ T`, the map
`⟪𝟙_a⟫ → ⟪T⟫` (`k = Tr(Id, Vect) → Tr(T, C)`) induced by trace functoriality.

The enhanced traces of §7.10 and §C.7.4, of a module category with an endofunctor, are the same map
in the bicategory of monoidal DG categories and bimodule categories, which is not constructed here.
See more: Arinkin et al., The stack of local systems with restricted variation, §22.1.2, unnumbered.
Catalogue: rt-con-class-compact-object-equipped-self-map-categorical-trace. -/
def Shadow.trClass {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Category.{v₂} D]
    (S : Shadow B D) {a b : B} {T : b ⟶ b} {Φ : a ⟶ b} {Ψ : b ⟶ a} (adj : Φ ⊣ Ψ)
    (α : Φ ⟶ Φ ≫ T) : (S.obj a).obj (𝟙 a) ⟶ (S.obj b).obj T :=
  S.trMap adj ((Bicategory.leftUnitor Φ).hom ≫ α)

end CategoryTheory.Bicategory
