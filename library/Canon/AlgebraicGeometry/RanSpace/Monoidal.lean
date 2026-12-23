import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws

/-!
# Monoidal structures on sections over the Ran space

The sections of a sheaf of categories over the Ran space, or over the unital Ran space, multiply by
convolution `x ⋆ y = union_!(x ⊠ y)` and pointwise, `x ⊗! y = Δ^!(x ⊠ y)`.

## Main definitions

* `SSet.NonUnitalMonoidalData`: a product with an associativity, but without unit.
* `SSet.UnionPullPush`: the sections with the external product and `union_! ⊣ union^!`.
* `SSet.UnionPullPush.ConvolutionMonoidal`, `NonUnitalConvolutionMonoidal`,
  `NonUnitalSymmetricConvolution`: the monoidal structures with the product `⋆`.
* `SSet.almostUnitalSubcategory`: the almost-unital sections.
* `SSet.DiagonalPullPush.μ`: the comparison of the two products.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AdditionalLemmas (edgeClass mapClass)

namespace SSet

/-- The hom-categories of Mathlib's homotopy 2-category `SSet.QCat`, on the 1-morphisms of
the category `SSet.QCat` (2-cells are homotopy classes of natural transformations).
See more: GLC II (Kac–Moody localization and the FLE), §H.4.9, equation (H.21).
Catalogue: rt-con-canonical-right-lax-monoidal-structure-identity-functor-betw. -/
abbrev QCat.instCategoryHom (X Y : QCat.{u}) : Category (X ⟶ Y) := Bicategory.homCategory X Y

attribute [local instance] QCat.instCategoryHom

/-- A *non-unital monoidal structure* on an ∞-category `C`, to first order: a tensor
product `C × C → C` and an invertible natural transformation `(a ⊗ b) ⊗ c → a ⊗ (b ⊗ c)` that obeys
Mac Lane's pentagon rule in the homotopy category of `C`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5.1–H.5.2.
See more: Gaitsgory, Outline of the proof for GL(2), §4.2.3.
Catalogue: rt-con-convolution-monoidal-structure-sections-non-unital-ran-space. -/
structure NonUnitalMonoidalData (C : SSet.{u}) where
  /-- The tensor product `C × C → C`. -/
  tensor : C ⊗ C ⟶ C
  /-- The associator `(a ⊗ b) ⊗ c → a ⊗ (b ⊗ c)`. -/
  associator : Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor)
  invertible : associator.ComponentwiseInvertible
  /-- The two ways from `((a ⊗ b) ⊗ c) ⊗ d` to `a ⊗ (b ⊗ (c ⊗ d))` agree. -/
  pentagon (a b c d : C _⦋0⦌) :
    mapClass tensor (associator.component (a, b, c)) (.id d) ≫
        edgeClass (associator.component (a, tensor.app (op ⦋0⦌) (b, c), d)) ≫
          mapClass tensor (.id a) (associator.component (b, c, d)) =
      edgeClass (associator.component (tensor.app (op ⦋0⦌) (a, b), c, d)) ≫
        edgeClass (associator.component (a, b, tensor.app (op ⦋0⦌) (c, d)))

/-- The *union pull–push situation* over a Ran space: the ∞-category `A` of sections of a
sheaf of categories over `Ran` (or `Ran^untl`), the ∞-category `A₂ = Γ_lax(Ran × Ran, union^* A)`,
the external product `A × A → A₂` (the monoidal operation applied to `x ⊠ y`), and the adjunction
`union_! ⊣ union^!` (for `QCoh(Y)_{Ran}`: `A₂ = QCoh(Y_{Ran} ×_{Ran} (Ran × Ran))`, the external
product `res^*(x ⊠ y)`, and `(id × ∪)_! ⊣ (id × ∪)^!`).
See more: GLC II (Kac–Moody localization and the FLE), §H.4.4–H.4.5.
Catalogue: rt-con-convolution-monoidal-structure-sections-unital-ran-space. -/
structure UnionPullPush where
  /-- The ∞-category of sections over the Ran space. -/
  sections : QCat.{u}
  /-- The ∞-category of sections over `Ran × Ran` of the pullback along `union`. -/
  pairSections : QCat.{u}
  /-- The external product `(x, y) ↦ x ⊠ y`, followed by the monoidal operation. -/
  external : sections.obj ⊗ sections.obj ⟶ pairSections.obj
  /-- `union^!`. -/
  unionPull : sections ⟶ pairSections
  /-- `union_!`. -/
  unionPush : pairSections ⟶ sections
  /-- The adjunction `union_! ⊣ union^!` in `SSet.QCat`. -/
  unionAdj : Bicategory.Adjunction unionPush unionPull

namespace UnionPullPush

/-- The *convolution product* `x ⋆ y = union_!(x ⊠ y)`, the composite
`A × A → Γ_lax(Ran × Ran, union^* A) → A`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.4–H.4.5.
Catalogue: rt-con-convolution-monoidal-structure-sections-unital-ran-space. -/
noncomputable def convolution (D : UnionPullPush.{u}) :
    D.sections.obj ⊗ D.sections.obj ⟶ D.sections.obj :=
  D.external ≫ D.unionPush.hom

/-- The *convolution monoidal structure* `A⋆_{Ran^untl}` on sections over the unital Ran space: a
(unital) monoidal structure whose tensor product is the convolution `x ⋆ y = union_!(x ⊠ y)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.4–H.4.5.
Catalogue: rt-con-convolution-monoidal-structure-sections-unital-ran-space. -/
structure ConvolutionMonoidal (D : UnionPullPush.{u}) extends MonoidalData D.sections.obj where
  tensor_eq : tensor = D.convolution

/-- The *convolution monoidal structure* `A⋆_Ran` on sections over the non-unital Ran space
(`union : Ran × Ran → Ran` pseudo-proper, `D` restricted along `t : Ran → Ran^untl`): a non-unital
monoidal structure whose tensor product is the convolution `x ⋆ y = union_!(x ⊠ y)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5.1–H.5.2.
Catalogue: rt-con-convolution-monoidal-structure-sections-non-unital-ran-space. -/
structure NonUnitalConvolutionMonoidal (D : UnionPullPush.{u})
    extends NonUnitalMonoidalData D.sections.obj where
  tensor_eq : tensor = D.convolution

/-- The *non-unital symmetric monoidal structure* on `QCoh(Y)_{Ran(X)}`, for `D` the pull–push
situation of `id × ∪`: the product is `(id × ∪)_! ∘ res^*` applied to `x ⊠ y`, with an invertible
braiding `y ⋆ x → x ⋆ y` that obeys the hexagon and is its own inverse, up to homotopy.
See more: Gaitsgory, Outline of the proof for GL(2), §4.2.3.
Catalogue: rt-con-non-unital-symmetric-monoidal-structure-qcoh-ran. -/
structure NonUnitalSymmetricConvolution (D : UnionPullPush.{u})
    extends D.NonUnitalConvolutionMonoidal where
  /-- The braiding `β_{x,y} : y ⋆ x → x ⋆ y`. -/
  braiding : Homotopy (lift (snd _ _) (fst _ _) ≫ tensor) tensor
  braiding_invertible : braiding.ComponentwiseInvertible
  /-- The hexagon and the symmetry of the braiding. -/
  braiding_laws : ComplementaryLemmas.BraidingLaws associator braiding

end UnionPullPush

/-- The *almost-unital subcategory* `A^{almost-untl}_Ran ⊂ A_Ran`: the full sub-∞-category on the
colimit closure of the vertices equivalent to some `t^!(b)`, for `t^! : A_{Ran^untl} → A_Ran`.
See more: GLC II (Kac–Moody localization and the FLE), §H.5.7.
Catalogue: rt-con-almost-unital-subcategory-sections-non-unital-ran-space. -/
def almostUnitalSubcategory {Au A : SSet.{u}} (t : Au ⟶ A) : A.Subcomplex :=
  A.fullSubcomplex (ColimitClosure A fun a =>
    ∃ (b : Au _⦋0⦌) (e : Edge (t.app _ b) a), Nonempty e.InvStruct)

/-- The union pull–push situation over `Ran^untl` together with the diagonal
`Δ : Ran^untl → Ran^untl × Ran^untl`: an adjunction `Δ_! ⊣ Δ^!` and the identification
`union_! ∘ Δ_! ≃ (union ∘ Δ)_! = id`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.9, equation (H.21).
Catalogue: rt-con-canonical-right-lax-monoidal-structure-identity-functor-betw. -/
structure DiagonalPullPush extends UnionPullPush.{u} where
  /-- `Δ^!`. -/
  diagPull : pairSections ⟶ sections
  /-- `Δ_!`. -/
  diagPush : sections ⟶ pairSections
  /-- The adjunction `Δ_! ⊣ Δ^!` in `SSet.QCat`. -/
  diagAdj : Bicategory.Adjunction diagPush diagPull
  /-- `union_! ∘ Δ_! ≃ id`, from `union ∘ Δ = id`. -/
  unionDiag : diagPush ≫ unionPush ≅ 𝟙 sections

namespace DiagonalPullPush

/-- The *pointwise product* `x ⊗! y = Δ^!(x ⊠ y)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.9, equation (H.21).
Catalogue: rt-con-canonical-right-lax-monoidal-structure-identity-functor-betw. -/
noncomputable def pointwise (D : DiagonalPullPush.{u}) :
    D.sections.obj ⊗ D.sections.obj ⟶ D.sections.obj :=
  D.external ≫ D.diagPull.hom

/-- The *canonical right-lax monoidal structure* (H.21) on `id : A⋆_{Ran^untl} → A⊗!_{Ran^untl}`:
the 2-cell `Δ^! ≃ union_! ∘ Δ_! ∘ Δ^! → union_!` (counit of `Δ_! ⊣ Δ^!`), whose value on `x ⊠ y`
is the structure map `x ⊗! y → x ⋆ y`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.9, equation (H.21).
Catalogue: rt-con-canonical-right-lax-monoidal-structure-identity-functor-betw. -/
noncomputable def convolutionComparison (D : DiagonalPullPush.{u}) :
    D.diagPull ⟶ D.unionPush :=
  (Bicategory.rightUnitor D.diagPull).inv ≫
    Bicategory.whiskerLeft D.diagPull D.unionDiag.inv ≫
    (Bicategory.associator D.diagPull D.diagPush D.unionPush).inv ≫
    Bicategory.whiskerRight D.diagAdj.counit D.unionPush ≫
    (Bicategory.leftUnitor D.unionPush).hom

/-- The *right-lax structure maps* `μ_{x,y} : x ⊗! y → x ⋆ y` of (H.21) on
`id : A⋆_{Ran^untl} → A⊗!_{Ran^untl}`, natural in `(x, y)`: the comparison `Δ^! ⟶ union_!`
whiskered by the external product `A × A → A₂`, a morphism from `pointwise` to `convolution` in
`ho(Fun(A × A, A))`.
See more: GLC II (Kac–Moody localization and the FLE), §H.4.9, equation (H.21).
Catalogue: rt-con-canonical-right-lax-monoidal-structure-identity-functor-betw. -/
noncomputable def μ (D : DiagonalPullPush.{u}) :
    (hoFunctor.obj.equiv ((ihom (D.sections.obj ⊗ D.sections.obj)).obj D.sections.obj)).symm
        (SimplicialCategory.homEquiv' _ _ D.pointwise) ⟶
      (hoFunctor.obj.equiv ((ihom (D.sections.obj ⊗ D.sections.obj)).obj D.sections.obj)).symm
        (SimplicialCategory.homEquiv' _ _ D.convolution) :=
  (hoFunctor.map ((MonoidalClosed.pre D.external).app D.sections.obj)).toFunctor.map
    (CatEnrichedOrdinary.Hom.base D.convolutionComparison)

end DiagonalPullPush

end SSet
