import Canon.AlgebraicGeometry.RanSpace.Crystal
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Cat.Limit
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat

universe w v₂ u₂ v u u'
open CategoryTheory Limits Opposite MonoidalCategory Simplicial
noncomputable section

namespace AlgebraicGeometry.Prestack
open AffineScheme
variable (B : Scheme.{u})

/-- `(S, σ) ↦ (S_red, S_red ↪ S → B)` on affine schemes over `B`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.1.8.
Catalogue: rt-def-de-rham-space-de-rham-prestack. -/
def AffineOver.reduction : AffineOver B ⥤ AffineOver B where
  obj S := CostructuredArrow.mk (forgetToScheme.map (fromReduction.app S.left) ≫ S.hom)
  map g := CostructuredArrow.homMk (AffineScheme.reduction.map g.left) (by
    change forgetToScheme.map (AffineScheme.reduction.map g.left) ≫
      forgetToScheme.map (fromReduction.app _) ≫ _ = forgetToScheme.map (fromReduction.app _) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, fromReduction.naturality g.left, Functor.map_comp,
      Category.assoc, Functor.id_map, CostructuredArrow.w])
  map_id S := CostructuredArrow.hom_ext _ _ (AffineScheme.reduction.map_id S.left)
  map_comp f g := CostructuredArrow.hom_ext _ _ (AffineScheme.reduction.map_comp f.left g.left)

/-- The de Rham prestack `Y_dR(S) := Y(S_red)` over `B`, functorial in `Y` (`C = Cat`: categorical).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.1.8.
Catalogue: rt-def-de-rham-space-de-rham-prestack. -/
def deRhamOver (C : Type u') [Category.{v} C] :
    ((AffineOver B)ᵒᵖ ⥤ C) ⥤ ((AffineOver B)ᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (AffineOver.reduction B).op

/-- `Sch^proper_B`, the category of schemes proper over `B`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.24.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
abbrev ProperScheme : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Z : Over B => IsProper Z.hom

/-- The functor of points `Z ↦ ((S, σ) ↦ Maps_B(S, Z))` of schemes over `B`, `Sch_B ↪ PreStk_B`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
def overPoints : Over B ⥤ (AffineOver B)ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (CostructuredArrow.pre forgetToScheme (𝟭 _) B :
    AffineOver B ⥤ Over B).op

/-- `Sch^proper_B ↪ PreStk_B`, values lifted to `Type (u + 1)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
def properPoints : ProperScheme B ⥤ (AffineOver B)ᵒᵖ ⥤ Type (u + 1) :=
  ObjectProperty.ι _ ⋙ overPoints B ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1}

/-- `PreStk^{ps-proper}_B := Funct((Sch^proper_B)ᵒᵖ, Spc)`, with sets (in `Type (u + 1)`).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.24.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
abbrev PseudoProperPrestack : Type (u + 2) := (ProperScheme B)ᵒᵖ ⥤ Type (u + 1)

/-- (C.13): the colimit-preserving extension `PreStk^{ps-proper} → PreStk` of `Sch^proper ↪ PreStk`,
`F ↦ colim_{Z → F} Z` (the left Kan extension along Yoneda).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
abbrev PseudoProperPrestack.realization :
    PseudoProperPrestack B ⥤ (AffineOver B)ᵒᵖ ⥤ Type (u + 1) :=
  uliftYoneda.{u + 1}.leftKanExtension (properPoints B)

/-- A prestack `Y` over `B` is *pseudo-proper* (relative to `B`): it is a colimit in `PreStk` of
schemes proper over `B`, i.e. in the essential image of (C.13).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.24.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
def IsPseudoProper : ObjectProperty ((AffineOver B)ᵒᵖ ⥤ Type u) :=
  fun Y => (PseudoProperPrestack.realization B).essImage (Y ⋙ uliftFunctor.{u + 1})

/-- `Mor_•(Y)`: `[n] ↦ (S ↦ ` strings of `n` composable arrows of `Y(S)`), the nerve of `Y`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
Catalogue: rt-def-pseudo-proper-prestack. -/
def morPrestack (Y : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u}) :
    SimplexCategoryᵒᵖ ⥤ (AffineOver B)ᵒᵖ ⥤ Type u :=
  Functor.flip (Y ⋙ nerveFunctor : (AffineOver B)ᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type u)

/-- `CatPreStk^{ps-proper}_B := Funct((Sch^proper_B)ᵒᵖ, Cat)`, category-valued presheaves on
`Sch^proper_B` (categories stand in for `∞`-categories, as sets do for spaces).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.24.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
abbrev PseudoProperCatPrestack : Type (u + 2) := (ProperScheme B)ᵒᵖ ⥤ Cat.{u + 1, u + 1}

/-- `CatPreStk^{ps-proper} → Fun(Δᵒᵖ, PreStk^{ps-proper})`, `M ↦ ([n] ↦ (Z ↦ Mor_n(M(Z))))`:
the nerve of `M`, levelwise.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
def PseudoProperCatPrestack.toSimplicial :
    PseudoProperCatPrestack B ⥤ SimplexCategoryᵒᵖ ⥤ PseudoProperPrestack B :=
  (Functor.whiskeringRight _ _ _).obj nerveFunctor.{u + 1, u + 1} ⋙ flipFunctor _ _ _

/-- A categorical prestack `Y` is *pseudo-proper*: `Mor_•(Y)`, with its simplicial maps, lifts
along (C.13) to the nerve of an object `M` of `CatPreStk^{ps-proper}`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.24.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
def IsPseudoProperCategorical : ObjectProperty ((AffineOver B)ᵒᵖ ⥤ Cat.{u, u}) :=
  fun Y => ∃ M : PseudoProperCatPrestack B,
    Nonempty ((PseudoProperCatPrestack.toSimplicial B).obj M ⋙ PseudoProperPrestack.realization B ≅
      morPrestack B Y ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1})

/-- (C.12): the colimit-preserving functor `CatPreStk^{ps-proper} → CatPreStk`: the nerve, then
(C.13) levelwise, then the homotopy category of the resulting simplicial set at each `S`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.1, C.4.3.
Catalogue: rt-def-pseudo-proper-prestack, rt-def-pseudo-properness-relative-base-scheme. -/
def PseudoProperCatPrestack.realization :
    PseudoProperCatPrestack B ⥤ (AffineOver B)ᵒᵖ ⥤ Cat.{u + 1, u + 1} :=
  PseudoProperCatPrestack.toSimplicial B ⋙
    (Functor.whiskeringRight _ _ _).obj (PseudoProperPrestack.realization B) ⋙
    flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.hoFunctor.{u + 1}

variable {𝒜 : Type u'} [Category.{v} 𝒜] {Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{w, w}}

/-- `C ↦ Fun(Δ¹, C) = Arrow C` on categories.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.19.
Catalogue: rt-con-slice-categorical-prestack-y-2-f-attached-map-f-y1-y2. -/
def arrowCat : Cat.{w, w} ⥤ Cat.{w, w} where
  obj C := Cat.of (Arrow C)
  map F := F.toFunctor.mapArrow.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The slice `Y_{2,f/} = Y₁ ×_{Y₂} Y₂^{Δ¹}` of `f : Y₁ → Y₂`: `(y₁, y₂, f(y₁) → y₂)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.19.
Catalogue: rt-con-slice-categorical-prestack-y-2-f-attached-map-f-y1-y2. -/
def slice (f : Y₁ ⟶ Y₂) : 𝒜ᵒᵖ ⥤ Cat.{w, w} :=
  pullback f (Functor.whiskerLeft Y₂
    ({ app C := (Arrow.leftFunc (C := C)).toCatHom } : arrowCat ⟶ 𝟭 _) ≫ Y₂.rightUnitor.hom)

/-- `pr_f : Y_{2,f/} → Y₁`, `(y₁, y₂, f(y₁) → y₂) ↦ y₁`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.19.
Catalogue: rt-con-slice-categorical-prestack-y-2-f-attached-map-f-y1-y2. -/
def slice.proj (f : Y₁ ⟶ Y₂) : slice f ⟶ Y₁ := pullback.fst _ _

/-- `f̃ : Y_{2,f/} → Y₂`, `(y₁, y₂, f(y₁) → y₂) ↦ y₂`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.19.
Catalogue: rt-con-slice-categorical-prestack-y-2-f-attached-map-f-y1-y2. -/
def slice.tgt (f : Y₁ ⟶ Y₂) : slice f ⟶ Y₂ :=
  pullback.snd _ _ ≫ Functor.whiskerLeft Y₂
    ({ app C := (Arrow.rightFunc (C := C)).toCatHom } : arrowCat ⟶ 𝟭 _) ≫ Y₂.rightUnitor.hom

/-- The mapping prestack `Maps(X, Y)(S) = Maps(S × X, Y)`: a map gives a functor
`(S × X)(T) → Y(T)` for every `T`, natural in `T` up to coherent isomorphism.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and GLC, §B.1.3, unnumbered.
Catalogue: rt-def-bun-g-locsys-g-mapping-prestacks. -/
def mappingPrestack (X : 𝒜ᵒᵖ ⥤ Cat.{v, v}) (Y : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}) : 𝒜ᵒᵖ ⥤ Cat :=
  (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj typeToCat ⋙ tensorRight X).op ⋙ dmodFunctor Y

/-- `Bun_G(X) := Maps(X, pt/G)`, for `BG` the classifying stack `pt/G`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and GLC, §B.1.3, unnumbered.
Catalogue: rt-def-bun-g-locsys-g-mapping-prestacks. -/
abbrev bunG (X : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u}) (BG : (AffineOver B)ᵒᵖ ⥤ Cat.{v₂, u₂}) :=
  mappingPrestack X BG

end AlgebraicGeometry.Prestack

namespace AlgebraicGeometry
open Prestack

variable {B : Scheme.{u}} (D : (AffineOver B)ᵒᵖ ⥤ Cat.{v₂, u₂})

/-- `D-mod(−)` on `CatPreStk^{ps-proper}`: a presheaf of categories `M` on the schemes proper over
`B` has `D-mod(M) := D-mod(Y)`, for `Y` the categorical prestack that (C.12) attaches to `M`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
def dmodPseudoProper : (PseudoProperCatPrestack B)ᵒᵖ ⥤ Cat :=
  (PseudoProperCatPrestack.realization B).op ⋙ dmodFunctor D

/-- `CrystCat(−)` on `CatPreStk^{ps-proper}`: a presheaf of categories `M` on the schemes proper
over `B` has `CrystCat(M) := CrystCat(Y)`, for `Y` the categorical prestack that (C.12) attaches
to `M`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
def crystCatPseudoProper [∀ S : (AffineOver B)ᵒᵖ, MonoidalCategory (D.obj S)]
    [∀ {S S' : (AffineOver B)ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal] :
    (PseudoProperCatPrestack B)ᵒᵖ ⥤ Cat :=
  (PseudoProperCatPrestack.realization B).op ⋙ crystCatFunctor D

end AlgebraicGeometry

/-- A simplicial object `S^●` is a *groupoid object* (Lurie, HTT 6.1.2.7): for every partition
`[n] = S ∪ S'` with `S ∩ S' = {s}`, `S^n → S^S ×_{S^{s}} S^{S'}` is an isomorphism (a pullback).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.3, unnumbered.
Catalogue: rt-con-stackification-geometric-realization-groupoid-object-prestk. -/
def CategoryTheory.SimplicialObject.IsGroupoidObject {C : Type u'} [Category.{v} C]
    (X : SimplicialObject C) : Prop :=
  ∀ ⦃n k l : ℕ⦄ (a : ⦋k⦌ ⟶ ⦋n⦌) (b : ⦋l⦌ ⟶ ⦋n⦌) (i : Fin (k + 1)) (j : Fin (l + 1)),
    Mono a → Mono b → Set.range a.toOrderHom ∪ Set.range b.toOrderHom = Set.univ →
    Set.range a.toOrderHom ∩ Set.range b.toOrderHom = {a.toOrderHom i} →
    a.toOrderHom i = b.toOrderHom j →
    IsPullback (X.map a.op) (X.map b.op) (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op)
