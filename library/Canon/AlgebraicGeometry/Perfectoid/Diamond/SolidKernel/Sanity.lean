import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Kernels
import Canon.Lemmas.ComplementaryLemmas.KernelComposition.Functors
import Canon.Lemmas.ComplementaryLemmas.PointSheaves.Kernels
import Canon.Lemmas.ComplementaryLemmas.PointSheaves.OnePoint
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Dual.Lemmas

universe w t t' u v u₂ v₂ u₃ v₃

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory ZeroObject

namespace AlgebraicGeometry.Perfectoid.PerfdData.KernelModel

open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductProj13)

/-- The empty site. -/
def emptyData : PerfdData.{0, 0, 0} (Discrete PEmpty.{1}) where
  space := (Functor.const _).obj (TopCat.of PEmpty)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding {X} := isEmptyElim X.as
  compactSpace {X} := isEmptyElim X.as
  exists_point {X} := isEmptyElim X.as

/-- Every map of the empty site is smooth. -/
def allSmooth : CohomologicalSmoothness (Discrete PEmpty.{1}) where
  IsSmooth _ := True
  isSmooth_of_isIso _ := trivial
  isSmooth_comp _ _ _ _ := trivial
  isSmooth_pullback_snd _ _ _ := trivial

/-- The coefficients, the discrete monoidal category of `Perm (Fin 3)`. -/
abbrev M3 := Discrete (Equiv.Perm (Fin 3))

/-- The constant coefficient system `D X = M3` on the empty site, every functor the
identity. -/
def constSheafTheory : emptyData.SheafTheory allSmooth fun _ => M3 where
  pullback _ := 𝟭 _
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pushforward _ := 𝟭 _
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 _
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 _)
  supportedIso _ := (Functor.leftUnitor _).symm
  supported_map _ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Iso.symm_hom, Adjunction.id_counit,
      Category.comp_id, Category.id_comp]
  shriek _ _ := 𝟭 _
  shriekComp _ _ _ _ _ _ _ := (Functor.leftUnitor _).symm

variable (S : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0})

/-- `C_{S,■}` on the empty site: `f^* = id` has a left adjoint. -/
def solidModel : SolidKernels constSheafTheory S where
  isRightAdjoint _ := ⟨_, ⟨Adjunction.id⟩⟩

variable (X Y Z : Over S)

/-- Convolution is `π₁₃(π₁₂^*A ⊗ π₂₃^*B)` in this order: with `π = id` and `A = (0 1)`,
`B = (1 2)`, `A ⋆ B = (0 1)(1 2)` sends `0 ↦ 1` (the opposite order sends `0 ↦ 2`).
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem convolution_apply :
    ((constSheafTheory.convolution (X := X) (Y := Y) (Z := Z) (𝟭 M3)).obj
      (⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩)).as 0 = 1 :=
  rfl

/-- The kernel functor is `B ↦ Rπ₂!(A ⊗ π₁^*B)` in this order: for `A = (0 1)`, `B = (1 2)` and
`Rπ₂! =` left multiplication by `(1 2)` the value `(1 2)(0 1)(1 2)` sends `0 ↦ 2`
(`Rπ₂!(π₁^*B ⊗ A)` sends `0 ↦ 1`).
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem kernelFunctor_apply :
    ((constSheafTheory.kernelFunctor (X := X) (Y := Y)
      (Discrete.functor fun x => ⟨Equiv.swap 1 2 * x⟩) ⟨Equiv.swap 0 1⟩).obj
        ⟨Equiv.swap 1 2⟩).as 0 = 2 :=
  rfl

/-- `f_♮`, the left adjoint of `f^* = id`, is the identity on objects.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem solidModel_natural_obj {X' Y' : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0}} (f : X' ⟶ Y')
    (x : M3) : ((solidModel S).natural f).obj x = x := by
  have := (solidModel S).isRightAdjoint f
  exact Discrete.ext (Discrete.eq_of_hom
    (((Adjunction.ofIsRightAdjoint (constSheafTheory.pullback f)).leftAdjointUniq
      Adjunction.id).hom.app x))

/-- Test for `C_{S,■}`: `A ⋆ B = p₁₃♮(p₁₂^*A ⊗ p₂₃^*B) = (0 1)(1 2)` sends `0 ↦ 1`.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem solid_comp_apply
    (X Y Z : ObjectProperty.FullSubcategory fun X : Over S => IsRelativelyZeroTruncated X.hom) :
    (((solidModel S).comp X Y Z).obj (⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩)).as 0 = 1 := by
  change (((solidModel S).natural
    (fiberProductProj13 X.obj.hom Y.obj.hom Z.obj.hom)).obj
    ((⟨Equiv.swap 0 1⟩ : M3) ⊗ ⟨Equiv.swap 1 2⟩)).as 0 = 1
  rw [solidModel_natural_obj]
  decide

/-- The identity 1-morphism of `C_{S,■}` is `Δ_♮Λ`, here the unit `1` (on the empty site
`f_♮ = id`; `isZero_entry_solid_id` separates `Δ_♮Λ` from `Λ`).
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem solid_id_eq
    (X : ObjectProperty.FullSubcategory fun X : Over S => IsRelativelyZeroTruncated X.hom) :
    (solidModel S).id X = 𝟙_ M3 :=
  solidModel_natural_obj S _ _

/-- The point base `S = *` on the empty site. -/
abbrev ptBase : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- Degenerate `C_{S,■}`: the empty site, `S = *`, `D X = M3`, `f^* = id = f_♮`. -/
def solidModelPt : SolidKernels constSheafTheory ptBase :=
  solidModel ptBase

end AlgebraicGeometry.Perfectoid.PerfdData.KernelModel

namespace AlgebraicGeometry.Perfectoid.PerfdData.ZeroTruncatedModel

/-- `ℤ/2`, the group of the classifying stack `BG`. -/
abbrev G2 := Multiplicative (ZMod 2)

/-- The point, as a constant presheaf of categories over a one-object site. -/
abbrev pt : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- The classifying stack `BG` of `G = ℤ/2`, as a constant presheaf of categories. -/
abbrev classifying : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (SingleObj G2))

/-- The point `pt → BG` of `BG`: its fibre is `G`, a set, so it is relatively `0`-truncated.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem isRelativelyZeroTruncated_point :
    IsRelativelyZeroTruncated ((Functor.const _).map
      (Functor.fromPUnit (SingleObj.star G2)).toCatHom : pt ⟶ classifying) := fun _ =>
  ⟨fun {_ _} φ ψ _ => by
    rcases φ with ⟨⟨h⟩⟩
    rcases ψ with ⟨⟨h'⟩⟩
    rfl⟩

/-- The structure map `BG → pt`, `G ≠ 1`, is not relatively `0`-truncated (its fibre is `BG`).
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem not_isRelativelyZeroTruncated_classifying :
    ¬ IsRelativelyZeroTruncated ((Functor.const _).map
      (Functor.star (SingleObj G2)).toCatHom : classifying ⟶ pt) := by
  intro h
  have e : (1 : G2) = Multiplicative.ofAdd 1 :=
    (h (op ⟨PUnit.unit⟩)).map_injective (X := SingleObj.star G2) (Y := SingleObj.star G2) rfl
  exact absurd e (by decide)

end AlgebraicGeometry.Perfectoid.PerfdData.ZeroTruncatedModel

namespace AlgebraicGeometry.Perfectoid.PerfdData.FiberProductModel

open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd isosCat isosCatEnds
  isoCatIdFunctor isoCatTrans isosCatIdNat isosCatMap isosCatTrans fiberProductLiftOfIso
  fiberProductDiag fiberProductProj13)
open Limits.CategoricalPullback

section General

variable {C : Type u} [Category.{v} C]

/-- The identity isomorphisms of `S` go from `a` to `a`. -/
theorem isosCatIdNat_isosCatEnds (S : Cᵒᵖ ⥤ Cat.{v, v}) :
    isosCatIdNat S ≫ S.isosCatEnds = prod.lift (𝟙 S) (𝟙 S) := by
  apply prod.hom_ext <;>
  · simp only [isosCatEnds, Category.assoc, prod.lift_fst, prod.lift_snd]
    rfl

variable {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S) (a : W ⟶ X) (b : W ⟶ Y)
  (c : W ⟶ S.isosCat) (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g))

/-- The first projection of a lift `(a, b, c)` into `X ×_S Y` is `a`. -/
theorem fiberProductLiftOfIso_fst :
    fiberProductLiftOfIso f g a b c hc ≫ fiberProductFst f g = a := by
  rw [fiberProductLiftOfIso, fiberProductFst, pullback.lift_snd_assoc, prod.lift_fst]

/-- The second projection of a lift `(a, b, c)` into `X ×_S Y` is `b`. -/
theorem fiberProductLiftOfIso_snd :
    fiberProductLiftOfIso f g a b c hc ≫ fiberProductSnd f g = b := by
  rw [fiberProductLiftOfIso, fiberProductSnd, pullback.lift_snd_assoc, prod.lift_snd]

/-- The isomorphism of a lift `(a, b, c)` into `X ×_S Y` is `c`. -/
theorem fiberProductLiftOfIso_iso :
    fiberProductLiftOfIso f g a b c hc ≫ pullback.fst S.isosCatEnds (prod.map f g) = c :=
  pullback.lift_fst _ _ _

/-- `Δ` is a section of the first projection. -/
theorem fiberProductDiag_fst : fiberProductDiag f ≫ fiberProductFst f f = 𝟙 X :=
  fiberProductLiftOfIso_fst ..

/-- `Δ` is a section of the second projection. -/
theorem fiberProductDiag_snd : fiberProductDiag f ≫ fiberProductSnd f f = 𝟙 X :=
  fiberProductLiftOfIso_snd ..

end General

/-- `ℤ/3`, the group of the classifying stack `BG`. -/
abbrev G3 := Multiplicative (ZMod 3)

/-- The generator of `ℤ/3`. -/
abbrev g3 : G3 := Multiplicative.ofAdd 1

/-- `g3` as an automorphism of the object of `BG`. -/
abbrev isoG (g : G3) : SingleObj.star G3 ≅ SingleObj.star G3 :=
  asIso (show SingleObj.star G3 ⟶ SingleObj.star G3 from g)

/-- The one object of the one-point site. -/
abbrev T0 : (Discrete PUnit.{1})ᵒᵖ := op ⟨⟨⟩⟩

/-- The point, over the one-point site. -/
abbrev pt : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- The classifying stack `BG`, `G = ℤ/3`, over the one-point site. -/
abbrev bg : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (SingleObj G3))

/-- The point `pt → BG`. -/
abbrev star : pt ⟶ bg :=
  (Functor.const _).map (Functor.fromPUnit (SingleObj.star G3)).toCatHom

/-- The constant family of isomorphisms of `BG` at `g`. -/
def constIso (g : G3) : pt ⟶ bg.isosCat where
  app _ := (Functor.fromPUnit (⟨SingleObj.star G3, SingleObj.star G3, isoG g⟩ :
    (𝟭 (SingleObj G3)) ⊡ (𝟭 (SingleObj G3)))).toCatHom
  naturality _ _ _ := rfl

/-- The isomorphism component, an element of `G`, of an object of `BG.isosCat`. -/
abbrev isoVal (y : (𝟭 (SingleObj G3)) ⊡ (𝟭 (SingleObj G3))) : G3 := y.iso.hom

/-- Every family of isomorphisms of `BG` over the point has matching ends. -/
theorem constIso_ends (g g' : G3) :
    constIso g ≫ bg.isosCatEnds ≫ prod.snd = constIso g' ≫ bg.isosCatEnds ≫ prod.fst := by
  simp only [isosCatEnds, prod.lift_snd, prod.lift_fst]
  rfl

/-- `constIso g` is a family of isomorphisms from `star` to `star`. -/
theorem constIso_isosCatEnds (g : G3) :
    constIso g ≫ bg.isosCatEnds = prod.lift (𝟙 pt ≫ star) (𝟙 pt ≫ star) := by
  apply prod.hom_ext <;>
  · simp only [isosCatEnds, Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp]
    rfl

/-- The point `(*, *, g)` of `pt ×_{BG} pt = G`. -/
def liftG (g : G3) : pt ⟶ fiberProduct star star :=
  fiberProductLiftOfIso star star (𝟙 pt) (𝟙 pt) (constIso g) (constIso_isosCatEnds g)

/-- Agreement: `isoCatIdFunctor` is Mathlib's lift into the categorical pullback of the identity
square `(𝟭, 𝟭, 𝟙)`, on `BG`, `G = ℤ/3`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isoCatIdFunctor_eq_toFunctorToCategoricalPullback :
    isoCatIdFunctor (SingleObj G3) =
      (CatCommSqOver.toFunctorToCategoricalPullback (𝟭 (SingleObj G3)) (𝟭 (SingleObj G3))
        (SingleObj G3)).obj ⟨𝟭 _, 𝟭 _, Iso.refl _⟩ :=
  rfl

/-- The identity isomorphism of the object of `BG` is `1`; catches an ⸢identity⸣ that
picks some automorphism (a generator) of `a`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isoCatIdFunctor_apply :
    isoVal ((isoCatIdFunctor (SingleObj G3)).obj (SingleObj.star G3)) = 1 :=
  rfl

/-- `g ∘ g = g²`: the composite of `(*, *, g3)` with itself is `g3²`; catches a composite
that drops a factor (`g3`) or both (`1`).
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isoCatTrans_apply :
    isoVal ((isoCatTrans (Functor.fromPUnit (⟨SingleObj.star G3, SingleObj.star G3, isoG g3⟩ :
      (𝟭 (SingleObj G3)) ⊡ (𝟭 (SingleObj G3))))
      (Functor.fromPUnit ⟨SingleObj.star G3, SingleObj.star G3, isoG g3⟩) rfl).obj ⟨⟨⟩⟩) =
      Multiplicative.ofAdd 2 :=
  rfl

/-- The identity isomorphisms of `BG` are `1`, not a generator.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isosCatIdNat_apply :
    isoVal (((isosCatIdNat bg).app T0).toFunctor.obj (SingleObj.star G3)) = 1 :=
  rfl

/-- `g ↦ g²`, as a map `BG → BG`, sends the isomorphism `g3` to `g3²`; catches a map
on isomorphisms that keeps the ends but forgets to apply `g` to the isomorphism.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isosCatMap_apply :
    isoVal (((isosCatMap ((Functor.const _).map
      (SingleObj.mapHom G3 G3 (powMonoidHom 2)).toCatHom : bg ⟶ bg)).app T0).toFunctor.obj
        ⟨SingleObj.star G3, SingleObj.star G3, isoG g3⟩) = Multiplicative.ofAdd 2 :=
  rfl

/-- The composite of the constant families `g3` and `g3` is `g3²`, not `g3` or `1`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isosCatTrans_apply :
    isoVal (((isosCatTrans (constIso g3) (constIso g3) (constIso_ends g3 g3)).app T0).toFunctor.obj
      (⟨⟨⟩⟩ : Discrete PUnit.{1})) = Multiplicative.ofAdd 2 :=
  rfl

/-- The lift `(*, *, g3)` into `pt ×_{BG} pt` carries the isomorphism `g3`; catches a
lift that records only the two components `a`, `b`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem fiberProductLiftOfIso_apply :
    isoVal (((liftG g3 ≫ pullback.fst bg.isosCatEnds (prod.map star star)).app T0).toFunctor.obj
      (⟨⟨⟩⟩ : Discrete PUnit.{1})) = g3 := by
  rw [liftG, fiberProductLiftOfIso_iso]
  rfl

/-- Agreement: `fiberProductLiftOfIso` is Mathlib's `pullback.lift` of the isomorphism and the
pair, at the point `(*, *, g3)` of `pt ×_{BG} pt`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem fiberProductLiftOfIso_eq_pullback_lift :
    liftG g3 = pullback.lift (constIso g3) (prod.lift (𝟙 pt) (𝟙 pt))
      (by rw [constIso_isosCatEnds]; apply prod.hom_ext <;> simp only [prod.lift_map]) :=
  rfl

/-- `Δ : pt → pt ×_{BG} pt` is the point `(*, *, 1)`, not `(*, *, g3)`; catches a
diagonal pinned only by its two projections (`liftG_ne_fiberProductDiag`).
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f,
nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem fiberProductDiag_apply :
    isoVal (((fiberProductDiag star ≫ pullback.fst bg.isosCatEnds (prod.map star star)).app
      T0).toFunctor.obj (⟨⟨⟩⟩ : Discrete PUnit.{1})) = 1 := by
  rw [fiberProductDiag, fiberProductLiftOfIso_iso]
  rfl

/-- The point `(*, *, g3)` is a section of both projections `pt ×_{BG} pt → pt`, as `Δ` is, and
is not `Δ`: the projection laws alone do not determine `Δ`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem liftG_ne_fiberProductDiag :
    liftG g3 ≫ fiberProductFst star star = 𝟙 pt ∧ liftG g3 ≫ fiberProductSnd star star = 𝟙 pt ∧
      liftG g3 ≠ fiberProductDiag star := by
  refine ⟨fiberProductLiftOfIso_fst .., fiberProductLiftOfIso_snd .., fun h => ?_⟩
  have e := fiberProductLiftOfIso_apply
  rw [h, fiberProductDiag_apply] at e
  exact absurd e (by decide)

/-- The point `((*, *, g3), (*, *, g3), 1)` of `pt ×_{BG} pt ×_{BG} pt`. -/
def tripleG : pt ⟶ fiberProduct (fiberProductSnd star star) (fiberProductFst star star) :=
  fiberProductLiftOfIso _ _ (liftG g3) (liftG g3) (isosCatIdNat pt) (by
    rw [isosCatIdNat_isosCatEnds, liftG, fiberProductLiftOfIso_snd, fiberProductLiftOfIso_fst])

/-- `π₁₃((*, *, g3), (*, *, g3), 1) = (*, *, g3 · 1 · g3) = (*, *, g3²)`; dropping either
factor, or the identity isomorphism, gives `g3` or `1`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f,
nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem fiberProductProj13_apply :
    isoVal (((tripleG ≫ fiberProductProj13 star star star ≫
      pullback.fst bg.isosCatEnds (prod.map star star)).app T0).toFunctor.obj
        (⟨⟨⟩⟩ : Discrete PUnit.{1})) =
      Multiplicative.ofAdd 2 := by
  have e₁ : tripleG ≫ fiberProductFst _ _ ≫ pullback.fst bg.isosCatEnds (prod.map star star) =
      constIso g3 := by
    rw [← Category.assoc, tripleG, fiberProductLiftOfIso_fst, liftG, fiberProductLiftOfIso_iso]
  have e₂ : tripleG ≫ fiberProductSnd _ _ ≫ pullback.fst bg.isosCatEnds (prod.map star star) =
      constIso g3 := by
    rw [← Category.assoc, tripleG, fiberProductLiftOfIso_snd, liftG, fiberProductLiftOfIso_iso]
  have e₃ : tripleG ≫ pullback.fst pt.isosCatEnds
      (prod.map (fiberProductSnd star star) (fiberProductFst star star)) = isosCatIdNat pt := by
    rw [tripleG, fiberProductLiftOfIso_iso]
  simp only [fiberProductProj13, fiberProductLiftOfIso_iso]
  change isoVal (((tripleG ≫ fiberProductSnd _ _ ≫
      pullback.fst bg.isosCatEnds (prod.map star star)).app T0).toFunctor.obj ⟨⟨⟩⟩) * 1 *
    (isoVal ((((tripleG ≫ pullback.fst pt.isosCatEnds
      (prod.map (fiberProductSnd star star) (fiberProductFst star star))) ≫
        isosCatMap star).app T0).toFunctor.obj ⟨⟨⟩⟩) * 1 *
    isoVal (((tripleG ≫ fiberProductFst _ _ ≫
      pullback.fst bg.isosCatEnds (prod.map star star)).app T0).toFunctor.obj ⟨⟨⟩⟩)) = _
  rw [e₁, e₂, e₃]
  rfl

end AlgebraicGeometry.Perfectoid.PerfdData.FiberProductModel

namespace AlgebraicGeometry.Perfectoid.PerfdData.BoolModel

/-- The one-point site as `PerfdData`. -/
def unitData : PerfdData.{0, 0, 0} (Discrete PUnit.{1}) where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := Topology.IsOpenEmbedding.id
  compactSpace _ := inferInstanceAs (CompactSpace PUnit)
  exists_point _ _ x _ _ :=
    ⟨⟨⟨⟩⟩, x, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, rfl, rfl⟩

/-- Every map of the one-point site is smooth. -/
def unitSmooth : CohomologicalSmoothness (Discrete PUnit.{1}) where
  IsSmooth _ := True
  isSmooth_of_isIso _ := trivial
  isSmooth_comp _ _ _ _ := trivial
  isSmooth_pullback_snd _ _ _ := trivial

end AlgebraicGeometry.Perfectoid.PerfdData.BoolModel

namespace ComplementaryLemmas.KernelTests

open CategoryTheory.Functor (fiberProduct fiberProductDiag fiberProductProj13)
open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData
open ComplementaryLemmas.FunctorSheaves ComplementaryLemmas.PointSheaves

section General

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory (D X)]
  {T : P.SheafTheory sm D} (K : CompactifiableKernels T) {S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `RΔ_!Λ ⋆ A ≅ A`, naturally in `A`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_id_comp (X Y : (K.IsAdmissible S).FullSubcategory) :
    Nonempty (Prod.sectR (K.id X) (D (fiberProduct X.obj.hom Y.obj.hom)) ⋙ K.comp X X Y ≅ 𝟭 _) :=
  KernelComposition.nonempty_id_comp K X Y

/-- `A ⋆ RΔ_!Λ ≅ A`, naturally in `A`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_comp_id (X Y : (K.IsAdmissible S).FullSubcategory) :
    Nonempty (Prod.sectL (D (fiberProduct X.obj.hom Y.obj.hom)) (K.id Y) ⋙ K.comp X Y Y ≅ 𝟭 _) :=
  KernelComposition.nonempty_comp_id K X Y

/-- `(A ⋆ B) ⋆ C ≅ A ⋆ (B ⋆ C)`, naturally in the three kernels.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_comp_assoc (X Y Z W : (K.IsAdmissible S).FullSubcategory) :
    Nonempty ((K.comp X Y Z).prod (𝟭 (D (fiberProduct Z.obj.hom W.obj.hom))) ⋙ K.comp X Z W ≅
      prod.associator _ _ _ ⋙ (𝟭 (D (fiberProduct X.obj.hom Y.obj.hom))).prod (K.comp Y Z W) ⋙
        K.comp X Y W) :=
  KernelComposition.nonempty_comp_assoc K X Y Z W

/-- The functor `D(X) → D(X)` with kernel `RΔ_!Λ` is the identity.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_kernelFunctor_id (X : (K.IsAdmissible S).FullSubcategory) :
    Nonempty (T.kernelFunctor (X := X.obj) (Y := X.obj)
      (K.lowerShriek _ (KernelComposition.isCompactifiable_snd K X.property)) (K.id X) ≅ 𝟭 _) :=
  KernelComposition.nonempty_functor_id K X

/-- The functor `D(X) → D(Z)` with kernel `A ⋆ B` is the functor of `A` followed by that of `B`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_kernelFunctor_comp [∀ X, BraidedCategory (D X)]
    {X Y Z : (K.IsAdmissible S).FullSubcategory} (A : D (fiberProduct X.obj.hom Y.obj.hom))
    (B : D (fiberProduct Y.obj.hom Z.obj.hom)) :
    have hX {Y : Over S} := KernelComposition.isCompactifiable_snd K (g := Y.hom) X.property
    have hY := KernelComposition.isCompactifiable_snd K (g := Z.obj.hom) Y.property
    Nonempty (T.kernelFunctor (X := X.obj) (Y := Z.obj) (K.lowerShriek _ hX)
      ((K.comp X Y Z).obj (A, B)) ≅ T.kernelFunctor (X := X.obj) (Y := Y.obj) (K.lowerShriek _ hX) A ⋙
        T.kernelFunctor (X := Y.obj) (Y := Z.obj) (K.lowerShriek _ hY) B) :=
  KernelComposition.nonempty_functor_comp K A B

/-- `Rf_! ≅ Rp_* j_!` for an open part `f = p ∘ j` of a proper map `p`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_lowerShriek_iso {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : F ⋙ typeToCat ⟶ Y)
    (hp : K.IsCompactifiable p) (hp' : ∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t)) (U : Subfunctor F)
    (hU : P.IsOpenSubfunctor U) : Nonempty (K.lowerShriek
      (Functor.whiskerRight U.ι typeToCat ≫ p)
        (K.isCompactifiable_comp (K.isCompactifiable_of_isOpen U hU) hp) ≅
          T.extZero U hU ⋙ T.pushforward p) :=
  KernelComposition.nonempty_lowerShriek_iso K p hp hp' U hU

end General

section Linear

variable {C : Type} [Category.{0} C] {P : PerfdData.{0, 0, 0} C} {sm : CohomologicalSmoothness C}
  {pt : C} (h : IsPoint P pt)

/-- `C_S` for vector spaces on the points of stacks over a site with a point: `Rf_!` is the direct sum
over the fibres, and every set is compactifiable over the point.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem exists_compactifiableKernels :
    ∃ K : CompactifiableKernels (theory P sm h), ∀ I : Type, K.IsCompactifiable (toPoint C I) :=
  ⟨kernels P sm h, fun _ => stabilizerPreserving_whiskerRight pt _⟩

/-- Kernels on sets are matrices of vector spaces, and `(A ⋆ B)_{il} = ⊕_j A_{ij} ⊗ B_{jl}`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_entry_comp {I J L : Type} (A : Sh pt (fiberProduct (toPoint C I) (toPoint C J)))
    (B : Sh pt (fiberProduct (toPoint C J) (toPoint C L))) (i : I) (l : L) :
    Nonempty (entry (((kernels P sm h).comp (setObj h I) (setObj h J) (setObj h L)).obj (A, B)) i l ≅
      ∐ fun j => entry A i j ⊗ entry B j l) :=
  PointSheaves.nonempty_entry_comp P sm h A B i l

/-- The identity kernel of a set is the identity matrix: the unit on the diagonal.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem nonempty_entry_id {I : Type} (i : I) :
    Nonempty (entry ((kernels P sm h).id (setObj h I)) i i ≅ 𝟙_ Vec) :=
  PointSheaves.nonempty_entry_id P sm h i

/-- The identity kernel of a set is the identity matrix: zero outside the diagonal.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isZero_entry_id {I : Type} {i j : I} (hij : i ≠ j) :
    IsZero (entry ((kernels P sm h).id (setObj h I)) i j) :=
  PointSheaves.isZero_entry_id P sm h hij

/-- `Rf_! ≇ Rf_*` for an infinite set over the point: products over infinite fibres do not obey the
projection formula.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isEmpty_lowerShriek_iso_pushforward (K : CompactifiableKernels (theory P sm h)) (I : Type)
    [Infinite I] (hI : K.IsCompactifiable (toPoint C I)) :
    IsEmpty (K.lowerShriek (toPoint C I) hI ≅ (theory P sm h).pushforward (toPoint C I)) :=
  ⟨fun e => (isEmpty_iso_tensorLeft pt I _).false ((Functor.isoWhiskerLeft _ e).symm ≪≫
    (KernelComposition.tensorLeftLowerShriek K (toPoint C I) hI).symm)⟩

/-- `C_{S,■}` for vector spaces on the points of stacks: `f^*` has a left adjoint. -/
def linSolid (S : Cᵒᵖ ⥤ Cat.{0, 0}) : SolidKernels (theory P sm h) S where
  isRightAdjoint _ := ⟨_, ⟨pushAdj Vec _⟩⟩

/-- `f_♮` is the direct sum over the fibres.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem nonempty_natural_iso {X Y S : Cᵒᵖ ⥤ Cat.{0, 0}} (f : X ⟶ Y) :
    Nonempty ((linSolid (P := P) (sm := sm) h S).natural f ≅ push Vec ((classes pt).map f)) :=
  have := (linSolid (P := P) (sm := sm) h S).isRightAdjoint f
  ⟨(Adjunction.ofIsRightAdjoint ((theory P sm h).pullback f)).leftAdjointUniq (pushAdj Vec _)⟩

variable (C) in
/-- A set over the point, as an object of `C_{S,■}`. -/
def solidObj (I : Type) :
    ObjectProperty.FullSubcategory fun X : Over (disc C PUnit.{1}) => IsRelativelyZeroTruncated X.hom :=
  ⟨Over.mk (toPoint C I), fun _ => ⟨fun _ => Subsingleton.elim (α := _ ⟶ (_ : Discrete I)) _ _⟩⟩

/-- The composition in `C_{S,■}` is the multiplication of matrices on sets.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem nonempty_entry_solid_comp {I J L : Type}
    (A : Sh pt (fiberProduct (toPoint C I) (toPoint C J)))
    (B : Sh pt (fiberProduct (toPoint C J) (toPoint C L))) (i : I) (l : L) :
    Nonempty (entry (((linSolid (P := P) (sm := sm) h _).comp (solidObj C I) (solidObj C J)
      (solidObj C L)).obj (A, B)) i l ≅ ∐ fun j => entry A i j ⊗ entry B j l) := by
  obtain ⟨e⟩ := nonempty_natural_iso (P := P) (sm := sm) h (S := disc C PUnit.{1})
    (fiberProductProj13 (toPoint C I) (toPoint C J) (toPoint C L))
  obtain ⟨e'⟩ := PointSheaves.nonempty_entry_comp P sm h A B i l
  exact ⟨(e.app _).app _ ≪≫ e'⟩

/-- The identity `Δ_♮Λ` of a set in `C_{S,■}` is the unit on the diagonal.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem nonempty_entry_solid_id {I : Type} (i : I) :
    Nonempty (entry ((linSolid (P := P) (sm := sm) h _).id (solidObj C I)) i i ≅ 𝟙_ Vec) := by
  obtain ⟨e⟩ := nonempty_natural_iso (P := P) (sm := sm) h (S := disc C PUnit.{1})
    (fiberProductDiag (toPoint C I))
  obtain ⟨e'⟩ := PointSheaves.nonempty_entry_id P sm h i
  exact ⟨(e.app _).app _ ≪≫ e'⟩

/-- The identity `Δ_♮Λ` of a set in `C_{S,■}` vanishes outside the diagonal (so it is not `Λ`).
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
theorem isZero_entry_solid_id {I : Type} {i j : I} (hij : i ≠ j) :
    IsZero (entry ((linSolid (P := P) (sm := sm) h _).id (solidObj C I)) i j) := by
  obtain ⟨e⟩ := nonempty_natural_iso (P := P) (sm := sm) h (S := disc C PUnit.{1})
    (fiberProductDiag (toPoint C I))
  exact (PointSheaves.isZero_entry_id P sm h hij).of_iso ((e.app _).app _)

end Linear

section Derived

open ComplementaryLemmas.DerivedFunctors

attribute [local instance] derivedTensor

variable {C : Type u} [Category.{v} C] {c : C} (k : Type v) [Field k]
  [∀ X : Cat.{v, v}, HasDerivedCategory.{t} (X ⥤ ModuleCat.{v} k)] (P : PerfdData.{u, v, w} C)
  (sm : CohomologicalSmoothness C) (hfin : ∀ T, Finite (c ⟶ T)) (hc : ∀ R ∈ P.vTopology c, R (𝟙 c))

/-- `C_S` for derived categories of representations of the groupoids of points of stacks: every
relatively `0`-truncated map is compactifiable, and `Rf_!` is left adjoint to `f^*`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem exists_compactifiableKernels_derived :
    ∃ K : CompactifiableKernels (pointTheory P (sm := sm) k hfin hc),
      ∀ {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y), IsRelativelyZeroTruncated f →
        ∃ hf : K.IsCompactifiable f,
          Nonempty (K.lowerShriek f hf ⊣ (pointTheory P (sm := sm) k hfin hc).pullback f) :=
  ⟨pointKernels k P hfin hc, fun f hf => ⟨hf, ⟨pointShriekAdj c k f hf⟩⟩⟩

end Derived

/-- The one-point site has such a `C_S`.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
theorem isPoint_unitData : IsPoint BoolModel.unitData ⟨⟨⟩⟩ :=
  isPoint_onePoint (PUnit.unit : PUnit.{1})

end ComplementaryLemmas.KernelTests

namespace CategoryTheory.MonoidalClosed

/-- In `ModuleCat ℚ`, `A^∨ ⊗ B^∨ → (A ⊗ B)^∨` is Mathlib's `TensorProduct.dualDistrib`,
`φ ⊗ ψ ↦ (m ⊗ n ↦ φ(m) ψ(n))`.
Catalogue: nt-con-lax-symmetric-monoidal-structure-map-for-the-dual-a-a. -/
theorem dualDistrib_moduleCat (A B : ModuleCat.{0} ℚ) (φ : A ⟶ 𝟙_ (ModuleCat ℚ))
    (ψ : B ⟶ 𝟙_ (ModuleCat ℚ)) (m : A) (n : B) :
    ((dualDistrib A B).hom (φ ⊗ₜ[ℚ] ψ : ((ihom A).obj (𝟙_ _) ⊗ (ihom B).obj (𝟙_ _) :
      ModuleCat ℚ))).hom (m ⊗ₜ[ℚ] n) =
      TensorProduct.dualDistrib ℚ A B (φ.hom ⊗ₜ ψ.hom) (m ⊗ₜ n) := by
  rfl

/-- `A^∨ ⊗ B^∨ → (A ⊗ B)^∨` is not zero: on `ℚ`, `id ⊗ id ↦ (1 ⊗ 1 ↦ 1)`.
Catalogue: nt-con-lax-symmetric-monoidal-structure-map-for-the-dual-a-a. -/
theorem dualDistrib_moduleCat_ne_zero :
    dualDistrib (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) ≠ 0 := by
  intro h
  have := dualDistrib_moduleCat (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (𝟙 _) (𝟙 _) 1 1
  rw [h] at this
  simp only [op_tensorObj, unop_tensorObj, ModuleCat.hom_zero, LinearMap.zero_apply,
    ModuleCat.hom_id, TensorProduct.dualDistrib_apply, LinearMap.id_coe, _root_.id_eq, mul_one]
    at this
  exact zero_ne_one (α := ℚ) this

end CategoryTheory.MonoidalClosed
