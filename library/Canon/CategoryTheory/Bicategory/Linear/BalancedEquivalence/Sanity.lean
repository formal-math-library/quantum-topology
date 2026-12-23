import Canon.CategoryTheory.Bicategory.Linear.BalancedEquivalence
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory.Sanity

/-!
# Tests for balanced equivalences to the category of an image

* A category is the balanced category of an image exactly when such an equivalence exists, and
  the property only depends on the functor up to isomorphism.
* Examples: the identity of a balanced category is one for the cells that it gives, as for
  super vector spaces with the parity.
* Any twist: the identity of a balanced category is a balanced equivalence for its twist and
  for no other one, in particular not for the inverse of a twist which is not of order two.
* Non-examples: super vector spaces with the trivial twist have none for the cells with the
  parity, and the double of a twist is no twist.
* Values and uniqueness: the twist of the image at the image of `X` is fixed by the twist at
  `X`, and two such equivalences differ by a braided functor that preserves the twists.
-/

namespace CategoryTheory.FinSemisimpleLinCat.BalancedEquivalenceSanity

universe w v u w₁ v₁ u₁

open CategoryTheory MonoidalCategory DeligneSymMonBicat
open _root_.CategoryTheory.Bicategory
open scoped CategoryTheory.Prod

section General

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {M : SymMonBicat.{w₁, v₁, u₁}} {Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
  {P : BalancedPseudomonoid M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A category with a twist is the balanced category of the image exactly when some equivalence
is balanced braided monoidal. -/
theorem isBalancedCategoryOfImage_iff :
    V.IsBalancedCategoryOfImage Z P C θ ↔
      ∃ E : C ≌ V.imageObj Z P.carrier, V.IsBalancedEquivalenceOfImage Z P θ E := by
  constructor
  · rintro ⟨hθ, E, -, -, hE, ht⟩
    exact ⟨E, hθ, hE, ht⟩
  · rintro ⟨E, hθ, hE, ht⟩
    exact ⟨hθ, E, hE.choose, hE.choose_spec.choose, hE, ht⟩

/-- The property only depends on the functor up to natural isomorphism. -/
theorem isBalancedEquivalenceOfImage_of_iso {E E' : C ≌ V.imageObj Z P.carrier}
    (φ : E.functor ≅ E'.functor) (h : V.IsBalancedEquivalenceOfImage Z P θ E) :
    V.IsBalancedEquivalenceOfImage Z P θ E' :=
  ⟨h.1, PseudomonoidCategorySanity.isBraidedEquivalenceOf_of_iso V φ h.2.1,
    PseudomonoidCategorySanity.twist_of_iso φ _ h.2.2⟩

/-- Two balanced equivalences differ by a braided functor which carries one twist to the
other. -/
theorem braided_of_comp {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
    [MonoidalCategory C'] [BraidedCategory C'] {θ' : 𝟭 C' ≅ 𝟭 C'}
    {E : C ≌ V.imageObj Z P.carrier} {E' : C' ≌ V.imageObj Z P.carrier} (G : C' ⥤ C)
    (hE' : E'.functor = G ⋙ E.functor) (h : V.IsBalancedEquivalenceOfImage Z P θ E)
    (h' : V.IsBalancedEquivalenceOfImage Z P θ' E') :
    Nonempty G.Braided ∧ ∀ X : C', G.map (θ'.hom.app X) = θ.hom.app (G.obj X) :=
  ⟨PseudomonoidCategorySanity.nonempty_braided_of_comp V G hE' h.2.1 h'.2.1,
    PseudomonoidCategorySanity.map_twist_of_comp G hE' _ h.2.2 h'.2.2⟩

/-- The twist of the balanced category is the identity at the unit object. -/
theorem app_unit {E : C ≌ V.imageObj Z P.carrier}
    (h : V.IsBalancedEquivalenceOfImage Z P θ E) : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
  PseudomonoidCategorySanity.app_unit_of_isBalancedCategoryOfImage V
    (isBalancedCategoryOfImage_iff.2 ⟨E, h⟩)

/-- The twist of the balanced category obeys the law with the double braiding. -/
theorem app_tensor {E : C ≌ V.imageObj Z P.carrier}
    (h : V.IsBalancedEquivalenceOfImage Z P θ E) (X Y : C) :
    θ.hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) :=
  h.1 X Y

end General

section AnyTwist

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

/-- For the cells of any balanced category `A` with any twist `θ`, symmetric or not, of order two
or not, the identity of `A` is a balanced equivalence for a twist `θ'` exactly when `θ' = θ`: the
functor carries `θ` to the image of the twist, not to its inverse. -/
theorem refl_iff_eq (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hθ : TensorCat.IsTwist θ) (θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier) :
    V.IsBalancedEquivalenceOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (K.balancedPseudomonoid hθ) θ' (CategoryTheory.Equivalence.refl (C := A.carrier)) ↔
      θ' = θ := by
  constructor
  · rintro ⟨-, -, ht⟩
    ext X
    exact (ht X).trans (V.appIso_mapTwist_id (twistCell θ) X)
  · rintro rfl
    obtain ⟨h₀, h₁, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := K.isBraidedEquivalenceOf_refl
    let P : Pseudomonoid V.monoidal := (K.balancedPseudomonoid hθ).toPseudomonoid
    refine ⟨hθ, ⟨h₀, h₁, τ, ε, hnat, fun X Y W => ?_, fun X => ?_, fun X => ?_,
      fun X Y => ?_⟩, fun X => (V.appIso_mapTwist_id (twistCell θ') X).symm⟩
    · exact (hassoc X Y W).trans (congrArg (fun t => (τ (X ⊗ Y) W).hom ≫
        V.mulHom K.m (τ X Y).hom (𝟙 W) ≫ t) (V.assocObj_id P X Y W).symm)
    · exact (hleft X).trans (congrArg (fun t => (τ (𝟙_ A.carrier) X).hom ≫
        V.mulHom K.m ε.hom (𝟙 X) ≫ t) (V.leftUnitObj_id P X).symm)
    · exact (hright X).trans (congrArg (fun t => (τ X (𝟙_ A.carrier)).hom ≫
        V.mulHom K.m (𝟙 X) ε.hom ≫ t) (V.rightUnitObj_id P X).symm)
    · exact (hbraid X Y).trans (congrArg (fun t => (τ X Y).hom ≫ t) (V.braidObj_id K.c X Y).symm)

end AnyTwist

section SuperVectorSpaces

open PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- Super vector spaces with the parity have a balanced equivalence to the category of the image
of a balanced pseudomonoid. -/
theorem sVec_exists (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ (P : BalancedPseudomonoid V.toSymMonBicat)
      (E : SVecFD ≌ V.imageObj (SymMonBicat.idHom V.toSymMonBicat) P.carrier),
      V.IsBalancedEquivalenceOfImage (SymMonBicat.idHom V.toSymMonBicat) P
        SVecFD.parityTwist E := by
  obtain ⟨P, hP⟩ := PseudomonoidCategorySanity.sVec_exists_isBalancedCategoryOfImage V
  exact ⟨P, isBalancedCategoryOfImage_iff.1 hP⟩

/-- With the trivial twist super vector spaces have no balanced equivalence to the category with
the parity: preserving the twist is part of the notion. -/
theorem sVec_refl_not (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (K : V.BraidedCells sVecObj)
    (E : SVecFD ≌ V.imageObj (SymMonBicat.idHom V.toSymMonBicat)
      (K.balancedPseudomonoid SVecFD.isTwist_parityTwist).carrier) :
    ¬ V.IsBalancedEquivalenceOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (K.balancedPseudomonoid SVecFD.isTwist_parityTwist) (Iso.refl _) E := fun h =>
  PseudomonoidCategorySanity.not_isBalancedCategoryOfImage_refl V K
    (isBalancedCategoryOfImage_iff.2 ⟨E, h⟩)

end SuperVectorSpaces

end CategoryTheory.FinSemisimpleLinCat.BalancedEquivalenceSanity
