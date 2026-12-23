/-
Tests for the braided monoidal category that an extended field theory assigns to the circle.
-/
import Canon.Bordism.CircleCategory
import Canon.Bordism.CircleCells.Sanity
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory.Sanity
import Canon.Lemmas.Bicategory.BalancedImage
import Canon.Lemmas.BordismPresentation.Presentation.Classification.CompareId
import Canon.Lemmas.BordismPresentation.Presentation.Classification.CompareImage
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Transport
import Canon.Lemmas.DelignePseudomonoid.CategoryOfPseudomonoid
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Models
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.UnitSimples
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.VectorSpaces

/-!
# Tests for the category of the circle of an extended field theory

The source is the oriented bordism bicategory `BordismBicat 1`; the tests hold for an arbitrary
Deligne symmetric monoidal structure `V` and an arbitrary symmetric monoidal homomorphism `Z`
from it:

* every field theory has a braided monoidal category of the circle
  (`exists_isBraidedCircleCategory`);
* the balanced braided monoidal category of the image of a circle pseudomonoid under `Z` is,
  without its twist, the braided monoidal category of the circle
  (`isBraidedCircleCategory_of_isBalancedCategoryOfImage`);
* the relation is invariant under `k`-linear braided monoidal equivalences
  (`isBraidedCircleCategory_of_braided`);
* the relation names the image of a circle pseudomonoid, whose object is the circle, whose
  product is the pair of pants, whose unit is the disc and whose twist is not the identity
  (`IsBraidedCircleCategory.exists_circlePseudomonoid`);
* for one circle pseudomonoid the relation determines the braided monoidal category up to
  braided monoidal equivalence (`nonempty_braided_trans_symm_of_isBraidedEquivalenceOfImage`,
  `nonempty_braided_of_isBraidedEquivalenceOfImage`);
* the circle pseudomonoid does not matter: the relation holds exactly when it holds with any
  chosen one (`isBraidedCircleCategory_iff`), so a field theory has one braided monoidal category
  of the circle up to `k`-linear braided monoidal equivalence (`exists_braided_equivalence`);
* its tensor product is bilinear on morphisms
  (`exists_monoidalLinear_of_isBraidedCircleCategory`);
* the category of the circle of the constant theory is the category of finite-dimensional vector
  spaces (`isBraidedCircleCategory_fgModuleCat`), and no category with two simple objects that are
  not isomorphic, such as the super vector spaces (`not_isBraidedCircleCategory_of_simple`,
  `not_isBraidedCircleCategory_sVec`).
-/

namespace BordismB.CircleCategorySanity

universe w v u

open CategoryTheory Bicategory MonoidalCategory FinSemisimpleLinCat
open BordismPresentation.Classification
open BordismPresentation.Model (circleObj)

variable {k : Type w} [Field k]
  (V : DeligneSymMonBicat.{w, v, u} k)
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C']

/-- **Existence**: the category `Z(S¹)` of every field theory `Z` is a braided monoidal category of
the circle, with the product, the unit, the associativity and the braiding of one circle
pseudomonoid. -/
theorem exists_isBraidedCircleCategory :
    ∃ (A : FinSemisimpleLinCat.{w, v, u} k) (_ : MonoidalCategory A.carrier)
      (_ : BraidedCategory A.carrier), BordismBicat.IsBraidedCircleCategory V Z A.carrier := by
  obtain ⟨P, hP, -⟩ := FurtherTheory.CircleCellsInput.exists_isCirclePseudomonoid_of_equiv
    (BordismB.Equiv.refl planarPants) (BordismB.Equiv.refl planarDisc)
  let Q : BalancedPseudomonoid V.toSymMonBicat := Z.mapBalanced P
  obtain ⟨i, j, -, h⟩ := V.exists_isBraidedEquivalenceOf_refl (A := V.imageObj Z P.carrier)
    Q.pentagon Q.triangle Q.hexagon Q.hexagon'
  exact ⟨V.imageObj Z P.carrier, i, j, P, _, hP, h⟩

/-- The balanced braided monoidal category of the image of a circle pseudomonoid is, without
its twist, the braided monoidal category of the circle. -/
theorem isBraidedCircleCategory_of_isBalancedCategoryOfImage
    {P : BalancedPseudomonoid (BordismBicat 1)} (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    {θ : 𝟭 C ≅ 𝟭 C} (h : V.IsBalancedCategoryOfImage Z P C θ) :
    BordismBicat.IsBraidedCircleCategory V Z C := by
  obtain ⟨-, E, -, -, hE, -⟩ := h
  exact ⟨P, E, hP, hE⟩

/-- The braided monoidal category of the circle is the braided monoidal category of the image
of a circle pseudomonoid: its object is the circle, its product is the pair of pants, its unit
is the disc and its twist is not the identity. -/
theorem IsBraidedCircleCategory.exists_circlePseudomonoid
    (h : BordismBicat.IsBraidedCircleCategory V Z C) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1), Oriented.CobBicat.as P.carrier = circle ∧
      (∃ W : BordismB (circle.sum circle) circle, HEq P.mul W ∧ W.Equiv pants) ∧
      (∃ D : BordismB (ClosedOrientedManifold.empty 1) circle,
        HEq P.one D ∧ D.Equiv disc) ∧ P.twist.hom ≠ 𝟙 (𝟙 P.carrier) ∧
      ∃ E : C ≌ V.imageObj Z P.carrier, V.IsBraidedEquivalenceOfImage Z P E := by
  obtain ⟨P, E, hP, hE⟩ := h
  have K := BordismBicat.monoidalCells 1
  exact ⟨P, CircleCellsSanity.obj_carrier_eq K hP, (CircleCellsSanity.hom_mul_equiv_pants K hP).1,
    (CircleCellsSanity.hom_mul_equiv_pants K hP).2, CircleCellsSanity.twist_ne_id K hP, E, hE⟩

/-- Invariance: a braided monoidal `k`-linear category which is equivalent to the braided
monoidal category of the circle by a `k`-linear braided monoidal equivalence is the braided
monoidal category of the circle. -/
theorem isBraidedCircleCategory_of_braided (G : C' ≌ C) [G.functor.Braided]
    [G.functor.Additive] [G.functor.Linear k] (h : BordismBicat.IsBraidedCircleCategory V Z C) :
    BordismBicat.IsBraidedCircleCategory V Z C' := by
  obtain ⟨P, E, hP, hE⟩ := h
  exact ⟨P, G.trans E, hP,
    PseudomonoidCategorySanity.isBraidedEquivalenceOf_of_comp V G.functor rfl hE⟩

/-- Uniqueness: if a braided monoidal `k`-linear category is the braided monoidal category of
the circle through an equivalence `E` for a circle pseudomonoid `P`, and `G : C' ⥤ C` is a
functor such that an equivalence with functor `G ⋙ E` is braided monoidal for the image of
`P`, then `G` has the structure of a braided monoidal functor. -/
theorem nonempty_braided_of_isBraidedEquivalenceOfImage
    {P : BalancedPseudomonoid (BordismBicat 1)}
    {E : C ≌ V.imageObj Z P.carrier} (hE : V.IsBraidedEquivalenceOfImage Z P E) (G : C' ⥤ C)
    {E' : C' ≌ V.imageObj Z P.carrier} (hE' : E'.functor = G ⋙ E.functor)
    (h' : V.IsBraidedEquivalenceOfImage Z P E') : Nonempty G.Braided :=
  PseudomonoidCategorySanity.nonempty_braided_of_comp V G hE' hE h'

/-- Uniqueness: two braided monoidal `k`-linear categories which are the braided monoidal
category of the circle through equivalences `E` and `E'` for one circle pseudomonoid `P` are
braided monoidally equivalent: `E'` followed by the inverse of `E` has the structure of a
braided monoidal functor. -/
theorem nonempty_braided_trans_symm_of_isBraidedEquivalenceOfImage
    {P : BalancedPseudomonoid (BordismBicat 1)}
    {E : C ≌ V.imageObj Z P.carrier} {E' : C' ≌ V.imageObj Z P.carrier}
    (hE : V.IsBraidedEquivalenceOfImage Z P E) (hE' : V.IsBraidedEquivalenceOfImage Z P E') :
    Nonempty (E'.trans E.symm).functor.Braided :=
  PseudomonoidCategorySanity.nonempty_braided_trans_symm V hE hE'

/-- Two circle pseudomonoids are equivalent: an equivalence between their carriers carries the
product, the unit, the associativity, the unit isomorphisms, the braiding and the twist of the one
to those of the other. -/
theorem exists_cellsCompare {P P' : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (hP' : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P') :
    ∃ g : P.carrier ⟶ P'.carrier, Bicategory.IsEquivalence g ∧
      ∃ sm se, CellsCompare (BordismBicat 1) g sm se P.assoc P.leftUnit P.rightUnit P.braid P.twist
        P'.assoc P'.leftUnit P'.rightUnit P'.braid P'.twist := by
  have h := CircleCellsSanity.circlePseudomonoid_conjugate hP hP'
  have hX := CircleCellsSanity.obj_carrier_eq _ hP
  have hX' := CircleCellsSanity.obj_carrier_eq _ hP'
  obtain ⟨⟨X, m, u, α, l, r, hp, ht⟩, β, θ, hh, hh', hb, htu⟩ := P
  obtain ⟨⟨X', m', u', α', l', r', hp', ht'⟩, β', θ', kh, kh', kb, ktu⟩ := P'
  change X = circleObj at hX
  subst hX
  change X' = circleObj at hX'
  subst hX'
  obtain ⟨m₁, m₁', u₁, u₁', α₁, l₁, r₁, β₁, θ₁, α₁', l₁', r₁', β₁', θ₁', e₁, e₂, h⟩ := h
  cases e₁
  cases e₂
  obtain ⟨e, d, cα, cl, cr, cc, ct⟩ := h
  exact ⟨𝟙 circleObj, ⟨𝟙 circleObj, ⟨(Bicategory.leftUnitor (𝟙 circleObj)).symm⟩,
    ⟨Bicategory.leftUnitor (𝟙 circleObj)⟩⟩, _, _, cellsCompare_id (BordismBicat 1) e d cα cl cr cc ct⟩

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- An automorphism of the identity of a category comes from one of an equivalent category. -/
theorem exists_iso_id {A : FinSemisimpleLinCat.{w, v, u} k} (E : C ≌ A) (t : 𝟙 A ≅ 𝟙 A) :
    ∃ θ : 𝟭 C ≅ 𝟭 C, ∀ X : C, E.functor.map (θ.hom.app X) =
      (appIso (C := A) (D := A) t (E.functor.obj X)).hom :=
  ⟨NatIso.ofComponents (fun X => E.functor.preimageIso
      (appIso (C := A) (D := A) t (E.functor.obj X))) fun {X Y} f => E.functor.map_injective (by
        simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
        exact NatTrans.naturality t.hom (E.functor.map f)), fun X => by simp⟩

/-- The circle pseudomonoid does not matter: a braided monoidal `k`-linear category is the braided
monoidal category of the circle exactly when it is equivalent to `Z(S¹)` with the structure given
by the image of any chosen circle pseudomonoid `P`. -/
theorem isBraidedCircleCategory_iff {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) :
    BordismBicat.IsBraidedCircleCategory V Z C ↔
      ∃ E : C ≌ V.imageObj Z P.carrier, V.IsBraidedEquivalenceOfImage Z P E := by
  refine ⟨?_, fun ⟨E, hE⟩ => ⟨P, E, hP, hE⟩⟩
  rintro ⟨P', E, hP', hE⟩
  obtain ⟨g, ⟨g', ⟨η⟩, ⟨ε⟩⟩, sm, se, h⟩ := exists_cellsCompare hP' hP
  obtain ⟨sm', se', h'⟩ := exists_cellsCompare_image Z (Q' := P.toPseudomonoid) h
  have hg : Bicategory.IsEquivalence (Z.map g) := ⟨Z.map g',
    ⟨(Z.mapId _).symm ≪≫ Z.map₂Iso η ≪≫ Z.mapComp _ _⟩,
    ⟨(Z.mapComp _ _).symm ≪≫ Z.map₂Iso ε ≪≫ Z.mapId _⟩⟩
  have := isEquivalence_functor hg
  obtain ⟨θ, hθ⟩ := exists_iso_id E (Z.mapTwist P'.twist)
  exact ⟨_, (isBraidedEquivalenceOf_of_cellsCompare V (Z.map g) h' E hE hθ).1⟩

/-- **Uniqueness**: two braided monoidal categories of the circle of one field theory are equivalent
by a `k`-linear equivalence that has the structure of a braided monoidal functor. -/
theorem exists_braided_equivalence (h : BordismBicat.IsBraidedCircleCategory V Z C)
    (h' : BordismBicat.IsBraidedCircleCategory V Z C') :
    ∃ G : C' ≌ C, G.functor.Additive ∧ G.functor.Linear k ∧ Nonempty G.functor.Braided := by
  obtain ⟨P, E, hP, hE⟩ := h
  obtain ⟨E', hE'⟩ := (isBraidedCircleCategory_iff V Z hP).1 h'
  refine ⟨E'.trans E.symm, ?_, ?_, PseudomonoidCategorySanity.nonempty_braided_trans_symm V hE hE'⟩
  · obtain ⟨_, _, -⟩ := hE
    obtain ⟨_, _, -⟩ := hE'
    exact inferInstanceAs (E'.functor ⋙ E.inverse).Additive
  · obtain ⟨_, _, -⟩ := hE
    obtain ⟨_, _, -⟩ := hE'
    exact inferInstanceAs ((E'.functor ⋙ E.inverse).Linear k)

/-- The tensor product of the braided monoidal category of the circle is `k`-bilinear on morphisms:
the pair of pants gives a linear functor on the Deligne product. -/
theorem exists_monoidalLinear_of_isBraidedCircleCategory
    (h : BordismBicat.IsBraidedCircleCategory V Z C) :
    ∃ _ : MonoidalPreadditive C, MonoidalLinear k C :=
  let ⟨_, _, _, hE⟩ := h
  PseudomonoidCategorySanity.bilinear_of_isBraidedEquivalenceOf V hE

section Constant

open ShortProofs.TuraevViroConstant BordismPresentation.DeligneUnit
open scoped PointedFusion.HMat PointedFusion.GMat

/-- Example: the constant field theory, whose state spaces are lines, gives to the circle the
braided monoidal category of finite-dimensional vector spaces. -/
theorem isBraidedCircleCategory_fgModuleCat (k : Type) [Field k] [IsAlgClosed k] :
    BordismBicat.IsBraidedCircleCategory (sumStructure.{0, 1} k)
      (constHom.{_, _, _, 0, 1} k (BordismBicat 1)) (FGModuleCat.{0} k) := by
  obtain ⟨P, hP, -⟩ := FurtherTheory.CircleCellsInput.exists_isCirclePseudomonoid_of_equiv
    (BordismB.Equiv.refl planarPants) (BordismB.Equiv.refl planarDisc)
  exact isBraidedCircleCategory_of_isBalancedCategoryOfImage _ _ hP (isBalancedCategoryOfImage_constHom k P)

/-- Non-example: a category with two simple objects that are not isomorphic is not the category
which the constant field theory gives to the circle. -/
theorem not_isBraidedCircleCategory_of_simple (k : Type) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) [Simple X] [Simple Y] (h : IsEmpty (X ≅ Y)) :
    ¬ BordismBicat.IsBraidedCircleCategory (sumStructure.{v, u} k)
      (constHom.{_, _, _, v, u} k (BordismBicat 1)) C := by
  rintro ⟨P, E, -, hA, -⟩
  obtain ⟨φ⟩ := @nonempty_iso_of_equivalence_unitCat.{v, u} k _ _ _ _ E hA X Y _ _
  exact h.false φ

/-- Non-example: the super vector spaces are not the category which the constant field theory
gives to the circle, because the odd line is not isomorphic to the unit object. -/
theorem not_isBraidedCircleCategory_sVec :
    ¬ BordismBicat.IsBraidedCircleCategory (sumStructure.{0, 1} ℂ)
      (constHom.{_, _, _, 0, 1} ℂ (BordismBicat 1)) PointedFusion.SVecFD := by
  refine not_isBraidedCircleCategory_of_simple ℂ PointedFusion.SVecFD.odd
    (𝟙_ PointedFusion.SVecFD) ⟨fun i => PointedFusion.SVecFD.braiding_odd_ne_id ?_⟩
  refine PseudomonoidCategorySanity.braiding_self_of_iso (A := sVecObj) i ?_
  rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]

end Constant

end BordismB.CircleCategorySanity
