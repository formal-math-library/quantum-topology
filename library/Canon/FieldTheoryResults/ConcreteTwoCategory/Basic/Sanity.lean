/-
Tests for concrete 2-categories with strict fibre products.
-/
import Canon.Lemmas.FurtherNotions.ChargedWord
import Canon.Models.CategoryTheory.SignedLine
import Canon.Models.FurtherNotions.ConcreteTwoCategory
import Canon.FieldTheoryResults.ConcreteTwoCategory.Basic
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for concrete 2-categories

A concrete 2-category is a strict 2-category with a 2-functor to the 2-category of categories that
is faithful on 2-morphisms, and it has 2-pullbacks along isofibrations. Symmetric monoidal
categories are an example: one category can underlie two objects, one functor two morphisms.
Nonempty categories are no example. Natural transformations can be no 2-morphisms, and 2-morphisms
need not be invertible.
-/

noncomputable section

namespace FurtherNotions.ConcreteTwoCategoryTests

universe u v

open CategoryTheory Bicategory Limits FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  FurtherNotions.ConcreteTwoCategory

section General

variable (K : FieldTheoryResults.ConcreteTwoCategory.{u, v})

/-! ### Objects and morphisms -/

/-- Every category with a structure is an object. -/
theorem exists_obj (C : Type u) [Category.{v} C] (S : K.Str C) :
    ∃ X : K.Obj, Nonempty (X.carrier ≌ C) :=
  ⟨⟨C, S⟩, ⟨.refl⟩⟩

variable {K}

/-- A functor with two structures underlies two morphisms. -/
theorem exists_hom_ne {X Y : K.Obj} (F : X.carrier ⥤ Y.carrier) (a b : K.MapStr X.str Y.str F)
    (h : a ≠ b) : ∃ f g : X ⟶ Y, f.toFunctor = F ∧ g.toFunctor = F ∧ f ≠ g :=
  ⟨⟨F, a⟩, ⟨F, b⟩, rfl, rfl, fun e => h (by injection e)⟩

/-- The identities are an invertible 2-morphism. -/
theorem isTwoIso_refl {X Y : K.Obj} (f : X ⟶ Y) : IsTwoIso f f fun _ => Iso.refl _ :=
  ⟨Iso.refl _, K.twoCell_id f.str, fun _ => rfl⟩

/-- Invertible 2-morphisms compose. -/
theorem isTwoIso_trans {X Y : K.Obj} {f g h : X ⟶ Y} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    {ψ : ∀ x, Hom.obj g x ≅ Hom.obj h x} (hφ : IsTwoIso f g φ) (hψ : IsTwoIso g h ψ) :
    IsTwoIso f h fun x => φ x ≪≫ ψ x := by
  obtain ⟨a, ha, hφ⟩ := hφ
  obtain ⟨b, hb, hψ⟩ := hψ
  exact ⟨a ≪≫ b, K.twoCell_comp ha hb, fun x => congrArg₂ Iso.trans (hφ x) (hψ x)⟩

/-- An invertible 2-morphism can be restricted along one morphism and carried along another. -/
theorem isTwoIso_whisker {W X Y Z : K.Obj} (e : W ⟶ X) {f g : X ⟶ Y} (h : Y ⟶ Z)
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} (hφ : IsTwoIso f g φ) :
    IsTwoIso (e ≫ f ≫ h) (e ≫ g ≫ h) fun w => h.toFunctor.mapIso (φ (Hom.obj e w)) := by
  obtain ⟨a, ha, hφ⟩ := hφ
  exact ⟨Functor.isoWhiskerLeft e.toFunctor (Functor.isoWhiskerRight a h.toFunctor),
    K.twoCell_whiskerLeft e.str (K.twoCell_whiskerRight ha h.str),
    fun w => congrArg h.toFunctor.mapIso (hφ _)⟩

/-- The inverse of an invertible 2-morphism is one. -/
theorem isTwoIso_symm {X Y : K.Obj} {f g : X ⟶ Y} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (h : IsTwoIso f g φ) : IsTwoIso g f fun x => (φ x).symm := by
  obtain ⟨a, ha, hφ⟩ := h
  exact ⟨a.symm, K.twoCell_inv ha, fun x => congrArg Iso.symm (hφ x)⟩

/-! ### Pullbacks along isofibrations -/

variable {A B C : K.Obj} (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor]

/-- The pairs of objects with one image, with the structure, are the pullback. -/
theorem isPullback : IsPullback (fst f g) (snd f g) f g :=
  .mk' (pullback_square f g) (fun _ _ _ h₁ h₂ => pullback_hom_ext h₁ h₂)
    fun _ p q w => ⟨lift p q w, lift_fst p q w, lift_snd p q w⟩

/-- Two 2-morphisms with one composite are the components of one 2-morphism into the pullback, and
of no other. -/
theorem existsUnique_twoCell {X : K.Obj} {j k : X ⟶ pullback f g}
    {α : (j ≫ fst f g).toFunctor ⟶ (k ≫ fst f g).toFunctor}
    {β : (j ≫ snd f g).toFunctor ⟶ (k ≫ snd f g).toFunctor}
    (hα : K.IsTwoCell (j ≫ fst f g).str (k ≫ fst f g).str α)
    (hβ : K.IsTwoCell (j ≫ snd f g).str (k ≫ snd f g).str β)
    (w : ∀ x, Hom.map f (α.app x) ≫ eqToHom (Hom.obj k x).eq =
      eqToHom (Hom.obj j x).eq ≫ Hom.map g (β.app x)) :
    ∃! γ : j.toFunctor ⟶ k.toFunctor, K.IsTwoCell j.str k.str γ ∧
      ∀ x, (γ.app x).fst = α.app x ∧ (γ.app x).snd = β.app x :=
  ⟨{ app x := { fst := α.app x, snd := β.app x, w := w x }
     naturality _ _ u := StrictPullback.hom_ext (α.naturality u) (β.naturality u) },
    ⟨K.twoCell_ext hα hβ, fun _ => ⟨rfl, rfl⟩⟩,
    fun _ h => NatTrans.ext (funext fun x => StrictPullback.hom_ext (h.2 x).1 (h.2 x).2)⟩

end General

/-! ### The 2-category and its forgetful 2-functor -/

section TwoCategory

variable (K : FieldTheoryResults.ConcreteTwoCategory.{u, v})

attribute [local instance] bicategory

/-- **A concrete 2-category is a strict 2-category.** -/
theorem isStrict : Bicategory.Strict K.Obj := strict K

/-- **The forgetful 2-functor is faithful on 2-morphisms.** -/
theorem forget_map₂_injective {X Y : K.Obj} (f g : X ⟶ Y) :
    Function.Injective ((forget K).map₂ : (f ⟶ g) → _) :=
  fun _ _ h => Subtype.ext (congrArg Cat.Hom₂.toNatTrans h)

variable {K} {A B C : K.Obj} (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor]

/-- A morphism into a pullback gives two morphisms with one composite, and a 2-morphism two
2-morphisms with one composite. -/
def pairs (X : K.Obj) :
    (X ⟶ pullback f g) ⥤ StrictPullback (postcomp X f) (postcomp X g) where
  obj j := ⟨j ≫ fst f g, j ≫ snd f g, by
    change (j ≫ fst f g) ≫ f = (j ≫ snd f g) ≫ g
    rw [Category.assoc, pullback_square, Category.assoc]⟩
  map {j k} η :=
    { fst := η ▷ fst f g
      snd := η ▷ snd f g
      w := by
        refine Subtype.ext ((congrArg (_ ≫ ·) (eqToHom_val K _)).trans
          (Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_val K _).symm)))
        ext x
        rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
        exact (η.1.app x).w }
  map_id j := StrictPullback.hom_ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  map_comp η θ := StrictPullback.hom_ext (comp_whiskerRight _ _ _) (comp_whiskerRight _ _ _)

/-- **The pullback is a 2-pullback**: for every object `X` the morphisms from `X` into it, with
their 2-morphisms, are isomorphic to the pairs of morphisms with one composite. -/
theorem pullback_isTwoPullback (X : K.Obj) :
    Function.Bijective (pairs f g X).obj ∧ (pairs f g X).Full ∧ (pairs f g X).Faithful := by
  refine ⟨⟨fun j k h => ?_, fun p => ?_⟩, ⟨fun {j k} m => ?_⟩, ⟨fun {j k} η θ h => ?_⟩⟩
  · exact pullback_hom_ext (congrArg StrictPullback.fst h) (congrArg StrictPullback.snd h)
  · exact ⟨lift p.fst p.snd p.eq, StrictPullback.ext (lift_fst _ _ _) (lift_snd _ _ _)⟩
  · have hw (x : X.carrier) : f.toFunctor.map (m.fst.1.app x) ≫ eqToHom (k.toFunctor.obj x).eq =
        eqToHom (j.toFunctor.obj x).eq ≫ g.toFunctor.map (m.snd.1.app x) := by
      have h := congrArg (fun α => α.1.app x) m.w
      replace h := (congrArg (_ ≫ ·) (congrArg (NatTrans.app · x) (eqToHom_val K _))).symm.trans
        (h.trans (congrArg (· ≫ _) (congrArg (NatTrans.app · x) (eqToHom_val K _))))
      rw [eqToHom_app, eqToHom_app] at h
      exact h
    obtain ⟨γ, ⟨hγ, e⟩, -⟩ := existsUnique_twoCell f g m.fst.2 m.snd.2 hw
    exact ⟨⟨γ, hγ⟩, StrictPullback.hom_ext (Subtype.ext (NatTrans.ext (funext fun x => (e x).1)))
      (Subtype.ext (NatTrans.ext (funext fun x => (e x).2)))⟩
  · refine Subtype.ext (NatTrans.ext (funext fun x => StrictPullback.hom_ext ?_ ?_))
    · exact congrArg (fun m => m.fst.1.app x) h
    · exact congrArg (fun m => m.snd.1.app x) h

end TwoCategory

/-! ### A non-example -/

/-- **Nonempty categories with all functors are no example**: two distinct points of a discrete
category have an empty pullback. -/
theorem not_exists_nonempty_categories : ¬ ∃ K : FieldTheoryResults.ConcreteTwoCategory.{0, 0},
    (∀ (C : Type) [Category.{0} C], Nonempty (K.Str C) ↔ Nonempty C) ∧
      ∀ (X Y : K.Obj) (F : X.carrier ⥤ Y.carrier), ∃ f : X ⟶ Y, f.toFunctor = F := by
  rintro ⟨K, hK, hF⟩
  obtain ⟨S⟩ := (hK (Discrete PUnit)).2 ⟨⟨⟨⟩⟩⟩
  obtain ⟨T⟩ := (hK (Discrete Bool)).2 ⟨⟨true⟩⟩
  obtain ⟨⟨F, a⟩, hf⟩ := hF ⟨Discrete PUnit, S⟩ ⟨Discrete Bool, T⟩ ((Functor.const _).obj ⟨false⟩)
  obtain ⟨⟨G, b⟩, hg⟩ := hF ⟨Discrete PUnit, S⟩ ⟨Discrete Bool, T⟩ ((Functor.const _).obj ⟨true⟩)
  have : IsIsofibration G := ⟨fun x _ e => ⟨x, Iso.refl x, Discrete.ext (Discrete.eq_of_hom e.hom),
    Subsingleton.elim _ _⟩⟩
  obtain ⟨x⟩ := (hK _).1 ⟨K.pullbackStr a b⟩
  have h := x.eq
  change F = _ at hf
  change G = _ at hg
  subst hf hg
  exact Bool.false_ne_true (congrArg Discrete.as h)

/-! ### Symmetric monoidal categories -/

/-- Sets with the product. -/
def setsWithProduct : smc.{1, 0}.Obj where
  carrier := Type
  str := ⟨inferInstance, inferInstance⟩

/-- Sets with the disjoint union. -/
def setsWithUnion : smc.{1, 0}.Obj where
  carrier := Type
  str := ⟨monoidalOfHasFiniteCoproducts Type, symmetricOfHasFiniteCoproducts Type⟩

/-- **One category underlies two objects**: the identity functor of sets is no morphism from sets
with the product to sets with the disjoint union, since a point is not empty. -/
theorem toFunctor_setsWithUnion_ne (f : setsWithProduct ⟶ setsWithUnion) :
    f.toFunctor ≠ 𝟭 Type := by
  obtain ⟨F, b⟩ := f
  rintro h
  change F = 𝟭 Type at h
  subst h
  let := setsWithUnion.str.monoidal
  have i := Functor.OplaxMonoidal.η (𝟭 Type) (self := b.toOplaxMonoidal)
  exact (initial.to (PEmpty : Type) (i PUnit.unit)).elim

/-- A category without objects underlies no object, since it has no unit. -/
theorem nonempty_carrier (X : smc.{u, v}.Obj) : Nonempty X.carrier :=
  ⟨X.str.monoidal.tensorUnit⟩

/-- Words of charges, written one after the other. -/
def words : smc.{0, 0}.Obj where
  carrier := ChargedWord
  str := ⟨inferInstance, inferInstance⟩

/-- The functor to the word of two opposite charges is symmetric monoidal. -/
@[instance_reducible]
def constOpposite : ((Functor.const ChargedWord).obj (⟨[1, -1]⟩ : ChargedWord)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := ChargedWord.isoMk 0 rfl
      μIso _ _ := ChargedWord.isoMk 0 rfl
      μIso_hom_natural_left _ _ := rfl
      μIso_hom_natural_right _ _ := rfl
      associativity _ _ _ := rfl
      left_unitality _ := rfl
      right_unitality _ := rfl }
  braided _ _ := rfl

/-- **Not all morphisms have pullbacks**: the functors to the empty word and to the word of two
opposite charges are morphisms of `smc`, the second no isofibration, and their strict fibre product
is empty, while no object is. -/
theorem exists_isEmpty_strictPullback : ∃ K : FieldTheoryResults.ConcreteTwoCategory.{0, 0},
    (∀ X : K.Obj, Nonempty X.carrier) ∧
      ∃ (A B C : K.Obj) (f : A ⟶ B) (g : C ⟶ B),
        IsEmpty (StrictPullback f.toFunctor g.toFunctor) :=
  ⟨smc, nonempty_carrier, words, words, words, ⟨_, ChargedWord.constEmpty⟩, ⟨_, constOpposite⟩,
    ⟨fun x => List.cons_ne_nil _ _ (congrArg ChargedWord.letters x.eq).symm⟩⟩

/-- Signed lines with the sign of the exchange of odd lines. -/
def signedLines : smc.{0, 0}.Obj where
  carrier := SignedLine
  str := ⟨inferInstance, inferInstance⟩

/-- **A functor can be a morphism of `cat` and none of `smc`**: the functor of signed lines to the
odd line does not keep the unit. -/
theorem exists_cat_hom_not_smc_hom : ∃ F : SignedLine ⥤ SignedLine,
    (∃ f : (⟨SignedLine, ⟨⟩⟩ : cat.{0, 0}.Obj) ⟶ ⟨SignedLine, ⟨⟩⟩, f.toFunctor = F) ∧
      ∀ f : signedLines ⟶ signedLines, f.toFunctor ≠ F := by
  refine ⟨(Functor.const _).obj ⟨true⟩, ⟨⟨_, ⟨⟩⟩, rfl⟩, ?_⟩
  rintro ⟨F, b⟩ h
  change F = _ at h
  subst h
  exact Bool.false_ne_true (b.toLaxMonoidal.ε : (⟨false⟩ : SignedLine) ⟶ ⟨true⟩).2

/-- The structure maps `-1` on the identity functor of signed lines. -/
@[instance_reducible]
def minusOneStr : (𝟭 SignedLine).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := SignedLine.isoMk true rfl
      μIso _ _ := SignedLine.isoMk true rfl
      μIso_hom_natural_left _ _ := Subtype.ext (Bool.xor_comm _ _)
      μIso_hom_natural_right _ _ := Subtype.ext (Bool.xor_comm _ _)
      associativity _ _ _ := Subtype.ext rfl
      left_unitality _ := Subtype.ext rfl
      right_unitality _ := Subtype.ext rfl }
  braided _ _ := Subtype.ext (Bool.xor_comm _ _)

/-- The identity functor of signed lines with the structure maps `-1`. -/
def minusOne : signedLines ⟶ signedLines := ⟨𝟭 SignedLine, minusOneStr⟩

/-- **One functor underlies two morphisms.** -/
theorem minusOne_ne_id : minusOne ≠ 𝟙 signedLines := by
  intro h
  have h' : minusOneStr = inferInstanceAs (𝟭 SignedLine).Braided := by
    injection h
  exact Bool.false_ne_true
    (congrArg (fun b : (𝟭 SignedLine).Braided => b.toLaxMonoidal.ε.1) h').symm

/-! ### Morphisms and 2-morphisms carry more than their functors -/

/-- **Two different morphisms can have one functor.** -/
theorem exists_ne_toFunctor_eq : ∃ (K : FieldTheoryResults.ConcreteTwoCategory.{0, 0}) (X Y : K.Obj)
    (f g : X ⟶ Y), f.toFunctor = g.toFunctor ∧ f ≠ g :=
  ⟨smc, signedLines, signedLines, minusOne, 𝟙 _, rfl, minusOne_ne_id⟩

/-- **A natural transformation can be no 2-morphism**, even from a morphism to itself: the sign
`-1` of every signed line changes the unit. -/
theorem exists_not_isTwoCell : ∃ (K : FieldTheoryResults.ConcreteTwoCategory.{0, 0}) (X Y : K.Obj)
    (f : X ⟶ Y) (α : f.toFunctor ⟶ f.toFunctor), ¬ K.IsTwoCell f.str f.str α := by
  refine ⟨smc, signedLines, signedLines, 𝟙 _,
    { app _ := (SignedLine.isoMk true rfl).hom
      naturality _ _ _ := Subtype.ext (Bool.xor_comm _ _) }, fun h => ?_⟩
  exact Bool.false_ne_true
    (congrArg Subtype.val (NatTrans.IsMonoidal.unit (self := h))).symm

/-- **A 2-morphism need not be invertible**: every proposition implies the true one. -/
theorem exists_isTwoCell_not_isIso : ∃ (K : FieldTheoryResults.ConcreteTwoCategory.{0, 0}) (X Y : K.Obj)
    (f g : X ⟶ Y) (α : f.toFunctor ⟶ g.toFunctor), K.IsTwoCell f.str g.str α ∧ ¬ IsIso α :=
  ⟨cat, ⟨Prop, ⟨⟩⟩, ⟨Prop, ⟨⟩⟩, ⟨𝟭 Prop, ⟨⟩⟩, ⟨(Functor.const Prop).obj True, ⟨⟩⟩,
    { app _ := homOfLE le_top }, trivial, fun h => leOfHom (h.out.choose.app False) trivial⟩

end FurtherNotions.ConcreteTwoCategoryTests

end
