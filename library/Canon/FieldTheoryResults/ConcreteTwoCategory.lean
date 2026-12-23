/-
Pullbacks in concrete 2-categories, and the 2-category of categories.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.Basic

/-!
# Pullbacks in concrete 2-categories

The strict fibre product of two morphisms of a concrete 2-category, the second an isofibration, is
their pullback. The 2-category of categories is an example; that of symmetric monoidal categories is
in `Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal`.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.IsTwoIso`: invertible 2-morphisms.
* `FieldTheoryResults.ConcreteTwoCategory.pullback`: the pullback along an isofibration.
* `FieldTheoryResults.ConcreteTwoCategory.cat`: categories.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory

namespace ConcreteTwoCategory

section Objects

variable {K : ConcreteTwoCategory.{u, v}}

variable {W X Y Z : K.Obj}

/-- The value of a morphism at an object. -/
abbrev Hom.obj (f : X ⟶ Y) (x : X.carrier) : Y.carrier := f.toFunctor.obj x

/-- The value of a morphism at an arrow. -/
abbrev Hom.map (f : X ⟶ Y) {x x' : X.carrier} (φ : x ⟶ x') :
    Hom.obj f x ⟶ Hom.obj f x' :=
  f.toFunctor.map φ

/-- A family of isomorphisms at the objects is an invertible 2-morphism: it is natural, and the
natural isomorphism is a 2-morphism. -/
def IsTwoIso (f g : X ⟶ Y) (φ : ∀ x, Hom.obj f x ≅ Hom.obj g x) : Prop :=
  ∃ a : f.toFunctor ≅ g.toFunctor, K.IsTwoCell f.str g.str a.hom ∧ ∀ x, a.app x = φ x

variable {A B C : K.Obj}

/-- A composite of isofibrations is an isofibration. -/
instance (f : A ⟶ B) (g : B ⟶ C) [IsIsofibration f.toFunctor] [IsIsofibration g.toFunctor] :
    IsIsofibration (f ≫ g).toFunctor :=
  inferInstanceAs (IsIsofibration (f.toFunctor ⋙ g.toFunctor))

/-- Morphisms with equal underlying functors and structures are equal. -/
theorem hom_eq_of_sigma {f g : X ⟶ Y}
    (h : (⟨f.toFunctor, f.str⟩ : Σ J, K.MapStr X.str Y.str J) = ⟨g.toFunctor, g.str⟩) : f = g :=
  congrArg (fun s => Hom.mk s.1 s.2) h

/-- The pullback of two morphisms along an isofibration: pairs of objects with one image. -/
@[reducible]
def pullback (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor] : K.Obj where
  carrier := StrictPullback f.toFunctor g.toFunctor
  str := K.pullbackStr f.str g.str

/-- The first projection of a pullback. -/
def fst (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor] : pullback f g ⟶ A :=
  ⟨StrictPullback.π₁ f.toFunctor g.toFunctor, K.fstStr f.str g.str⟩

/-- The second projection of a pullback. -/
def snd (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor] : pullback f g ⟶ C :=
  ⟨StrictPullback.π₂ f.toFunctor g.toFunctor, K.sndStr f.str g.str⟩

/-- The square of a pullback commutes. -/
theorem pullback_square (f : A ⟶ B) (g : C ⟶ B) [IsIsofibration g.toFunctor] :
    fst f g ≫ f = snd f g ≫ g :=
  hom_eq_of_sigma (K.square f.str g.str)

/-- The morphism into a pullback induced by a commutative square. -/
def lift {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor] (p : X ⟶ A) (q : X ⟶ C)
    (w : p ≫ f = q ≫ g) : X ⟶ pullback f g :=
  ⟨StrictPullback.lift p.toFunctor q.toFunctor (congrArg Hom.toFunctor w),
    K.liftStr p.str q.str
      (congrArg (fun k : X ⟶ B => (⟨k.toFunctor, k.str⟩ : Σ J, K.MapStr X.str B.str J)) w)⟩

@[reassoc (attr := simp)]
theorem lift_fst {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor] (p : X ⟶ A) (q : X ⟶ C)
    (w : p ≫ f = q ≫ g) : lift p q w ≫ fst f g = p :=
  congrArg (Hom.mk p.toFunctor) (K.liftStr_fst p.str q.str
    (congrArg (fun k : X ⟶ B => (⟨k.toFunctor, k.str⟩ : Σ J, K.MapStr X.str B.str J)) w))

@[reassoc (attr := simp)]
theorem lift_snd {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor] (p : X ⟶ A) (q : X ⟶ C)
    (w : p ≫ f = q ≫ g) : lift p q w ≫ snd f g = q :=
  congrArg (Hom.mk q.toFunctor) (K.liftStr_snd p.str q.str
    (congrArg (fun k : X ⟶ B => (⟨k.toFunctor, k.str⟩ : Σ J, K.MapStr X.str B.str J)) w))

/-- A morphism into a pullback is determined by its two components. -/
theorem pullback_hom_ext {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor]
    {j k : X ⟶ pullback f g} (h₁ : j ≫ fst f g = k ≫ fst f g)
    (h₂ : j ≫ snd f g = k ≫ snd f g) : j = k := by
  have hobj : j.toFunctor = k.toFunctor := by
    refine CategoryTheory.Functor.ext (fun x => StrictPullback.ext
      (Functor.congr_obj (congrArg Hom.toFunctor h₁) x)
      (Functor.congr_obj (congrArg Hom.toFunctor h₂) x)) fun x y φ => ?_
    have e₁ := Functor.congr_hom (congrArg Hom.toFunctor h₁) φ
    have e₂ := Functor.congr_hom (congrArg Hom.toFunctor h₂) φ
    ext
    · simp only [StrictPullback.comp_fst, StrictPullback.eqToHom_fst]
      exact e₁
    · simp only [StrictPullback.comp_snd, StrictPullback.eqToHom_snd]
      exact e₂
  obtain ⟨J, a⟩ := j
  obtain ⟨J', b⟩ := k
  cases hobj
  exact congrArg (Hom.mk J) (K.mapStr_ext (by injection h₁) (by injection h₂))

end Objects

/-- The 2-category of categories, functors and natural transformations as a concrete 2-category.

See more: bdh-conformal-nets-iv p.5 -/
def cat : ConcreteTwoCategory.{u, v} where
  Str _ := PUnit
  MapStr _ _ _ := PUnit
  IsTwoCell _ _ _ := True
  idStr _ := ⟨⟩
  compStr _ _ := ⟨⟩
  id_compStr _ := rfl
  compStr_id _ := rfl
  compStr_assoc _ _ _ := rfl
  twoCell_id _ := trivial
  twoCell_comp _ _ := trivial
  twoCell_inv _ := trivial
  twoCell_whiskerLeft := fun {_ _ _} _ _ _ {_ _ _ _} _ {_ _ _ _ _} _ => trivial
  twoCell_whiskerRight _ _ _ := trivial
  pullbackStr _ _ := ⟨⟩
  fstStr _ _ := ⟨⟩
  sndStr _ _ := ⟨⟩
  square _ _ := Sigma.ext StrictPullback.π₁_comp_eq HEq.rfl
  liftStr _ _ _ := ⟨⟩
  liftStr_fst _ _ _ := rfl
  liftStr_snd _ _ _ := rfl
  mapStr_ext _ _ := rfl
  twoCell_ext _ _ := trivial

end ConcreteTwoCategory

end FieldTheoryResults
