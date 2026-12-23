import Canon.CategoryTheory.Collage
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Yoneda

/-!
# The collage of a composite of profunctors

A composite `R` of two profunctors `P` and `Q` has an element for any two elements of `P` and `Q`
with a common middle object, and is universal with this property.  Its collage is the pushout of the
collages of `P` and `Q` along the middle category, without the objects of the middle category.

## Main results

* `MainEquivalence.CollageComposite.isPushout`: the pushout of the two collages.
* `MainEquivalence.CollageComposite.nonempty_equivalence`: the collage of the composite in it.
-/

universe v u

open CategoryTheory Limits Opposite

namespace MainEquivalence.CollageComposite

variable {A B C : Type v} [SmallCategory A] [SmallCategory B] [SmallCategory C]
  {P : Aᵒᵖ ⥤ B ⥤ Type v} {Q : Bᵒᵖ ⥤ C ⥤ Type v}

/-- Functions that give an element of a profunctor `R` for any two elements of `P` and `Q` with a
common middle object, naturally in all three categories. -/
structure Pairing (P : Aᵒᵖ ⥤ B ⥤ Type v) (Q : Bᵒᵖ ⥤ C ⥤ Type v) (R : Aᵒᵖ ⥤ C ⥤ Type v) where
  /-- The element given by two elements. -/
  pair {a : A} {b : B} {c : C} (x : (P.obj (op a)).obj b) (y : (Q.obj (op b)).obj c) :
    (R.obj (op a)).obj c
  /-- It is natural in the first category. -/
  map_pair {a' a : A} (f : a' ⟶ a) {b : B} {c : C} (x : (P.obj (op a)).obj b)
    (y : (Q.obj (op b)).obj c) : (R.map f.op).app c (pair x y) = pair ((P.map f.op).app b x) y
  /-- It is natural in the last category. -/
  pair_map {a : A} {b : B} {c c' : C} (g : c ⟶ c') (x : (P.obj (op a)).obj b)
    (y : (Q.obj (op b)).obj c) : (R.obj (op a)).map g (pair x y) = pair x ((Q.obj (op b)).map g y)
  /-- A morphism of the middle category can pass from one element to the other. -/
  pair_middle {a : A} {b b' : B} {c : C} (g : b ⟶ b') (x : (P.obj (op a)).obj b)
    (y : (Q.obj (op b')).obj c) : pair ((P.obj (op a)).map g x) y = pair x ((Q.map g.op).app c y)

variable {R : Aᵒᵖ ⥤ C ⥤ Type v} (p : Pairing P Q R)

/-- The profunctor from the collage of `P` to the last category that is `R` on the first category
and `Q` on the second. -/
def intoLast : (Collage P)ᵒᵖ ⥤ C ⥤ Type v :=
  (Collage.mkFunctor R.rightOp Q.rightOp
    (fun _ b x => Quiver.Hom.op
      { app := fun c => ↾(p.pair x : (Q.obj (op b)).obj c → _)
        naturality := fun _ _ g => by
          ext y
          exact (p.pair_map g x y).symm })
    (fun f _ x => Quiver.Hom.unop_inj (by ext _ y; exact (p.map_pair f x y).symm))
    (fun _ _ _ g x => Quiver.Hom.unop_inj (by ext _ y; exact p.pair_middle g x y))).leftOp

/-- The three categories with the elements of `P`, `Q` and `R` as morphisms. -/
abbrev Triple : Type v := Collage (intoLast p)

/-- The collage of `Q` in it. -/
def inclQ : Collage Q ⥤ Triple p :=
  Collage.mkFunctor (Collage.inclRight ⋙ Collage.inclLeft) Collage.inclRight (fun _ _ y => y)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-- An element of a profunctor, as a morphism between the two categories in the collage. -/
def arrow {A B : Type v} [SmallCategory A] [SmallCategory B] {P : Aᵒᵖ ⥤ B ⥤ Type v} {a : A} {b : B}
    (x : (P.obj (op a)).obj b) : (Collage.inclLeft (P := P)).obj a ⟶ Collage.inclRight.obj b :=
  x

section Descent

variable {D : Type u} [Category.{v} D] {F : Collage P ⥤ D} {G : Collage Q ⥤ D}
  (h : Collage.inclRight ⋙ F = Collage.inclLeft ⋙ G)

/-- The morphism that two functors give for an element of `Q`. -/
def ofElement {b : B} {c : C} (y : (Q.obj (op b)).obj c) :
    F.obj (Collage.inclRight.obj b) ⟶ G.obj (Collage.inclRight.obj c) :=
  eqToHom (Functor.congr_obj h b) ≫ G.map (arrow y)

/-- It is natural in the middle category. -/
lemma ofElement_map_app {b b' : B} (g : b ⟶ b') {c : C} (y : (Q.obj (op b')).obj c) :
    ofElement h ((Q.map g.op).app c y) = F.map (Collage.inclRight.map g) ≫ ofElement h y := by
  have k : F.map (Collage.inclRight.map g) = _ ≫ G.map (Collage.inclLeft.map g) ≫ _ :=
    Functor.congr_hom h g
  have e : arrow ((Q.map g.op).app c y) = Collage.inclLeft.map g ≫ arrow y := rfl
  simp [ofElement, k, e]

/-- It is natural in the last category. -/
lemma ofElement_obj_map {b : B} {c c' : C} (g : c ⟶ c') (y : (Q.obj (op b)).obj c) :
    ofElement h ((Q.obj (op b)).map g y) = ofElement h y ≫ G.map (Collage.inclRight.map g) := by
  have e : arrow ((Q.obj (op b)).map g y) = arrow y ≫ Collage.inclRight.map g := rfl
  simp [ofElement, e]

/-- The morphisms that two functors give for two elements with a common middle object. -/
def ofPair : Pairing P Q ((Collage.inclLeft ⋙ F).op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (Collage.inclRight ⋙ G)) where
  pair x y := F.map (arrow x) ≫ ofElement h y
  map_pair f _ _ x y := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (F.map_comp (Collage.inclLeft.map f) (arrow x)).symm
  pair_map g x y :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ofElement_obj_map h g y).symm)
  pair_middle g x y :=
    (congrArg (· ≫ _) (F.map_comp (arrow x) (Collage.inclRight.map g))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ofElement_map_app h g y).symm))

variable {h} (β : R ⟶ (Collage.inclLeft ⋙ F).op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (Collage.inclRight ⋙ G))
  (hβ : ∀ ⦃a b c⦄ (x : (P.obj (op a)).obj b) (y : (Q.obj (op b)).obj c),
    (β.app (op a)).app c (p.pair x y) = (ofPair h).pair x y)

include hβ in
/-- The functor out of the three categories that two functors and their extension to `R` give. -/
def desc : Triple p ⥤ D :=
  Collage.mkFunctor F (Collage.inclRight ⋙ G)
    (fun z c => match z with
      | .left a => (β.app (op a)).app c
      | .right _ => ofElement h)
    (fun {z z'} f c w => by
      rcases z with a | b <;> rcases z' with a' | b'
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality (Quiver.Hom.op f)) c) w
      · exact hβ f w
      · exact PEmpty.elim f
      · exact ofElement_map_app h f w)
    (fun z c c' g w => by
      rcases z with a | b
      · exact NatTrans.naturality_apply (β.app (op a)) g w
      · exact ofElement_obj_map h g w)

/-- It restricts to the given functor on the collage of `Q`. -/
lemma inclQ_desc : inclQ p ⋙ desc p β hβ = G := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro (b | c)
    exacts [Functor.congr_obj h b, rfl]
  · rintro (b | c) (b' | c') f
    · exact Functor.congr_hom h f
    · exact congrArg (_ ≫ ·) (Category.comp_id _).symm
    · exact PEmpty.elim f
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The composite is universal: its maps to other profunctors are their pairings. -/
def IsUniversal : Prop :=
  ∀ (S : Aᵒᵖ ⥤ C ⥤ Type v) (q : Pairing P Q S), ∃! β : R ⟶ S,
    ∀ ⦃a b c⦄ (x : (P.obj (op a)).obj b) (y : (Q.obj (op b)).obj c),
      (β.app (op a)).app c (p.pair x y) = q.pair x y

variable {p}

/-- If the composite is universal, it is the only functor that restricts to both. -/
lemma eq_desc (hp : IsUniversal p) (m : Triple p ⥤ D) (hl : Collage.inclLeft ⋙ m = F)
    (hr : inclQ p ⋙ m = G) : m = desc p β hβ := by
  subst hl hr
  obtain rfl : β =
      { app := fun a =>
          { app := fun c => ↾fun w => m.map (X := .left (.left a.unop)) (Y := .right c) w
            naturality := fun c c' g => by
              ext w
              exact m.map_comp (X := .left (.left a.unop)) (Y := .right c) (Z := .right c') w g }
        naturality := fun a a' f => by
          ext c w
          exact m.map_comp (X := .left (.left a'.unop)) (Y := .left (.left a.unop))
            (Z := .right c) f.unop w } :=
    (hp _ (ofPair h)).unique hβ fun a b c x y =>
      (m.map_comp (X := .left (.left a)) (Y := .left (.right b)) (Z := .right c) x y).trans
        (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  have triv {x y : D} (k : x ⟶ y) : k = 𝟙 x ≫ k ≫ 𝟙 y := by simp
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ((a | b) | c) <;> rfl
  · rintro (z | c) (z' | c') f
    · exact triv _
    · refine (triv _).trans (congrArg (𝟙 _ ≫ · ≫ 𝟙 _) ?_)
      rcases z with a | b
      exacts [rfl, (Category.id_comp _).symm]
    · exact PEmpty.elim f
    · exact triv _

end Descent

variable {p} (hp : IsUniversal p)
include hp

/-- The three categories are the pushout of the two collages along the middle category. -/
theorem isPushout : IsPushout (Collage.inclRight (P := P)).toCatHom
    (Collage.inclLeft (P := Q)).toCatHom (Collage.inclLeft (P := intoLast p)).toCatHom
    (inclQ p).toCatHom := by
  have ex (s : PushoutCocone (Collage.inclRight (P := P)).toCatHom
      (Collage.inclLeft (P := Q)).toCatHom) :=
    (hp _ (ofPair (congrArg Cat.Hom.toFunctor s.condition))).exists.choose_spec
  exact ⟨⟨rfl⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => (desc p _ (ex s)).toCatHom) (fun _ => rfl)
    (fun s => Cat.Hom.ext (inclQ_desc p _ (ex s))) fun s m hl hr =>
      Cat.Hom.ext (eq_desc _ (ex s) hp m.toFunctor (congrArg Cat.Hom.toFunctor hl)
        (congrArg Cat.Hom.toFunctor hr))⟩⟩

/-- The collage of the composite is any pushout of the two collages along the middle category,
without the objects of that category. -/
theorem nonempty_equivalence {X : Cat.{v, v}} {i : Cat.of (Collage P) ⟶ X}
    {j : Cat.of (Collage Q) ⟶ X} (h : IsPushout (Collage.inclRight (P := P)).toCatHom
      (Collage.inclLeft (P := Q)).toCatHom i j) :
    Nonempty (Collage R ≌
      ObjectProperty.FullSubcategory fun x : X => ∀ b : B, i.toFunctor.obj (.right b) ≠ x) := by
  let e := (isPushout hp).isoIsPushout _ _ h
  have hi : i = _ ≫ e.hom := ((isPushout hp).inl_isoIsPushout_hom _ _ h).symm
  have hinv (y) : e.inv.toFunctor.obj (e.hom.toFunctor.obj y) = y :=
    congrArg (fun t => (Cat.Hom.toFunctor t).obj y) e.hom_inv_id
  have hhom (x) : e.hom.toFunctor.obj (e.inv.toFunctor.obj x) = x :=
    congrArg (fun t => (Cat.Hom.toFunctor t).obj x) e.inv_hom_id
  let E : Triple p ⥤ X := e.hom.toFunctor
  have : E.Full := inferInstanceAs (Cat.equivOfIso e).functor.Full
  have : E.Faithful := inferInstanceAs (Cat.equivOfIso e).functor.Faithful
  let G : Collage R ⥤ Triple p :=
    Collage.mkFunctor (Collage.inclLeft ⋙ Collage.inclLeft) Collage.inclRight (fun _ _ w => w)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have : G.Full := ⟨by
    rintro (a | c) (a' | c') f
    exacts [⟨f, rfl⟩, ⟨f, rfl⟩, PEmpty.elim f, ⟨f, rfl⟩]⟩
  have : G.Faithful := ⟨by
    rintro (a | c) (a' | c') f g h
    exacts [h, h, PEmpty.elim f, h]⟩
  let H := ObjectProperty.lift (fun x : X => ∀ b : B, i.toFunctor.obj (.right b) ≠ x) (G ⋙ E)
    fun z b hb => by
      rw [hi] at hb
      have := (hinv _).symm.trans ((congrArg e.inv.toFunctor.obj hb).trans (hinv _))
      rcases z with a | c <;> cases this
  have : H.EssSurj := ⟨by
    rintro ⟨x, hx⟩
    obtain ⟨(a | b) | c, rfl⟩ : ∃ y, e.hom.toFunctor.obj y = x := ⟨_, hhom x⟩
    · exact ⟨.left a, ⟨Iso.refl _⟩⟩
    · exact absurd (by rw [hi]; rfl) (hx b)
    · exact ⟨.right c, ⟨Iso.refl _⟩⟩⟩
  have : H.IsEquivalence := {}
  exact ⟨H.asEquivalence⟩

end MainEquivalence.CollageComposite
