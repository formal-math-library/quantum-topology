/-
Concrete 2-categories with strict fibre products along isofibrations.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.Isofibration
import Canon.FieldTheoryResults.ConcreteTwoCategory.StrictPullback

/-!
# Concrete 2-categories with pullbacks

A strict 2-category whose objects are categories with structure, whose morphisms are functors with
structure and whose 2-morphisms are natural transformations with a property, such that the strict
fibre product of two morphisms, the second an isofibration, carries a structure with the universal
property of the pullback. Along an isofibration the strict fibre product of categories is equivalent
to the pseudo one.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory`: such 2-categories.
* `FieldTheoryResults.ConcreteTwoCategory.Obj`: their objects.
* `FieldTheoryResults.ConcreteTwoCategory.Hom`: their morphisms.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory

namespace StrictPullback

variable {A B C X : Type*} [Category A] [Category B] [Category C] [Category X] {F : A ⥤ B}
  {G : C ⥤ B}

/-- An isomorphism of pairs with one image from isomorphisms of the two objects. -/
@[simps]
def isoMk {x y : StrictPullback F G} (a : x.fst ≅ y.fst) (c : x.snd ≅ y.snd)
    (w : F.map a.hom ≫ eqToHom y.eq = eqToHom x.eq ≫ G.map c.hom) : x ≅ y where
  hom := { fst := a.hom, snd := c.hom, w := w }
  inv :=
    { fst := a.inv
      snd := c.inv
      w := by
        rw [← cancel_epi (F.map a.hom), ← Category.assoc, ← Category.assoc, ← F.map_comp,
          a.hom_inv_id, F.map_id, Category.id_comp, w, Category.assoc,
          ← G.map_comp, c.hom_inv_id, G.map_id, Category.comp_id] }

/-- The square of the strict fibre product commutes. -/
theorem π₁_comp_eq : π₁ F G ⋙ F = π₂ F G ⋙ G :=
  CategoryTheory.Functor.ext (fun x => x.eq) (fun x y f => by
    show F.map f.fst = eqToHom x.eq ≫ G.map f.snd ≫ eqToHom y.eq.symm
    rw [← Category.assoc, ← f.w, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- The functor into the strict fibre product induced by a commutative square. -/
@[simps]
def lift (L : X ⥤ A) (M : X ⥤ C) (h : L ⋙ F = M ⋙ G) : X ⥤ StrictPullback F G where
  obj x := ⟨L.obj x, M.obj x, Functor.congr_obj h x⟩
  map {x y} f :=
    { fst := L.map f
      snd := M.map f
      w := by simpa using (Functor.congr_hom h f) =≫ eqToHom (Functor.congr_obj h y) }

/-- The first component of an identity of equal pairs. -/
theorem eqToHom_fst {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B} {x y : StrictPullback F G} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg StrictPullback.fst h) := by
  subst h; rfl

/-- The second component of an identity of equal pairs. -/
theorem eqToHom_snd {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B} {x y : StrictPullback F G} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg StrictPullback.snd h) := by
  subst h; rfl

end StrictPullback

/-- A strict 2-category of categories with structure, with pullbacks: structures on categories and
on functors and a property of natural transformations, closed under the operations of a 2-category,
and structures on strict fibre products along isofibrations, the universal property of which holds
for functors and for natural transformations with structure.

See more: bdh-conformal-nets-iv p.5
Convention: the 2-categories in which dicategory objects are taken are those of categories with structure, such as CAT and SMC, with strict fibre products along isofibrations. Concrete: a 2-functor to CAT, faithful and reflecting isomorphisms on 2-morphisms. -/
structure ConcreteTwoCategory where
  /-- The structure on a category. -/
  Str : ∀ (C : Type u) [Category.{v} C], Type (max u v)
  /-- The structure on a functor. -/
  MapStr : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D],
    Str C → Str D → (C ⥤ D) → Type (max u v)
  /-- The natural transformations that are 2-morphisms. -/
  IsTwoCell : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Str C} {T : Str D}
    {F G : C ⥤ D}, MapStr S T F → MapStr S T G → (F ⟶ G) → Prop
  /-- The identity functor is a morphism. -/
  idStr : ∀ {C : Type u} [Category.{v} C] (S : Str C), MapStr S S (𝟭 C)
  /-- Morphisms compose. -/
  compStr : ∀ {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {S : Str C} {T : Str D} {U : Str E} {F : C ⥤ D} {G : D ⥤ E},
    MapStr S T F → MapStr T U G → MapStr S U (F ⋙ G)
  /-- Left identity. -/
  id_compStr : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Str C} {T : Str D}
    {F : C ⥤ D} (a : MapStr S T F), compStr (idStr S) a = a
  /-- Right identity. -/
  compStr_id : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Str C} {T : Str D}
    {F : C ⥤ D} (a : MapStr S T F), compStr a (idStr T) = a
  /-- Associativity. -/
  compStr_assoc : ∀ {B C D E : Type u} [Category.{v} B] [Category.{v} C] [Category.{v} D]
    [Category.{v} E] {R : Str B} {S : Str C} {T : Str D} {U : Str E} {F : B ⥤ C} {G : C ⥤ D}
    {H : D ⥤ E} (a : MapStr R S F) (b : MapStr S T G) (c : MapStr T U H),
    compStr (compStr a b) c = compStr a (compStr b c)
  /-- An identity is a 2-morphism. -/
  twoCell_id : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Str C} {T : Str D}
    {F : C ⥤ D} (a : MapStr S T F), IsTwoCell a a (𝟙 F)
  /-- 2-morphisms compose. -/
  twoCell_comp : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Str C} {T : Str D}
    {F G H : C ⥤ D} {a : MapStr S T F} {b : MapStr S T G} {c : MapStr S T H} {α : F ⟶ G}
    {β : G ⟶ H}, IsTwoCell a b α → IsTwoCell b c β → IsTwoCell a c (α ≫ β)
  /-- The inverse of an invertible 2-morphism is one. -/
  twoCell_inv : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Str C} {T : Str D}
    {F G : C ⥤ D} {a : MapStr S T F} {b : MapStr S T G} {α : F ≅ G},
    IsTwoCell a b α.hom → IsTwoCell b a α.inv
  /-- Whiskering on the left. -/
  twoCell_whiskerLeft : ∀ {B C D : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D] {R : Str B} {S : Str C} {T : Str D} {F : B ⥤ C} (a : MapStr R S F)
    {G H : C ⥤ D} {b : MapStr S T G} {c : MapStr S T H} {α : G ⟶ H},
    IsTwoCell b c α → IsTwoCell (compStr a b) (compStr a c) (F.whiskerLeft α)
  /-- Whiskering on the right. -/
  twoCell_whiskerRight : ∀ {B C D : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D] {R : Str B} {S : Str C} {T : Str D} {F G : B ⥤ C} {a : MapStr R S F}
    {b : MapStr R S G} {α : F ⟶ G}, IsTwoCell a b α → ∀ {H : C ⥤ D} (c : MapStr S T H),
    IsTwoCell (compStr a c) (compStr b c) (Functor.whiskerRight α H)
  /-- The structure on a pullback along an isofibration. -/
  pullbackStr : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    {R : Str A} {S : Str B} {T : Str C} {F : A ⥤ B} {G : C ⥤ B} [IsIsofibration G],
    MapStr R S F → MapStr T S G → Str (StrictPullback F G)
  /-- The first projection. -/
  fstStr : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    {R : Str A} {S : Str B} {T : Str C} {F : A ⥤ B} {G : C ⥤ B} [IsIsofibration G]
    (a : MapStr R S F) (b : MapStr T S G), MapStr (pullbackStr a b) R (StrictPullback.π₁ F G)
  /-- The second projection. -/
  sndStr : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    {R : Str A} {S : Str B} {T : Str C} {F : A ⥤ B} {G : C ⥤ B} [IsIsofibration G]
    (a : MapStr R S F) (b : MapStr T S G), MapStr (pullbackStr a b) T (StrictPullback.π₂ F G)
  /-- The square of a pullback commutes. -/
  square : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    {R : Str A} {S : Str B} {T : Str C} {F : A ⥤ B} {G : C ⥤ B} [IsIsofibration G]
    (a : MapStr R S F) (b : MapStr T S G),
    (⟨_, compStr (fstStr a b) a⟩ : Σ J : StrictPullback F G ⥤ B, MapStr (pullbackStr a b) S J) =
      ⟨_, compStr (sndStr a b) b⟩
  /-- The morphism into a pullback induced by a commutative square. -/
  liftStr : ∀ {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} X] {R : Str A} {S : Str B} {T : Str C} {W : Str X} {F : A ⥤ B} {G : C ⥤ B}
    [IsIsofibration G] {a : MapStr R S F} {b : MapStr T S G} {L : X ⥤ A} {M : X ⥤ C}
    (l : MapStr W R L) (m : MapStr W T M)
    (h : (⟨_, compStr l a⟩ : Σ J : X ⥤ B, MapStr W S J) = ⟨_, compStr m b⟩),
    MapStr W (pullbackStr a b) (StrictPullback.lift L M (congrArg Sigma.fst h))
  /-- The first component of the induced morphism. -/
  liftStr_fst : ∀ {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} X] {R : Str A} {S : Str B} {T : Str C} {W : Str X} {F : A ⥤ B} {G : C ⥤ B}
    [IsIsofibration G] {a : MapStr R S F} {b : MapStr T S G} {L : X ⥤ A} {M : X ⥤ C}
    (l : MapStr W R L) (m : MapStr W T M)
    (h : (⟨_, compStr l a⟩ : Σ J : X ⥤ B, MapStr W S J) = ⟨_, compStr m b⟩),
    compStr (liftStr l m h) (fstStr a b) = l
  /-- The second component of the induced morphism. -/
  liftStr_snd : ∀ {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} X] {R : Str A} {S : Str B} {T : Str C} {W : Str X} {F : A ⥤ B} {G : C ⥤ B}
    [IsIsofibration G] {a : MapStr R S F} {b : MapStr T S G} {L : X ⥤ A} {M : X ⥤ C}
    (l : MapStr W R L) (m : MapStr W T M)
    (h : (⟨_, compStr l a⟩ : Σ J : X ⥤ B, MapStr W S J) = ⟨_, compStr m b⟩),
    compStr (liftStr l m h) (sndStr a b) = m
  /-- A structure on a functor into a pullback is determined by its two components. -/
  mapStr_ext : ∀ {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} X] {R : Str A} {S : Str B} {T : Str C} {W : Str X} {F : A ⥤ B} {G : C ⥤ B}
    [IsIsofibration G] {a : MapStr R S F} {b : MapStr T S G} {J : X ⥤ StrictPullback F G}
    {j k : MapStr W (pullbackStr a b) J}, compStr j (fstStr a b) = compStr k (fstStr a b) →
    compStr j (sndStr a b) = compStr k (sndStr a b) → j = k
  /-- A natural transformation into a pullback is a 2-morphism when both components are. -/
  twoCell_ext : ∀ {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} X] {R : Str A} {S : Str B} {T : Str C} {W : Str X} {F : A ⥤ B} {G : C ⥤ B}
    [IsIsofibration G] {a : MapStr R S F} {b : MapStr T S G} {J K : X ⥤ StrictPullback F G}
    {j : MapStr W (pullbackStr a b) J} {k : MapStr W (pullbackStr a b) K} {α : J ⟶ K},
    IsTwoCell (compStr j (fstStr a b)) (compStr k (fstStr a b))
      (Functor.whiskerRight α (StrictPullback.π₁ F G)) →
    IsTwoCell (compStr j (sndStr a b)) (compStr k (sndStr a b))
      (Functor.whiskerRight α (StrictPullback.π₂ F G)) → IsTwoCell j k α

namespace ConcreteTwoCategory

section Objects

variable (K : ConcreteTwoCategory.{u, v})

/-- An object of a concrete 2-category: a category with a structure.

See more: bdh-conformal-nets-iv p.5
Convention: the 2-categories in which dicategory objects are taken are those of categories with structure, such as CAT and SMC. -/
structure Obj where
  /-- The underlying category. -/
  carrier : Type u
  /-- Its category structure. -/
  [category : Category.{v} carrier]
  /-- The structure. -/
  str : K.Str carrier

variable {K}

/-- The category underlying an object. -/
instance (X : K.Obj) : Category.{v} X.carrier := X.category

/-- A morphism of a concrete 2-category: a functor with a structure.

See more: bdh-conformal-nets-iv p.5
Convention: the 2-categories in which dicategory objects are taken are those of categories with structure, such as CAT and SMC. -/
structure Hom (X Y : K.Obj) where
  /-- The underlying functor. -/
  toFunctor : X.carrier ⥤ Y.carrier
  /-- The structure. -/
  str : K.MapStr X.str Y.str toFunctor

/-- Objects and morphisms of a concrete 2-category form a category. -/
instance : Category.{max u v} K.Obj where
  Hom := Hom
  id X := ⟨𝟭 X.carrier, K.idStr X.str⟩
  comp f g := ⟨f.toFunctor ⋙ g.toFunctor, K.compStr f.str g.str⟩
  id_comp f := congrArg (Hom.mk f.toFunctor) (K.id_compStr f.str)
  comp_id f := congrArg (Hom.mk f.toFunctor) (K.compStr_id f.str)
  assoc f g h := congrArg (Hom.mk _) (K.compStr_assoc f.str g.str h.str)

end Objects

end ConcreteTwoCategory

end FieldTheoryResults
