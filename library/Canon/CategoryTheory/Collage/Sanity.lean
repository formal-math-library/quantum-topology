import Canon.CategoryTheory.Collage
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Products.Basic

/-!
# Tests of the collage of a profunctor

The profunctor is recovered with both actions as the hom profunctor between the two inclusions,
which are fully faithful; functors out are determined by their restrictions and their values on
the elements; the collage of the profunctor with one element everywhere is the join.
-/

namespace Canon.CollageTests

open CategoryTheory Opposite

universe v u u' w

section General

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N] {P : Mᵒᵖ ⥤ N ⥤ Type v}

/-- An element of the profunctor, read as a morphism of the collage. -/
def edge {a : M} {b : N} (x : (P.obj (op a)).obj b) :
    (Collage.left a : Collage P) ⟶ Collage.right b :=
  x

/-- The first category sits fully in the collage. -/
theorem inclLeft_fullyFaithful :
    (Collage.inclLeft (P := P)).Full ∧ (Collage.inclLeft (P := P)).Faithful :=
  ⟨⟨fun f => ⟨f, rfl⟩⟩, ⟨fun h => h⟩⟩

/-- The second category sits fully in the collage. -/
theorem inclRight_fullyFaithful :
    (Collage.inclRight (P := P)).Full ∧ (Collage.inclRight (P := P)).Faithful :=
  ⟨⟨fun f => ⟨f, rfl⟩⟩, ⟨fun h => h⟩⟩

/-- No morphism goes from an object of the second category to one of the first. -/
theorem right_to_left_isEmpty (a : M) (b : N) :
    IsEmpty ((Collage.right b : Collage P) ⟶ Collage.left a) :=
  ⟨fun f => (f : PEmpty.{v + 1}).elim⟩

/-- An object of the first category is never isomorphic to one of the second. -/
theorem left_not_iso_right (a : M) (b : N) :
    IsEmpty ((Collage.left a : Collage P) ≅ Collage.right b) :=
  ⟨fun e => (right_to_left_isEmpty a b).false e.inv⟩

/-- The morphisms from the first category to the second are the profunctor, naturally in both
variables: composition on either side is the corresponding action. -/
theorem profunctor_recovered :
    Nonempty ((Collage.inclLeft (P := P)).op ⋙ coyoneda ⋙
      (Functor.whiskeringLeft N (Collage P) (Type v)).obj Collage.inclRight ≅ P) :=
  ⟨NatIso.ofComponents (fun a => NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by ext; rfl)) (fun _ => by ext; rfl)⟩

/-- Going along a morphism of the first category, through an element and along one of the second
is acting on the element on both sides. -/
theorem comp_comp {a a' : M} {b b' : N} (f : a ⟶ a') (x : (P.obj (op a')).obj b) (g : b ⟶ b') :
    (Collage.inclLeft (P := P)).map f ≫
      edge x ≫ Collage.inclRight.map g =
      (P.obj (op a)).map g ((P.map f.op).app b x) :=
  (Category.assoc _ _ _).symm

variable {D : Type w} [Category.{v} D]

/-- A functor out built from two functors and the values on the elements restricts to them. -/
theorem mkFunctor_restrict (F : M ⥤ D) (G : N ⥤ D)
    (cross : ∀ a b, (P.obj (op a)).obj b → (F.obj a ⟶ G.obj b))
    (hF : ∀ {a a'} (f : a ⟶ a') b (x : (P.obj (op a')).obj b),
      cross a b ((P.map f.op).app b x) = F.map f ≫ cross a' b x)
    (hG : ∀ a {b b'} (g : b ⟶ b') (x : (P.obj (op a)).obj b),
      cross a b' ((P.obj (op a)).map g x) = cross a b x ≫ G.map g) :
    Collage.inclLeft ⋙ Collage.mkFunctor F G cross hF hG = F ∧
      Collage.inclRight ⋙ Collage.mkFunctor F G cross hF hG = G ∧
      ∀ a b (x : (P.obj (op a)).obj b), (Collage.mkFunctor F G cross hF hG).map
        (edge x) = cross a b x :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Every functor out of the collage is of this form. -/
theorem mkFunctor_unique (H : Collage P ⥤ D) :
    H = Collage.mkFunctor (Collage.inclLeft ⋙ H) (Collage.inclRight ⋙ H)
      (fun a b x => H.map (edge x))
      (fun f _ x => H.map_comp (Collage.inclLeft.map f) (edge x))
      (fun _ _ _ g x => H.map_comp (edge x) (Collage.inclRight.map g)) := by
  fapply CategoryTheory.Functor.ext
  · rintro (a | b) <;> rfl
  · rintro (a | b) (a' | b') f
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact PEmpty.elim f
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end General

section Join

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N]

/-- The profunctor with one element everywhere. -/
abbrev point : Mᵒᵖ ⥤ N ⥤ Type v := (Functor.const Mᵒᵖ).obj ((Functor.const N).obj PUnit)

/-- Its collage, sent into the join. -/
def toJoin : Collage (point (M := M) (N := N)) ⥤ Join M N :=
  Collage.mkFunctor (Join.inclLeft M N) (Join.inclRight M N) (fun a b _ => Join.edge a b)
    (fun {_ _} _ _ _ => rfl) (fun _ {_ _} _ _ => rfl)

/-- The join, sent into the collage. -/
def ofJoin : Join M N ⥤ Collage (point (M := M) (N := N)) :=
  Join.mkFunctor Collage.inclLeft Collage.inclRight
    { app := fun _ => (PUnit.unit : PUnit.{v + 1})
      naturality := fun _ _ _ => rfl }

/-- The collage of the profunctor with one element everywhere is the join. -/
theorem point_equivalence_join :
    Nonempty (Collage (point (M := M) (N := N)) ≌ Join M N) := by
  refine ⟨CategoryTheory.Equivalence.mk toJoin ofJoin ?_ ?_⟩
  · refine eqToIso ?_
    fapply CategoryTheory.Functor.ext
    · rintro (a | b) <;> rfl
    · rintro (a | b) (a' | b') f
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact PEmpty.elim f
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine eqToIso ?_
    fapply CategoryTheory.Functor.ext
    · rintro (a | b) <;> rfl
    · rintro (a | b) (a' | b') f
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact PEmpty.elim f
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- For the profunctor with one element everywhere there is a morphism from each object of the
first category to each of the second, so the collage is no disjoint union. -/
theorem point_edge (a : M) (b : N) :
    Nonempty ((Collage.left a : Collage ((Functor.const Mᵒᵖ).obj
      ((Functor.const N).obj (PUnit.{v + 1})))) ⟶ Collage.right b) :=
  ⟨(PUnit.unit : PUnit.{v + 1})⟩

/-- For the profunctor without elements there is no morphism between the two categories, so the
collage is then no join. -/
theorem empty_no_edge (a : M) (b : N) :
    IsEmpty ((Collage.left a : Collage ((Functor.const Mᵒᵖ).obj
      ((Functor.const N).obj (PEmpty.{v + 1})))) ⟶ Collage.right b) :=
  ⟨fun f => (f : PEmpty.{v + 1}).elim⟩

end Join

section HomProfunctor

/-- For the hom profunctor of types, following a constant map and then the identity element gives
the constant map, not the identity. -/
theorem homProfunctor_precomp :
    (Collage.inclLeft (P := coyoneda (C := Type))).map (↾fun _ : Bool => true) ≫
      edge (P := coyoneda (C := Type)) (a := Bool) (b := Bool) (𝟙 Bool) ≠
      edge (P := coyoneda (C := Type)) (a := Bool) (b := Bool) (𝟙 Bool) := by
  intro h
  exact Bool.noConfusion (ConcreteCategory.congr_hom (C := Type) (X := Bool) (Y := Bool) h false)

/-- Following the identity element and then negation gives negation, not the identity. -/
theorem homProfunctor_postcomp :
    edge (P := coyoneda (C := Type)) (a := Bool) (b := Bool) (𝟙 Bool) ≫
      (Collage.inclRight (P := coyoneda (C := Type))).map (↾not) ≠
      edge (P := coyoneda (C := Type)) (a := Bool) (b := Bool) (𝟙 Bool) := by
  intro h
  exact Bool.noConfusion (ConcreteCategory.congr_hom (C := Type) (X := Bool) (Y := Bool) h false)

/-- Two elements give two morphisms, so this collage is not the join. -/
theorem homProfunctor_two_edges :
    ¬ Subsingleton ((Collage.left Bool : Collage (coyoneda (C := Type))) ⟶ Collage.right Bool) := by
  intro h
  exact Bool.noConfusion (ConcreteCategory.congr_hom (C := Type) (X := Bool) (Y := Bool)
    (h.elim (edge (𝟙 Bool)) (edge (↾not))) false)

end HomProfunctor

end Canon.CollageTests
