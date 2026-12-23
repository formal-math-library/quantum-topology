import Canon.CategoryTheory.Collage.Objects

/-!
# The collage of a profunctor

For categories `M`, `N` and `P : Mᵒᵖ ⥤ N ⥤ Type v`, the collage has the objects and morphisms of
both, the elements of `P` as the morphisms from an object of `M` to one of `N`, and none back.  It
is `CategoryTheory.Join` when every value of `P` is a point.

## Main definitions

* `CategoryTheory.Collage P`: the collage.
* `CategoryTheory.Collage.mkFunctor`: functors out of it.
-/

universe v v' u u' u''

open Opposite

namespace CategoryTheory

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N]

namespace Collage

variable {P : Mᵒᵖ ⥤ N ⥤ Type v}

/-- The action on the left respects composition. -/
lemma map_comp_app {a a' a'' : M} (f : a ⟶ a') (g : a' ⟶ a'') (b : N)
    (h : (P.obj (op a'')).obj b) :
    (P.map (f ≫ g).op).app b h = (P.map f.op).app b ((P.map g.op).app b h) := by
  rw [op_comp, P.map_comp, NatTrans.comp_app]
  rfl

/-- The action on the right respects composition. -/
lemma obj_map_comp (a : M) {b b' b'' : N} (g : b ⟶ b') (h : b' ⟶ b'') (f : (P.obj (op a)).obj b) :
    (P.obj (op a)).map (g ≫ h) f = (P.obj (op a)).map h ((P.obj (op a)).map g f) := by
  rw [(P.obj (op a)).map_comp]
  rfl

/-- The collage as a category: no morphism goes from the second category to the first, and
composition is the action of `P` on both sides.

See more: lurie-htt p.115
Convention: the category over the arrow category that the source gives for a correspondence of two categories. -/
instance category : Category.{v} (Collage P) where
  Hom
    | .left a, .left a' => a ⟶ a'
    | .left a, .right b => (P.obj (op a)).obj b
    | .right _, .left _ => PEmpty
    | .right b, .right b' => b ⟶ b'
  id
    | .left a => 𝟙 a
    | .right b => 𝟙 b
  comp {x y z} f g :=
    match x, y, z, f, g with
    | .left _, .left _, .left _, f, g => (f : _ ⟶ _) ≫ g
    | .left _, .left _, .right c, f, g => ((P.map (f : _ ⟶ _).op).app c) g
    | .left a, .right _, .right _, f, g => (P.obj (op a)).map g f
    | .right _, .right _, .right _, f, g => (f : _ ⟶ _) ≫ g
    | .right _, .left _, _, f, _ => PEmpty.elim f
    | _, .right _, .left _, _, g => PEmpty.elim g
  id_comp {x y} f := by
    rcases x with a | b <;> rcases y with a' | b'
    · exact Category.id_comp _
    · change (P.map (𝟙 a).op).app b' f = f
      rw [show (𝟙 a).op = 𝟙 (op a) from rfl, P.map_id]
      rfl
    · exact PEmpty.elim f
    · exact Category.id_comp _
  comp_id {x y} f := by
    rcases x with a | b <;> rcases y with a' | b'
    · exact Category.comp_id _
    · change (P.obj (op a)).map (𝟙 b') f = f
      rw [(P.obj (op a)).map_id]
      rfl
    · exact PEmpty.elim f
    · exact Category.comp_id _
  assoc {w x y z} f g h := by
    rcases w with a | b <;> rcases x with a' | b' <;> rcases y with a'' | b'' <;>
      rcases z with a''' | b''' <;>
      first
        | exact PEmpty.elim f
        | exact PEmpty.elim g
        | exact PEmpty.elim h
        | exact Category.assoc _ _ _
        | skip
    · exact map_comp_app f g b''' h
    · exact (ConcreteCategory.congr_hom ((P.map (Quiver.Hom.op (f : a ⟶ a'))).naturality h) g).symm
    · exact (obj_map_comp a g h f).symm

/-- The first category in the collage. -/
def inclLeft : M ⥤ Collage P where
  obj := left
  map f := f

/-- The second category in the collage. -/
def inclRight : N ⥤ Collage P where
  obj := right
  map f := f

/-- A functor out of the collage: functors out of both categories and, compatibly with them, a
morphism for every element of `P`. -/
def mkFunctor {D : Type u''} [Category.{v'} D] (F : M ⥤ D) (G : N ⥤ D)
    (cross : ∀ a b, (P.obj (op a)).obj b → (F.obj a ⟶ G.obj b))
    (hF : ∀ {a a'} (f : a ⟶ a') b (x : (P.obj (op a')).obj b),
      cross a b ((P.map f.op).app b x) = F.map f ≫ cross a' b x)
    (hG : ∀ a {b b'} (g : b ⟶ b') (x : (P.obj (op a)).obj b),
      cross a b' ((P.obj (op a)).map g x) = cross a b x ≫ G.map g) : Collage P ⥤ D where
  obj
    | .left a => F.obj a
    | .right b => G.obj b
  map {x y} f :=
    match x, y, f with
    | .left _, .left _, f => F.map f
    | .left a, .right b, f => cross a b f
    | .right _, .right _, f => G.map f
  map_id x := by
    rcases x with a | b
    · exact F.map_id a
    · exact G.map_id b
  map_comp {x y z} f g := by
    rcases x with a | b <;> rcases y with a' | b' <;> rcases z with a'' | b'' <;>
      first
        | exact PEmpty.elim f
        | exact PEmpty.elim g
        | exact F.map_comp f g
        | exact G.map_comp f g
        | exact hF f _ g
        | exact hG _ g f

end Collage

end CategoryTheory
