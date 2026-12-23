/-
Categories and monoids as objects of the 2-category of categories.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.Algebra.Group.Prod
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Categories and monoids as objects

The 2-category of categories has as objects the category with one morphism, any other category and
any monoid. A family of isomorphisms is an invertible 2-morphism there when it is natural; between
functors to a monoid that agree on arrows, identities are.
-/

noncomputable section

namespace FieldTheoryResults.BraidedDicategory

open CategoryTheory ConcreteTwoCategory

/-- The category with one object and one morphism as an object of `cat`. -/
abbrev point : ConcreteTwoCategory.cat.{0, 0}.Obj := { carrier := Discrete PUnit, str := ⟨⟩ }

/-- A category as an object of `cat`. -/
abbrev category (M : Type) [Category.{0} M] : ConcreteTwoCategory.cat.{0, 0}.Obj :=
  { carrier := M, str := ⟨⟩ }

/-- The functor to the point. -/
abbrev toPoint (X : ConcreteTwoCategory.cat.{0, 0}.Obj) : X ⟶ point :=
  ⟨(Functor.const _).obj ⟨⟨⟩⟩, ⟨⟩⟩

/-- Two morphisms to the point are equal. -/
theorem toPoint_ext {X : ConcreteTwoCategory.cat.{0, 0}.Obj} (f g : X ⟶ point) : f = g :=
  hom_eq_of_sigma (Sigma.ext (CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)) HEq.rfl)

/-- Two arrows of the point with the same ends are equal. -/
theorem point_hom_ext {a b : point.carrier} (f g : a ⟶ b) : f = g := Subsingleton.elim _ _

/-- An arrow of the point is invertible. -/
theorem isIso_point {a b : point.carrier} (f : a ⟶ b) : IsIso f :=
  ⟨⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A natural family of isomorphisms is an invertible 2-morphism of `cat`. -/
theorem isTwoIso_of_natural {X Y : ConcreteTwoCategory.cat.{0, 0}.Obj} {f g : X ⟶ Y}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (h : ∀ {x y : X.carrier} (m : x ⟶ y), Hom.map f m ≫ (φ y).hom = (φ x).hom ≫ Hom.map g m) :
    IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ (fun m => h m), trivial, fun _ => rfl⟩

section Monoids

variable {M : Type} [Monoid M]

/-- The element of an arrow. -/
abbrev element {a b : SingleObj M} (m : a ⟶ b) : M := m

/-- Identities are natural between morphisms to a monoid that agree on every arrow. -/
theorem isTwoIso_refl {X : ConcreteTwoCategory.cat.{0, 0}.Obj} (f g : X ⟶ category (SingleObj M))
    (φ : ∀ x, Hom.obj f x ≅ Hom.obj g x) (hφ : ∀ x, element (φ x).hom = 1)
    (h : ∀ {x y : X.carrier} (m : x ⟶ y), element (Hom.map f m) = element (Hom.map g m)) :
    IsTwoIso f g φ :=
  isTwoIso_of_natural fun {x y} m => by
    change element (φ y).hom * element (Hom.map f m) =
      element (Hom.map g m) * element (φ x).hom
    rw [hφ, hφ, one_mul, mul_one]
    exact h m

/-- A morphism out of pairs of elements from a homomorphism of two variables. -/
def pairMap {P : Type} [Category.{0} P] (F G : SingleObj M ⥤ P) (v : M × M →* M) :
    StrictPullback F G ⥤ SingleObj M where
  obj _ := SingleObj.star M
  map m := v (m.fst, m.snd)
  map_id _ := v.map_one
  map_comp m n := v.map_mul (n.fst, n.snd) (m.fst, m.snd)

end Monoids

end FieldTheoryResults.BraidedDicategory

end
