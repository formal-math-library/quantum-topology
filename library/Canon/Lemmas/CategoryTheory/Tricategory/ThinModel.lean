import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Thin 2-categories with a monoid of 1-cells

For a type `O` and a monoid `M`, the strict 2-category `Cells O M` has the objects `O`, the
1-cells `M` between any two of them and exactly one 2-cell between any two parallel 1-cells.  Any
assignment of objects and 1-cells into it is a pseudofunctor, and two pseudofunctors are equal when
they agree on those.  These are carriers of models for counter-proofs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.ThinModel

/-- The objects of the thin 2-category. -/
structure Cells (O : Type) (M : Type) : Type where
  /-- The underlying object. -/
  pt : O

/-- The 1-cells of the thin 2-category. -/
structure Arr (M : Type) : Type where
  /-- The underlying element of the monoid. -/
  val : M

/-- Any two 1-cells are related by exactly one 2-cell. -/
instance arrCategory (M : Type) : Category.{0} (Arr M) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- There is at most one 2-cell. -/
instance subsingleton_hom {M : Type} (x y : Arr M) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton PUnit)

/-- There is at most one isomorphism. -/
instance subsingleton_iso {M : Type} (x y : Arr M) : Subsingleton (x ≅ y) :=
  ⟨fun _ _ => Iso.ext (Subsingleton.elim _ _)⟩

/-- The isomorphism between any two 1-cells. -/
def iso {M : Type} (x y : Arr M) : x ≅ y := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

variable {O M : Type} [Monoid M]

/-- The thin 2-category on `O` and `M`. -/
instance bicategory : Bicategory.{0, 0} (Cells O M) where
  Hom _ _ := Arr M
  id _ := ⟨1⟩
  comp f g := ⟨f.val * g.val⟩
  homCategory _ _ := arrCategory M
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

/-- Parallel 2-cells are equal. -/
instance subsingleton_twoHom {x y : Cells O M} (f g : x ⟶ y) : Subsingleton (f ⟶ g) :=
  subsingleton_hom (M := M) f g

/-- Parallel invertible 2-cells are equal. -/
instance subsingleton_twoIso {x y : Cells O M} (f g : x ⟶ y) : Subsingleton (f ≅ g) :=
  subsingleton_iso (M := M) f g

/-- The monoid laws make it strict. -/
instance strict : Bicategory.Strict (Cells O M) where
  id_comp f := congrArg Arr.mk (one_mul f.val)
  comp_id f := congrArg Arr.mk (mul_one f.val)
  assoc f g h := congrArg Arr.mk (mul_assoc f.val g.val h.val)
  leftUnitor_eqToIso _ := Subsingleton.elim _ _
  rightUnitor_eqToIso _ := Subsingleton.elim _ _
  associator_eqToIso _ _ _ := Subsingleton.elim _ _

variable {B : Type u} [Bicategory.{w, v} B]

/-- An assignment of objects and 1-cells is a pseudofunctor into a thin 2-category. -/
def functor (o : B → O) (m : ∀ {x y : B}, (x ⟶ y) → M) : B ⥤ᵖ Cells O M where
  obj x := ⟨o x⟩
  map f := ⟨m f⟩
  map₂ _ := PUnit.unit
  mapId _ := iso _ _
  mapComp _ _ := iso _ _

/-- Pseudofunctors into a thin 2-category agreeing on objects and 1-cells are equal. -/
theorem functor_ext {F G : B ⥤ᵖ Cells O M} (ho : ∀ x, (F.obj x).pt = (G.obj x).pt)
    (hm : ∀ {x y : B} (f : x ⟶ y), (show Arr M from F.map f).val = (show Arr M from G.map f).val) :
    F = G := by
  rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, Fid, Fcomp⟩, FId, FComp, F1, F2, F3, F4, F5⟩
  rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, Gid, Gcomp⟩, GId, GComp, G1, G2, G3, G4, G5⟩
  obtain rfl : Fo = Go := funext fun x => congrArg Cells.mk (ho x)
  obtain rfl : @Fm = @Gm := by funext x y f; exact congrArg Arr.mk (hm f)
  obtain rfl : @Fm₂ = @Gm₂ := by funext x y f g η; exact Subsingleton.elim _ _
  obtain rfl : FId = GId := funext fun _ => Subsingleton.elim _ _
  obtain rfl : @FComp = @GComp := by funext x y z f g; exact Subsingleton.elim _ _
  rfl

/-- A pseudofunctor of pairs into a thin 2-category is cubical once the images of a pair of
1-cells factor as first variable, then second. -/
theorem isCubical {A : Type u} [Bicategory.{w, v} A] (F : A × B ⥤ᵖ Cells O M)
    (h₁ : ∀ x, (show Arr M from F.map (𝟙 x)).val = 1)
    (h₂ : ∀ {a a' : A} {b b' b'' : B} (f : a ⟶ a') (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
      (show Arr M from F.map ((f ×ₘ g₁) ≫ (𝟙 a' ×ₘ g₂))).val =
        (show Arr M from F.map (f ×ₘ g₁)).val * (show Arr M from F.map (𝟙 a' ×ₘ g₂)).val)
    (h₃ : ∀ {a a' a'' : A} {b b' : B} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'') (g : b ⟶ b'),
      (show Arr M from F.map ((f₁ ×ₘ 𝟙 b) ≫ (f₂ ×ₘ g))).val =
        (show Arr M from F.map (f₁ ×ₘ 𝟙 b)).val * (show Arr M from F.map (f₂ ×ₘ g)).val) :
    F.IsCubical :=
  ⟨fun x => ⟨congrArg Arr.mk (h₁ x), Subsingleton.elim _ _⟩,
    fun f g₁ g₂ => ⟨congrArg Arr.mk (h₂ f g₁ g₂), Subsingleton.elim _ _⟩,
    fun f₁ f₂ g => ⟨congrArg Arr.mk (h₃ f₁ f₂ g), Subsingleton.elim _ _⟩⟩

/-- The product of 1-cells, as a pseudofunctor on pairs, for a commutative monoid. -/
def mul (M : Type) [CommMonoid M] : Cells PUnit M × Cells PUnit M ⥤ᵖ Cells PUnit M :=
  functor (fun _ => PUnit.unit) fun f => f.1.val * f.2.val

/-- The product of 1-cells is cubical. -/
theorem mul_isCubical (M : Type) [CommMonoid M] : (mul M).IsCubical :=
  isCubical _ (fun _ => mul_one (1 : M))
    (fun {a a' b b' b''} f g₁ g₂ => by
      show (f.val * 1) * (g₁.val * g₂.val) = (f.val * g₁.val) * (1 * g₂.val)
      simp only [mul_one, one_mul, mul_assoc])
    (fun {a a' a'' b b'} f₁ f₂ g => by
      show (f₁.val * f₂.val) * (1 * g.val) = (f₁.val * 1) * (f₂.val * g.val)
      simp only [mul_one, one_mul, mul_assoc])

end CategoryTheory.ThinModel
