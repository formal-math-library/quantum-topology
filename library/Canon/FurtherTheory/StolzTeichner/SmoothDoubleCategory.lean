import Canon.FurtherTheory.StolzTeichner.LocalBordism
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Smooth symmetric monoidal double categories

The targets of local field theories are double categories with a symmetric monoidal structure whose
objects and morphisms come in families over supermanifolds. The squares in a 2-category are an
example. In Segal's way, such a double category is a category over the shapes of bordisms: over a
shape are the grids of composable squares, in as many copies as there are labels.

## Main definitions

* `FurtherTheory.ShapedCategory`: categories with flip over the shapes, with their functors.
* `FurtherTheory.SmoothDoubleCategory`: smooth symmetric monoidal double categories.
* `FurtherTheory.ShapedCategory.Functor.Tensor`: the tensor product of functors to one of them.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace FurtherTheory

/-- A category with flip over the category of shapes: every object has an involution, natural in the
object, over the flip of its parameter space.

See more: stolz-teichner-supersymmetric-field-theories p.28, stolz-teichner-supersymmetric-field-theories p.46 -/
structure ShapedCategory where
  /-- The objects. -/
  carrier : Type 1
  [category : Category.{0} carrier]
  /-- The functor to the shapes. -/
  toShape : carrier ⥤ BordismShape.{0}
  /-- The flip. -/
  flip : ∀ x : carrier, x ⟶ x
  map_flip : ∀ x, toShape.map (flip x) = (toShape.obj x).flip
  flip_flip : ∀ x, flip x ≫ flip x = 𝟙 x
  flip_comp : ∀ {x y : carrier} (f : x ⟶ y), flip x ≫ f = f ≫ flip y

attribute [instance] ShapedCategory.category

/-- A functor over the shapes that preserves the flips.

See more: stolz-teichner-supersymmetric-field-theories p.28 -/
structure ShapedCategory.Functor (A B : ShapedCategory) extends A.carrier ⥤ B.carrier where
  comp_toShape : toFunctor ⋙ B.toShape = A.toShape
  map_flip : ∀ x, map (A.flip x) = B.flip (obj x)

namespace ShapedCategory

variable (A : ShapedCategory)

/-- The objects of `A` with a mark, `false` or `true`, at each cut of the first direction. -/
def MarkedObject : Type 1 :=
  Σ x : A.carrier, Fin ((A.toShape.obj x).2.1.len + 1) → Bool

instance : Category.{0} A.MarkedObject where
  Hom x y := {f : x.1 ⟶ y.1 // ∀ i, x.2 i = y.2 ((A.toShape.map f).2.1.toOrderHom i)}
  id x := ⟨𝟙 x.1, fun i => by rw [A.toShape.map_id]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => by rw [A.toShape.map_comp, f.2, g.2]; rfl⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The category `A` with marks at the cuts of the first direction. It is the product of `A` with
the category of two isomorphic objects: a functor on it is an invertible transformation between its
restrictions to the objects with the mark `false` and with the mark `true`, the values at the points
of which need not be isomorphic but only equivalent. -/
def marked : ShapedCategory where
  carrier := A.MarkedObject
  toShape :=
    { obj := fun x => A.toShape.obj x.1
      map := fun f => A.toShape.map f.1
      map_id := fun x => A.toShape.map_id x.1
      map_comp := fun f g => A.toShape.map_comp f.1 g.1 }
  flip x := ⟨A.flip x.1, fun i => by rw [A.map_flip]; rfl⟩
  map_flip x := A.map_flip x.1
  flip_flip x := Subtype.ext (A.flip_flip x.1)
  flip_comp f := Subtype.ext (A.flip_comp f.1)

/-- The functor that forgets the marks. -/
def forget : A.marked.Functor A where
  obj x := x.1
  map f := f.1
  comp_toShape := rfl
  map_flip _ := rfl

/-- The functor that gives all cuts the same mark. -/
def atEnd (b : Bool) : A.Functor A.marked where
  obj x := ⟨x, fun _ => b⟩
  map f := ⟨f, fun _ => rfl⟩
  comp_toShape := rfl
  map_flip _ := rfl

end ShapedCategory

section Segal

variable {C : Type 1} [Category.{0} C] (p : C ⥤ BordismShape.{0})

/-- The arrows `u` and `v` glue the object `c` from a chain of `k` and a chain of `l` morphisms,
which have the object `e` in common by the arrows `i` and `j`. -/
structure IsSegalGluing (q : SimplexCategory ⥤ BordismShape.{0}) (k l : ℕ) {e a b c : C}
    (i : e ⟶ a) (j : e ⟶ b) (u : a ⟶ c) (v : b ⟶ c) : Prop where
  left : p.IsHomLift (q.map (SimplexCategory.subinterval 0 k (by omega) : ⦋k⦌ ⟶ ⦋k + l⦌)) u
  right : p.IsHomLift (q.map (SimplexCategory.subinterval k l le_rfl : ⦋l⦌ ⟶ ⦋k + l⦌)) v
  comm : i ≫ u = j ≫ v

/-- The Segal condition in one direction: two chains of morphisms, of which the first ends where the
second begins, have a composite chain, which is unique up to a unique isomorphism. -/
def IsSegal (q : SimplexCategory ⥤ BordismShape.{0}) : Prop :=
  ∀ (k l : ℕ) {e a b : C} (i : e ⟶ a) (j : e ⟶ b),
    p.IsHomLift (q.map (SimplexCategory.subinterval k 0 le_rfl : ⦋0⦌ ⟶ ⦋k⦌)) i →
    p.IsHomLift (q.map (SimplexCategory.subinterval 0 0 (by omega) : ⦋0⦌ ⟶ ⦋l⦌)) j →
      (∃ (c : C) (u : a ⟶ c) (v : b ⟶ c), IsSegalGluing p q k l i j u v) ∧
      ∀ {c c' : C} (u : a ⟶ c) (v : b ⟶ c) (u' : a ⟶ c') (v' : b ⟶ c'),
        IsSegalGluing p q k l i j u v → IsSegalGluing p q k l i j u' v' →
          ∃! g : c ⟶ c', p.IsHomLift (𝟙 (q.obj ⦋k + l⦌)) g ∧ u ≫ g = u' ∧ v ≫ g = v'

/-- An object with `l` labels is the same as a family of `l` objects with one label. -/
def IsProductOfLabels : Prop :=
  ∀ (s : BordismShape.{0}) (l : ℕ) (a : Fin l → C),
    (∀ i, p.obj (a i) = s.labels.obj (op (.of 1))) →
      (∃ (c : C) (u : ∀ i, a i ⟶ c), p.obj c = s.labels.obj (op (.of l)) ∧
        ∀ i, p.IsHomLift (s.labels.map (FinPointed.proj l i).op) (u i)) ∧
      ∀ {c c' : C} (u : ∀ i, a i ⟶ c) (u' : ∀ i, a i ⟶ c'),
        p.obj c = s.labels.obj (op (.of l)) → p.obj c' = s.labels.obj (op (.of l)) →
        (∀ i, p.IsHomLift (s.labels.map (FinPointed.proj l i).op) (u i)) →
        (∀ i, p.IsHomLift (s.labels.map (FinPointed.proj l i).op) (u' i)) →
          ∃! g : c ⟶ c', p.IsHomLift (𝟙 (s.labels.obj (op (.of l)))) g ∧ ∀ i, u i ≫ g = u' i

end Segal

/-- A smooth symmetric monoidal double category: a category with flip over the shapes in which every
arrow is cartesian and every morphism of shapes to the shape of an object lifts, and which satisfies
the Segal conditions in both directions and for the labels.

Convention: this is our notion, after the Segal objects of Grady and Pavlov; nothing makes the double category a 2-category, as the bordisms are squares; grids of morphisms form groupoids and not spaces, as the algebras and bimodules of Stolz and Teichner do; the parameter spaces are all supermanifolds; that families can be glued from those over an open cover of the parameter space is not asked. -/
structure SmoothDoubleCategory extends ShapedCategory where
  exists_lift : ∀ (x : carrier) {s : BordismShape.{0}} (φ : s ⟶ toShape.obj x),
    ∃ (y : carrier) (f : y ⟶ x), toShape.IsHomLift φ f
  isStronglyCartesian : ∀ {x y : carrier} (f : x ⟶ y), toShape.IsStronglyCartesian (toShape.map f) f
  isSegal_first : ∀ s : BordismShape.{0}, IsSegal toShape s.first
  isSegal_second : ∀ s : BordismShape.{0}, IsSegal toShape s.second
  isProductOfLabels : IsProductOfLabels toShape

/-- The functor `F` is the tensor product of `F₁` and `F₂`: for each object `x` with `l` labels
there is an object `pair x` with twice as many, made of `F₁ x` and `F₂ x`, that becomes `F x` when
the two labels of each pair are identified, and these are natural in `x`. -/
structure ShapedCategory.Functor.Tensor {A B : ShapedCategory} (F₁ F₂ F : A.Functor B) where
  /-- The object made of the two values. -/
  pair : A.carrier → B.carrier
  /-- The first of them. -/
  fst : ∀ x, F₁.obj x ⟶ pair x
  /-- The second of them. -/
  snd : ∀ x, F₂.obj x ⟶ pair x
  /-- Their product. -/
  mul : ∀ x, F.obj x ⟶ pair x
  isHomLift_fst : ∀ x, B.toShape.IsHomLift ((A.toShape.obj x).labels.map
    (FinPointed.collapseLeft (A.toShape.obj x).size (A.toShape.obj x).size).op) (fst x)
  isHomLift_snd : ∀ x, B.toShape.IsHomLift ((A.toShape.obj x).labels.map
    (FinPointed.collapseRight (A.toShape.obj x).size (A.toShape.obj x).size).op) (snd x)
  isHomLift_mul : ∀ x, B.toShape.IsHomLift ((A.toShape.obj x).labels.map
    (FinPointed.ofPartial (m := (A.toShape.obj x).size + (A.toShape.obj x).size)
      (n := (A.toShape.obj x).size) (Fin.addCases some some)).op) (mul x)
  exists_pair : ∀ {x y : A.carrier} (f : x ⟶ y), ∃ g : pair x ⟶ pair y,
    F₁.map f ≫ fst y = fst x ≫ g ∧ F₂.map f ≫ snd y = snd x ≫ g ∧ F.map f ≫ mul y = mul x ≫ g

end FurtherTheory
