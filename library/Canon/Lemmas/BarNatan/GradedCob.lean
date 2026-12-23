/-
The category of smoothings with degree shifts and homogeneous morphisms.
-/
import Canon.Lemmas.BarNatan.Cob3Relations

/-!
# Smoothings with degree shifts

The morphisms of `BarNatan.Cob3l k` that are homogeneous, the degrees adding up under
composition, make up a category `BarNatan.GCob3l k` whose objects are the smoothings with a
degree shift: a morphism from `(O, n)` to `(O', n')` is a morphism of `Cob3l k` from `O` to
`O'` that is homogeneous of degree `n - n'` (Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, Section 6).  The category is preadditive, and forgetting the shifts is an additive
functor to `Cob3l k`.  An identity between morphisms of `GCob3l k` is an identity
between their underlying morphisms, so that the constructions of the invariance proof, carried
out in `GCob3l k`, produce morphisms of degree `0` between the shifted smoothings.
-/

open CategoryTheory

namespace BarNatan

/-- A smoothing with `k` boundary points together with a degree shift. -/
structure GCob3l (k : ℕ) : Type 1 where
  /-- The smoothing. -/
  smoothing : Smoothing k
  /-- The degree shift. -/
  shift : ℤ

namespace GCob3l

variable {k : ℕ}

/-- The morphisms between two smoothings with degree shifts: the morphisms of `Cob3l k` that
are homogeneous of degree the difference of the shifts. -/
noncomputable instance : Category.{0} (GCob3l k) where
  Hom X Y := Cob3l.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)
  id X := ⟨𝟙 _, by
    rw [sub_self]
    exact Cob3l.id_mem_homogeneous _⟩
  comp f g := ⟨f.1 ≫ g.1, by
    have h := Cob3l.comp_mem_homogeneous f.2 g.2
    rwa [sub_add_sub_cancel] at h⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- The underlying morphism of `Cob3l k`. -/
def Hom.val {X Y : GCob3l k} (f : X ⟶ Y) : Cob3l.of X.smoothing ⟶ Cob3l.of Y.smoothing :=
  Subtype.val f

/-- The underlying morphism of a morphism of `GCob3l k` is homogeneous. -/
theorem Hom.val_mem {X Y : GCob3l k} (f : X ⟶ Y) :
    Hom.val f ∈ Cob3l.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift) :=
  Subtype.property f

/-- Two morphisms of `GCob3l k` with the same underlying morphism are equal. -/
theorem hom_ext {X Y : GCob3l k} {f g : X ⟶ Y} (h : Hom.val f = Hom.val g) : f = g :=
  Subtype.ext h

/-- A homogeneous morphism of `Cob3l k` of degree the difference of the shifts, as a morphism
of `GCob3l k`. -/
def homOf {X Y : GCob3l k} (f : Cob3l.of X.smoothing ⟶ Cob3l.of Y.smoothing)
    (hf : f ∈ Cob3l.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
theorem val_comp {X Y Z : GCob3l k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.val (f ≫ g) = Hom.val f ≫ Hom.val g :=
  rfl

/-- Homogeneous morphisms of a given degree are added as morphisms of `Cob3l k`. -/
noncomputable instance : Preadditive (GCob3l k) where
  homGroup X Y := inferInstanceAs
    (AddCommGroup (Cob3l.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- Forgetting the degree shifts: the functor from `GCob3l k` to `Cob3l k`. -/
noncomputable def forget (k : ℕ) : GCob3l k ⥤ Cob3l k where
  obj X := Cob3l.of X.smoothing
  map f := Hom.val f

/-- Forgetting the degree shifts is additive. -/
instance : (forget k).Additive where

/-- The class of a cobordism as a morphism between shifted smoothings, when the degree of the
cobordism is the difference of the shifts. -/
noncomputable def homMk {O O' : Smoothing k} (C : Cobordism O O') (n n' : ℤ)
    (h : C.degree = n - n') : (⟨O, n⟩ : GCob3l k) ⟶ ⟨O', n'⟩ :=
  homOf (Cob3l.homMk C) (h ▸ Cob3l.homMk_mem_homogeneous C)

end GCob3l

end BarNatan
