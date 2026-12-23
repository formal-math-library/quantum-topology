/-
Diagrams of finitely cocomplete linear categories and their cocones.
-/
import Canon.CategoryTheory.Monoidal.Module.Rex
import Canon.TensorCat.DeligneKelly

/-!
# Diagrams of finitely cocomplete linear categories

A diagram has a finitely cocomplete linear category at every vertex of a shape, a functor at every
arrow and an isomorphism at every triangle.  A cocone on a linear category is a family of right
exact functors with isomorphisms at the arrows that are compatible at the triangles.  It is
universal if composition with it is an equivalence from right exact functors to cocones.

* `ComparisonTheorems.TCPresentation.RexDiagram`: diagrams.
* `ComparisonTheorems.TCPresentation.RexDiagram.Cocone`: the category of cocones.
* `ComparisonTheorems.TCPresentation.RexDiagram.Cocone.restrict`: composition with a cocone.
* `ComparisonTheorems.TCPresentation.RexDiagram.Cocone.IsUniversal`: universal cocones.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe v₃ v₂ v₁ w

namespace ComparisonTheorems.TCPresentation

set_option linter.checkUnivs false in
/-- A diagram of finitely cocomplete linear categories, functors and isomorphisms. -/
structure RexDiagram (k : Type w) [CommRing k] where
  /-- The vertices of the shape. -/
  vertex : Type v₁
  /-- The arrows of the shape. -/
  arrow : vertex → vertex → Type v₂
  /-- The triangles of the shape. -/
  triangle {x y z : vertex} : arrow x y → arrow y z → arrow x z → Sort v₃
  /-- The category at a vertex. -/
  obj : vertex → RexCat.{w, w, w + 1} k
  /-- The functor at an arrow. -/
  map {x y : vertex} : arrow x y → (obj x ⥤ obj y)
  /-- The isomorphism at a triangle. -/
  comp {x y z : vertex} {e : arrow x y} {f : arrow y z} {g : arrow x z} :
    triangle e f g → (map e ⋙ map f ≅ map g)

namespace RexDiagram

variable {k : Type w} [CommRing k] (D : RexDiagram.{v₃, v₂, v₁} k)

/-- A cocone on a diagram of finitely cocomplete linear categories. -/
structure Cocone (E : Type (w + 1)) [Category.{w} E] [Preadditive E] [Linear k E] where
  /-- The functor at a vertex. -/
  leg (x : D.vertex) : D.obj x ⥤ E
  /-- The functors are right exact. -/
  isRex (x : D.vertex) : rexFunctors k (D.obj x) E (leg x)
  /-- The isomorphism at an arrow. -/
  iso {x y : D.vertex} (e : D.arrow x y) : D.map e ⋙ leg y ≅ leg x
  /-- The isomorphisms are compatible at the triangles. -/
  iso_comp {x y z : D.vertex} {e : D.arrow x y} {f : D.arrow y z} {g : D.arrow x z}
    (t : D.triangle e f g) (a : D.obj x) :
    (leg z).map ((D.comp t).hom.app a) ≫ (iso g).hom.app a =
      (iso f).hom.app ((D.map e).obj a) ≫ (iso e).hom.app a

namespace Cocone

variable {D} {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]

/-- The functors of a cocone are additive. -/
instance additive_leg (c : D.Cocone E) (x : D.vertex) : (c.leg x).Additive :=
  (c.isRex x).1

/-- The functors of a cocone are linear. -/
instance linear_leg (c : D.Cocone E) (x : D.vertex) : (c.leg x).Linear k :=
  (c.isRex x).2.1

/-- The functors of a cocone are right exact. -/
instance preservesFiniteColimits_leg (c : D.Cocone E) (x : D.vertex) :
    PreservesFiniteColimits (c.leg x) :=
  (c.isRex x).2.2

/-- A morphism of cocones is a compatible family of natural transformations. -/
@[ext]
structure Hom (c d : D.Cocone E) where
  /-- The transformation at a vertex. -/
  app (x : D.vertex) : c.leg x ⟶ d.leg x
  /-- The transformations are compatible with the isomorphisms at the arrows. -/
  comm {x y : D.vertex} (e : D.arrow x y) (a : D.obj x) :
    (app y).app ((D.map e).obj a) ≫ (d.iso e).hom.app a = (c.iso e).hom.app a ≫ (app x).app a

/-- Cocones form a category. -/
@[simps]
instance : Category (D.Cocone E) where
  Hom := Hom
  id c := { app := fun x => 𝟙 _, comm := fun e a => by simp }
  comp f g :=
    { app := fun x => f.app x ≫ g.app x
      comm := fun e a => by
        rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, g.comm, ← Category.assoc, f.comm,
          Category.assoc] }

/-- Morphisms of cocones are equal if their transformations are. -/
@[ext]
theorem hom_ext {c d : D.Cocone E} {f g : c ⟶ d} (h : ∀ x, f.app x = g.app x) : f = g :=
  Hom.ext (funext h)

/-- Compatible natural isomorphisms form an isomorphism of cocones. -/
@[simps]
def isoMk {c d : D.Cocone E} (i : ∀ x, c.leg x ≅ d.leg x)
    (hi : ∀ {x y : D.vertex} (e : D.arrow x y) (a : D.obj x),
      (i y).hom.app ((D.map e).obj a) ≫ (d.iso e).hom.app a =
        (c.iso e).hom.app a ≫ (i x).hom.app a) : c ≅ d where
  hom := { app := fun x => (i x).hom, comm := hi }
  inv :=
    { app := fun x => (i x).inv
      comm := fun {x y} e a => by
        rw [← cancel_epi ((i y).hom.app _), Iso.hom_inv_id_app_assoc, reassoc_of% (hi e a),
          Iso.hom_inv_id_app, Category.comp_id] }
  hom_inv_id := hom_ext fun x => (i x).hom_inv_id
  inv_hom_id := hom_ext fun x => (i x).inv_hom_id

variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- A cocone composed with a right exact functor. -/
@[simps]
def postcomp (c : D.Cocone L) {F : L ⥤ E} (hF : rexFunctors k L E F) : D.Cocone E where
  leg x := c.leg x ⋙ F
  isRex x := rexFunctors_comp k E (c.isRex x) hF
  iso e := Functor.isoWhiskerRight (c.iso e) F
  iso_comp t a := by
    have h := congrArg F.map (c.iso_comp t a)
    rw [F.map_comp, F.map_comp] at h
    exact h

variable (E) in
/-- Composition of right exact functors with a cocone. -/
@[simps]
def restrict (c : D.Cocone L) : (rexFunctors k L E).FullSubcategory ⥤ D.Cocone E where
  obj F := c.postcomp F.property
  map f :=
    { app := fun x => Functor.whiskerLeft (c.leg x) f.hom
      comm := fun e a => (f.hom.naturality ((c.iso e).hom.app a)).symm }

/-- A cocone is universal if composition with it is an equivalence from right exact functors to
cocones. -/
def IsUniversal (c : D.Cocone L) : Prop :=
  ∀ (E : Type (w + 1)) [Category.{w} E] [Preadditive E] [Linear k E] [HasFiniteColimits E],
    (c.restrict E).IsEquivalence

end Cocone

end RexDiagram

end ComparisonTheorems.TCPresentation
