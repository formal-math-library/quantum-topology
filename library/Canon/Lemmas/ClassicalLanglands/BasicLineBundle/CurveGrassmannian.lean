/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.StackLineBundle
import Canon.StatementNotions.AmpleLineBundle
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The affine Grassmannian over the stack of bundles

The affine Grassmannian `Gr_{G,x}` of a curve `X` at a point `x` parametrises the `G`-bundles on `X`
with a trivialisation away from `x`.  As a category over test schemes it maps to the stack of
bundles by forgetting the trivialisation.

## Main definitions

* `ClassicalLanglands.CurveGrassmannian x G`: the affine Grassmannian of the curve at `x`.
* `ClassicalLanglands.CurveGrassmannian.toBun`: the map `u_x` to the stack of bundles.
* `ClassicalLanglands.CurveGrassmannian.IsAmple`: ample line bundles on the affine Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- The **affine Grassmannian `Gr_{G,x}` of the curve `X` at `x`**, as a category over test schemes:
an object over `S` is a `G`-bundle on `X × S` with a trivialisation away from `x × S`, that is, a
section over the complement of `x × S`.  Its isomorphism classes over `Spec R` are the points of
`AlgebraicGeometry.pointGrassmannian x G` in `R`. -/
structure CurveGrassmannian where
  /-- The bundle on `X × S`. -/
  bundle : Bun X G
  /-- The trivialisation away from `x × S`. -/
  triv : Over.mk ((punctureAt x bundle.base).ι ≫ (X ⊗ bundle.base).hom) ⟶ bundle.torsor.tot
  triv_proj : triv ≫ bundle.torsor.proj = Over.homMk (punctureAt x bundle.base).ι

namespace CurveGrassmannian

variable {x G}

/-- A map of trivialised families: a map of families that respects the trivialisations. -/
@[ext]
structure Hom (a b : CurveGrassmannian x G) where
  /-- The map of families of bundles. -/
  map : a.bundle ⟶ b.bundle
  triv_map : a.triv ≫ (Bun.Hom.map map).hom = punctureMap x (Bun.Hom.base map) ≫ b.triv

instance : Category (CurveGrassmannian x G) where
  Hom := Hom
  id a :=
    { map := 𝟙 a.bundle
      triv_map := by
        have h : punctureMap x (𝟙 a.bundle.base) = 𝟙 _ := hom_ext_punctureAt (by
          rw [punctureMap_comp, whiskerLeft_id, Category.comp_id, Category.id_comp])
        exact (Category.comp_id _).trans
          ((congrArg (· ≫ a.triv) h).trans (Category.id_comp _)).symm }
  comp {a b c} f g :=
    { map := f.map ≫ g.map
      triv_map := by
        have h : punctureMap x (Bun.Hom.base f.map ≫ Bun.Hom.base g.map) =
            punctureMap x (Bun.Hom.base f.map) ≫ punctureMap x (Bun.Hom.base g.map) :=
          hom_ext_punctureAt (by
            rw [punctureMap_comp, Category.assoc, punctureMap_comp, ← Category.assoc,
              punctureMap_comp, Category.assoc, whiskerLeft_comp])
        refine Eq.trans ?_ (congrArg (· ≫ c.triv) h).symm
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) f.triv_map).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) g.triv_map).trans
            (Category.assoc _ _ _).symm))) }
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

/-- The map `u_x : Gr_{G,x} ⟶ Bun_G` that forgets the trivialisation. -/
@[simps]
def toBun : CurveGrassmannian x G ⥤ Bun X G where
  obj a := a.bundle
  map f := f.map

/-- A line bundle on the affine Grassmannian is **ample** if it is ample on every proper closed
subscheme, that is, on every family over a proper scheme `S` for which `S ⟶ Gr_{G,x}` is a
monomorphism: every other family is an inverse image of it in at most one way. -/
def IsAmple (N : StackModule (toBun (x := x) (G := G) ⋙ Bun.toBase)) : Prop :=
  N.IsLineBundle ∧ ∀ z : CurveGrassmannian x G, IsProper z.bundle.base.hom →
    (∀ w, Subsingleton (w ⟶ z)) → StatementNotions.IsAmple (N.obj z)

end CurveGrassmannian

end ClassicalLanglands
