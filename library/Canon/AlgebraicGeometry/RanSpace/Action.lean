import Mathlib.Algebra.Category.Semigrp.Basic
import Mathlib.Data.Set.Finite.Basic

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- `RanPoints T`, the finite non-empty subsets of `T`: the `R`-points of the Ran space for
`T = X(R)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 46, prose, unnumbered.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
abbrev RanPoints (T : Type u) : Type u := {s : Set T // s.Finite ∧ s.Nonempty}

namespace RanPoints
variable {T T' : Type u}

/-- The semigroup structure of `RanPoints T` by union of points, `x * y = x ∪ y`.
It is written multiplicatively, not as `⊔`, because the target is `Semigrp` (`ranSpace`) and the
maps are `→ₙ*` (`RanPoints.map`), which need `Mul`. It also matches `Ran × Ran → Ran` as a
semigroup law. As a set, `x * y` is the join of `x` and `y` for the order `⊆` used below.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 46, prose, unnumbered.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
instance instCommSemigroup : CommSemigroup (RanPoints T) where
  mul x y := ⟨x.1 ∪ y.1, x.2.1.union y.2.1, x.2.2.mono Set.subset_union_left⟩
  mul_assoc x y z := Subtype.ext (Set.union_assoc x.1 y.1 z.1)
  mul_comm x y := Subtype.ext (Set.union_comm x.1 y.1)

/-- The one-point configuration `{a}`, the map `X → Ran(X)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 46, prose, unnumbered.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
def singleton (a : T) : RanPoints T := ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩

/-- The image `x ↦ f(x)` of finite sets, a semigroup map (`f(x ∪ y) = f(x) ∪ f(y)`).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 46, prose, unnumbered.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
def map (f : T → T') : RanPoints T →ₙ* RanPoints T' where
  toFun x := ⟨f '' x.1, x.2.1.image f, x.2.2.image f⟩
  map_mul' x y := Subtype.ext (Set.image_union f x.1 y.1)

end RanPoints

variable {C : Type*} [Category C] (X : C ⥤ Type u)

/-- The Ran space `Ran(X)` of a prestack `X` with its semigroup structure by union of points:
`R ↦ (RanPoints (X R), ∪)`, functorial by images, i.e. a semigroup object among prestacks.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 46, prose, unnumbered.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
def ranSpace : C ⥤ Semigrp.{u} where
  obj R := Semigrp.of (RanPoints (X.obj R))
  map f := Semigrp.ofHom (RanPoints.map (X.map f))
  map_id R := by
    ext x a
    simp only [RanPoints.map, CategoryTheory.Functor.map_id, id_apply, Set.image_id',
      Subtype.coe_eta, ConcreteCategory.hom_ofHom, MulHom.coe_mk, Semigrp.hom_id, MulHom.id_apply]
  map_comp f g := by
    ext x a
    simp only [RanPoints.map, Functor.map_comp, comp_apply, ConcreteCategory.hom_ofHom,
      MulHom.coe_mk, Set.mem_image, Semigrp.hom_comp, MulHom.coe_comp, Function.comp_apply,
      exists_exists_and_eq_and]

/-- A prestack over `Ran(X)` with enlargement along inclusions, the structure on which `act` is
defined: a prestack `total` with a projection `point : total → Ran X` natural in `R` and, for
`point g ⊆ y`, an element `enlarge g y` over `y`; enlargement is the identity at `y = point g`,
transitive, and compatible with base change. It has no group `G`, no curve and no torsors, and
`Ran(X)` itself is one (`enlarge g y = y`). Zhu's Ran Grassmannian `Gr_Ran(R) = {(x, E, β)}`
is its intended instance, with `point (x, E, β) = x` and
`enlarge (x, E, β) y = (y, E, β|_{X_R − Γ_y})`. The concrete `Gr_Ran` is
`AlgebraicGeometry.RanGrassmannian` (`AffineGrassmannian.BeilinsonDrinfeld.Ran`);
`AffineGrassmannian.Uniformization` does not build it. It is groupoid-valued and one universe up
(`Type (u + 1)`); its instance is `grRan` (`AffineGrassmannian.BeilinsonDrinfeld.RanAction`), on
its isomorphism classes over `pointsOver p ⋙ uliftFunctor`, with `point = ULift.up '' pts`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 53, prose, display (unlabeled).
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
structure RanRestrictionData where
  /-- The prestack (`Gr_Ran` in the intended instance). -/
  total : C ⥤ Type u
  /-- The projection to `Ran` (`(x, E, β) ↦ x` on `Gr_Ran`). -/
  point {R : C} : total.obj R → RanPoints (X.obj R)
  point_map {R R' : C} (f : R ⟶ R') (g : total.obj R) :
    point (total.map f g) = RanPoints.map (X.map f) (point g)
  /-- Enlargement to `y ⊇ point g` (on `Gr_Ran`, restriction of `β` to `X_R − Γ_y`). -/
  enlarge {R : C} (g : total.obj R) (y : RanPoints (X.obj R)) : point g ≤ y → total.obj R
  point_enlarge {R : C} (g : total.obj R) (y : RanPoints (X.obj R)) (h : point g ≤ y) :
    point (enlarge g y h) = y
  enlarge_self {R : C} (g : total.obj R) (h : point g ≤ point g) : enlarge g (point g) h = g
  enlarge_enlarge {R : C} (g : total.obj R) (y z : RanPoints (X.obj R)) (h : point g ≤ y)
    (h' : point (enlarge g y h) ≤ z) (h'' : point g ≤ z) :
    enlarge (enlarge g y h) z h' = enlarge g z h''
  map_enlarge {R R' : C} (f : R ⟶ R') (g : total.obj R) (y : RanPoints (X.obj R))
    (h : point g ≤ y) (h' : point (total.map f g) ≤ RanPoints.map (X.map f) y) :
    total.map f (enlarge g y h) = enlarge (total.map f g) (RanPoints.map (X.map f) y) h'

namespace RanRestrictionData
variable {X} (Gr : RanRestrictionData X)

/-- The prestack `Ran × total` (`Ran × Gr_Ran` in the intended instance).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 53, prose, display (unlabeled).
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
def prodRan : C ⥤ Type u where
  obj R := RanPoints (X.obj R) × Gr.total.obj R
  map f := TypeCat.ofHom fun p => (RanPoints.map (X.map f) p.1, Gr.total.map f p.2)
  map_id R := ConcreteCategory.hom_ext _ _ fun p => by
    ext a <;>
    simp only [RanPoints.map, CategoryTheory.Functor.map_id, id_apply, Set.image_id',
      Subtype.coe_eta, MulHom.coe_mk, Prod.mk.eta, TypeCat.ofHom_apply]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => by
    ext a
    · simp only [RanPoints.map, Functor.map_comp, comp_apply, MulHom.coe_mk, TypeCat.ofHom_apply,
        Set.mem_image, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, exists_exists_and_eq_and]
    · simp only [RanPoints.map, Functor.map_comp, comp_apply, MulHom.coe_mk, TypeCat.ofHom_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

/-- The abstract action for restriction data, not Zhu's map itself:
`act : Ran × total → total`, `(x, g) ↦ enlarge g (x ∪ point g)`, for any `RanRestrictionData`.
At the Ran Grassmannian (`grRan`, `AffineGrassmannian.BeilinsonDrinfeld.RanAction`) it is Zhu's
`(x, (y, E, β)) ↦ (x ∪ y, E, β|_{X_R − Γ_{x ∪ y}})` (`grRan_act` there).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.3,
p. 53, prose, display (unlabeled).
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
def act : Gr.prodRan ⟶ Gr.total where
  app _ := TypeCat.ofHom fun p => Gr.enlarge p.2 (p.1 * Gr.point p.2) Set.subset_union_right
  naturality R R' f := ConcreteCategory.hom_ext _ _ fun p => by
    change Gr.enlarge _ _ _ = Gr.total.map f (Gr.enlarge _ _ _)
    rw [Gr.map_enlarge f p.2 _ _
      (by rw [Gr.point_map]; exact Set.image_mono Set.subset_union_right)]
    congr 1
    rw [map_mul]
    exact congrArg (RanPoints.map (X.map f) p.1 * ·) (Gr.point_map f p.2)

end RanRestrictionData

end AlgebraicGeometry
