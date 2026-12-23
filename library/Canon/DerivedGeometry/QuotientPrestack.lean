import Canon.DerivedGeometry.ClassicalStack
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Action.End

/-!
# Quotient prestacks of group actions on functors of points

For a functor `G` from commutative `k`-algebras to groups acting on a functor `F` to sets, the
quotient prestack `[F/G]` has as `R`-points the action groupoid of `G(R)` on `F(R)`.  Its
stackification is the quotient stack.

## Main definitions

* `DerivedGeometry.affineGroupFunctor`: the group-valued functor of points of `Spec H`.
* `DerivedGeometry.ActedFunctor`: a functor to sets with an action of a functor to groups.
* `DerivedGeometry.ClassicalPrestack.quotient`: the quotient prestack.
* `DerivedGeometry.ClassicalPrestack.classifying`: the quotient of the point, whose points are
  the trivial torsors.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The functor of points of the affine group scheme `Spec H` of a commutative Hopf algebra `H`:
an algebra `R` goes to the group of algebra maps `H → R` under convolution.

See more: standard textbooks -/
noncomputable def affineGroupFunctor (H : Type u) [CommRing H] [HopfAlgebra k H] :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (HopfAlgebra.Points k H R)
  map f := GrpCat.ofHom (HopfAlgebra.pointsMap k H f.hom)
  map_id R := by ext g; rfl
  map_comp f g := by ext p; rfl

/-- A functor to sets with an action of a functor to groups, natural in the algebra. -/
structure ActedFunctor (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  /-- The functor acted on. -/
  space : CommAlgCat.{u} k ⥤ Type u
  /-- The action over each algebra. -/
  act (R : CommAlgCat.{u} k) : G.obj R →* Function.End (space.obj R)
  /-- The action commutes with change of algebra. -/
  natural {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G.obj R) (x : space.obj R) :
    space.map f (act R g x) = act S (G.map f g) (space.map f x)

namespace ActedFunctor

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- An equivariant map of functors with actions. -/
structure Hom (A B : ActedFunctor G) where
  /-- The map of functors. -/
  toNatTrans : A.space ⟶ B.space
  /-- It commutes with the actions. -/
  equivariant (R : CommAlgCat.{u} k) (g : G.obj R) (x : A.space.obj R) :
    toNatTrans.app R (A.act R g x) = B.act R g (toNatTrans.app R x)

variable (G) in
/-- The point with the trivial action. -/
def point : ActedFunctor G where
  space := (Functor.const _).obj PUnit.{u + 1}
  act _ := 1
  natural _ _ _ := rfl

/-- A point of the quotient prestack: an algebra and a point over it.  These are the objects of the
Grothendieck construction of the action groupoids of the points over each algebra.

See more: lurie-htt p.74 (the objects of the Grothendieck construction) -/
structure QuotientPoint (A : ActedFunctor G) : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The point. -/
  point : A.space.obj base

namespace QuotientPoint

variable {A : ActedFunctor G}

/-- A morphism of points of the quotient prestack: a map of algebras `f : R ⟶ S` and an element of
`G(S)` carrying the image of the source to the target, that is an isomorphism in the action groupoid
over `S`.

See more: lurie-htt p.74 (the morphisms of the Grothendieck construction) -/
@[ext]
structure Hom (a b : QuotientPoint A) where
  /-- The map of algebras. -/
  base : a.base ⟶ b.base
  /-- The group element. -/
  elem : G.obj b.base
  /-- It carries the pushed forward point to the target. -/
  act_map : A.act b.base elem (A.space.map base a.point) = b.point

instance category : Category.{u} (QuotientPoint A) where
  Hom := Hom
  id a :=
    { base := 𝟙 a.base
      elem := 1
      act_map := by rw [map_one, Functor.map_id_apply]; rfl }
  comp {a b c} f g :=
    { base := f.base ≫ g.base
      elem := g.elem * G.map g.base f.elem
      act_map := by
        rw [map_mul, Functor.map_comp_apply]
        change A.act _ g.elem (A.act _ (G.map g.base f.elem) _) = _
        rw [← A.natural, f.act_map, g.act_map] }
  id_comp f := Hom.ext (Category.id_comp _) <| by simp
  comp_id f := Hom.ext (Category.comp_id _) <| by simp
  assoc f g h := Hom.ext (Category.assoc _ _ _) <| by simp [mul_assoc]

variable (A) in
/-- The algebra under a point. -/
def forget : QuotientPoint A ⥤ CommAlgCat.{u} k where
  obj a := a.base
  map f := f.base

theorem exists_lift (a : QuotientPoint A) {S : CommAlgCat.{u} k} (f : a.base ⟶ S) :
    ∃ (b : QuotientPoint A) (φ : a ⟶ b), (forget A).IsHomLift f φ :=
  let φ : a ⟶ (⟨S, A.space.map f a.point⟩ : QuotientPoint A) :=
    { base := f, elem := 1, act_map := by rw [map_one]; rfl }
  ⟨_, φ, IsHomLift.map (forget A) φ⟩

theorem isStronglyCocartesian {a b : QuotientPoint A} (φ : a ⟶ b) :
    (forget A).IsStronglyCocartesian ((forget A).map φ) φ :=
  ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} (g : b.base ⟶ c.base) ψ h => by
    replace h : ψ.base = φ.base ≫ g := h
    refine ⟨⟨g, ψ.elem * (G.map g φ.elem)⁻¹, ?_⟩, ⟨rfl, ?_⟩, fun χ hχ => ?_⟩
    · have hb := congrArg (A.space.map g) φ.act_map
      rw [A.natural, ← Functor.map_comp_apply, ← h] at hb
      rw [← hb]
      refine Eq.trans ?_ ψ.act_map
      change (A.act c.base _ * A.act c.base _) _ = _
      rw [← map_mul, inv_mul_cancel_right]
    · exact Hom.ext h.symm (inv_mul_cancel_right ψ.elem (G.map g φ.elem))
    · obtain ⟨rfl, hc⟩ := hχ
      refine Hom.ext rfl ?_
      change χ.elem = ψ.elem * (G.map χ.base φ.elem)⁻¹
      subst hc
      exact (mul_inv_cancel_right χ.elem (G.map χ.base φ.elem)).symm

end QuotientPoint

end ActedFunctor

namespace ClassicalPrestack

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The quotient prestack `[F/G]` of a functor of points `F` by an action of a functor of groups
`G`: its `R`-points are the elements of `F(R)`, and an isomorphism from `x` to `y` is an element
`g` of `G(R)` with `g • x = y`.  It is not sheafified: that would be the quotient stack.

See more: standard textbooks
See more: ben-zvi-sakellaridis-venkatesh-relative p.152 (the quotient prestack) -/
def quotient (A : ActedFunctor G) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (ActedFunctor.QuotientPoint.forget A)
  exists_lift a _ f := a.exists_lift f
  isStronglyCocartesian φ := ActedFunctor.QuotientPoint.isStronglyCocartesian φ

/-- The morphism of quotient prestacks of an equivariant map: on points it is the map, and it
leaves group elements alone. -/
def quotientMap {A B : ActedFunctor G} (φ : A.Hom B) :
    (quotient A).toBasedCategory ⥤ᵇ (quotient B).toBasedCategory where
  obj a := ⟨a.base, φ.toNatTrans.app _ a.point⟩
  map {a b} f :=
    ⟨f.base, f.elem, by
      rw [← NatTrans.naturality_apply φ.toNatTrans, ← φ.equivariant, f.act_map]⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable (G) in
/-- The classifying prestack of a functor of groups: the quotient of the point.  Over each algebra
it has one point, the trivial torsor, whose automorphisms are the group.

See more: standard textbooks -/
abbrev classifying : ClassicalPrestack k :=
  quotient (ActedFunctor.point G)

end ClassicalPrestack

end DerivedGeometry
