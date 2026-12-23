import Canon.AlgebraicTopology.FundamentalGroupoid.Functor
import Canon.AlgebraicTopology.FundamentalGroupoid.BasedLoops
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for the fundamental groupoid

The objects, morphisms, composition, identities and inverses of the groupoid
`Topology.fundamentalGroupoid.obj X` are spelled out in terms of points and classes of paths, as
is the functor induced by a continuous map.  The endomorphisms of a point are compared with the
fundamental group at that point.  In a simply connected space there is exactly one morphism
between any two points, in the two-point discrete space there is none between the two points, and
the endomorphisms of a point of the circle correspond to the integers.
-/

namespace Topology

universe u

open CategoryTheory

/-- The fundamental groupoid is Mathlib's functor. -/
theorem fundamentalGroupoid_eq :
    fundamentalGroupoid.{u} = FundamentalGroupoid.fundamentalGroupoidFunctor :=
  rfl

/-- The objects of the fundamental groupoid of `X` are the points of `X`. -/
theorem fundamentalGroupoid_exists_equiv_obj (X : TopCat.{u}) :
    ∃ e : fundamentalGroupoid.obj X ≃ X, ∀ x : X, e ⟨x⟩ = x :=
  ⟨FundamentalGroupoid.equiv X, fun _ => rfl⟩

variable {X : TopCat.{u}}

/-- Every morphism from `a` to `b` in the fundamental groupoid is the class of a path from the
point of `a` to the point of `b`. -/
theorem fundamentalGroupoid_hom_exists_mk {a b : fundamentalGroupoid.obj X} (p : a ⟶ b) :
    ∃ f : Path a.as b.as, p = Path.Homotopic.Quotient.mk f := by
  induction p using Quotient.inductionOn with | h f => exact ⟨f, rfl⟩

/-- Two paths give the same morphism of the fundamental groupoid exactly when they are homotopic
with fixed end points. -/
theorem fundamentalGroupoid_mk_eq_mk_iff {a b : fundamentalGroupoid.obj X}
    (f g : Path a.as b.as) :
    (Path.Homotopic.Quotient.mk f : a ⟶ b) = Path.Homotopic.Quotient.mk g ↔ f.Homotopic g :=
  Path.Homotopic.Quotient.eq

/-- The composite of the classes of two paths is the class of their concatenation. -/
theorem fundamentalGroupoid_mk_comp_mk {a b c : fundamentalGroupoid.obj X}
    (f : Path a.as b.as) (g : Path b.as c.as) :
    CategoryStruct.comp (X := a) (Y := b) (Z := c) (Path.Homotopic.Quotient.mk f)
      (Path.Homotopic.Quotient.mk g) = Path.Homotopic.Quotient.mk (f.trans g) :=
  rfl

/-- The identity of a point is the class of the constant path. -/
theorem fundamentalGroupoid_id (a : fundamentalGroupoid.obj X) :
    𝟙 a = (Path.Homotopic.Quotient.mk (Path.refl a.as) : a ⟶ a) :=
  rfl

/-- The inverse of the class of a path is the class of the reversed path. -/
theorem fundamentalGroupoid_inv_mk {a b : fundamentalGroupoid.obj X} (f : Path a.as b.as) :
    Groupoid.inv (X := a) (Y := b) (Path.Homotopic.Quotient.mk f) =
      Path.Homotopic.Quotient.mk f.symm :=
  rfl

/-- The functor induced by a continuous map `g` sends the point `x` to `g x`. -/
theorem fundamentalGroupoid_map_obj {Y : TopCat.{u}} (g : X ⟶ Y)
    (a : fundamentalGroupoid.obj X) : ((fundamentalGroupoid.map g).obj a).as = g a.as :=
  rfl

/-- The functor induced by a continuous map `g` sends the class of a path `f` to the class of
the path `g ∘ f`. -/
theorem fundamentalGroupoid_map_map {Y : TopCat.{u}} (g : X ⟶ Y)
    {a b : fundamentalGroupoid.obj X} (f : Path a.as b.as) :
    (fundamentalGroupoid.map g).map (Path.Homotopic.Quotient.mk f : a ⟶ b) =
      (Path.Homotopic.Quotient.mk (f.map g.hom.continuous) :
        (fundamentalGroupoid.map g).obj a ⟶ (fundamentalGroupoid.map g).obj b) :=
  rfl

/-- The endomorphisms of a point in the fundamental groupoid are the elements of the fundamental
group at that point, and composition is the product of the group. -/
theorem fundamentalGroupoid_exists_equiv_end (a : fundamentalGroupoid.obj X) :
    ∃ e : (a ⟶ a) ≃ fundamentalGroupAt X a.as,
      (∀ f : Path a.as a.as, e (Path.Homotopic.Quotient.mk f) = BasedLoopClass.mk f) ∧
      ∀ p q, e (p ≫ q) = e p * e q :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- In a simply connected space there is exactly one morphism between any two points. -/
theorem fundamentalGroupoid_nonempty_unique_hom {A : Type u} [TopologicalSpace A]
    [SimplyConnectedSpace A] (a b : fundamentalGroupoid.obj (TopCat.of A)) :
    Nonempty (Unique (a ⟶ b)) :=
  ⟨{ default := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.as b.as)
     uniq := fun _ => Subsingleton.elim (α := Path.Homotopic.Quotient a.as b.as) _ _ }⟩

/-- In the discrete space with two points there is no morphism from one point to the other. -/
theorem fundamentalGroupoid_isEmpty_hom_bool (a b : fundamentalGroupoid.obj (TopCat.of Bool))
    (hab : a.as ≠ b.as) : IsEmpty (a ⟶ b) := by
  refine ⟨fun p => ?_⟩
  induction p using Quotient.inductionOn with | h f => ?_
  have h := PreconnectedSpace.constant inferInstance f.continuous (x := 0) (y := 1)
  rw [f.source, f.target] at h
  exact hab h

/-- The endomorphisms of a point of the circle correspond to the integers. -/
theorem fundamentalGroupoid_nonempty_equiv_end_circle
    (a : fundamentalGroupoid.obj (TopCat.of Circle)) : Nonempty ((a ⟶ a) ≃ ℤ) :=
  ⟨(Circle.fundamentalGroupEquiv a.as).toEquiv.trans Multiplicative.toAdd⟩

end Topology
