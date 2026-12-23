import Canon.AlgebraicGeometry.Stack.ActionPrestack
import Canon.Lemmas.AlgebraicGeometry.SquareRootScheme
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Checks of the action groupoids

The points over a scheme form a groupoid whose classes are the orbits and whose automorphism groups
are the stabilisers.  The group `μ₂` joins the square roots of `-1` over `ℚ` in one way, the point
has two automorphisms over `ℚ`, and the trivial group does not join `1` to `-1`.
-/

namespace AlgebraicGeometry.ActionPointSanity

open CategoryTheory Opposite CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

universe w u

section Laws

variable {S : Scheme.{u}} {G X T : Over S} [GrpObj G] [ModObj G X]

/-- Every morphism is invertible. -/
theorem isIso {x y : ActionPoint.{w} G X T} (f : x ⟶ y) : IsIso f :=
  ⟨⟨f.1⁻¹, inv_smul_eq_iff.2 f.2.symm⟩, Subtype.ext (inv_mul_cancel f.1),
    Subtype.ext (mul_inv_cancel f.1)⟩

/-- Two points are isomorphic exactly when they lie in one orbit. -/
theorem nonempty_iso_iff {x y : T ⟶ X} :
    Nonempty (ActionPoint.of.{w} (G := G) x ≅ .of y) ↔ y ∈ MulAction.orbit (T ⟶ G) x := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.hom.1, f.hom.2⟩
  · rintro ⟨g, hg⟩
    have := isIso (x := ActionPoint.of.{w} (G := G) x) (y := .of y) ⟨g, hg⟩
    exact ⟨asIso (X := ActionPoint.of.{w} (G := G) x) (Y := .of y) ⟨g, hg⟩⟩

/-- The automorphism group of a point is its stabiliser. -/
theorem exists_aut_mulEquiv (x : T ⟶ X) :
    ∃ e : Aut (ActionPoint.of.{w} (G := G) x) ≃* MulAction.stabilizer (T ⟶ G) x,
      ∀ f, (e f : T ⟶ G) = f.hom.1 :=
  ⟨{
    toFun f := ⟨f.hom.1, f.hom.2⟩
    invFun g :=
      have := isIso (x := ActionPoint.of.{w} (G := G) x) (y := .of x) ⟨g.1, g.2⟩
      asIso (X := ActionPoint.of.{w} (G := G) x) (Y := .of x) ⟨g.1, g.2⟩
    left_inv f := by ext; rfl
    right_inv g := rfl
    map_mul' f g := rfl }, fun _ => rfl⟩

/-- The prestack restricts a point by composition. -/
theorem actionPrestack_map {T' : Over S} (f : T' ⟶ T) (x : T ⟶ X) :
    ((actionPrestack.{w} G X).map f.op.toLoc).toFunctor.obj (ActionPoint.of x) =
      ActionPoint.of.{w} (G := G) (f ≫ x) :=
  rfl

end Laws

section Examples

open SquareRoots

/-- The group `μ₂` joins two square roots of `-1` in exactly one way. -/
theorem nonempty_unique_hom {T : Over (Spec (CommRingCat.of ℚ))}
    (x y : ActionPoint.{w} (squareRoots 1) (squareRoots (-1)) T) : Nonempty (Unique (x ⟶ y)) := by
  obtain ⟨g, hg, h⟩ := existsUnique_smul_eq x.point.down y.point.down
  exact ⟨⟨⟨g, hg⟩⟩, fun f => Subtype.ext (h f.1 f.2)⟩

attribute [local instance] ModObj.trivialAction in
/-- The point with the action of `μ₂` has an automorphism over `ℚ` besides the identity. -/
theorem nontrivial_aut :
    Nontrivial (Aut (ActionPoint.of.{w} (G := squareRoots 1)
      (𝟙 (𝟙_ (Over (Spec (CommRingCat.of ℚ))))))) := by
  obtain ⟨g, hg⟩ := exists_ne_one
  obtain ⟨e, -⟩ := exists_aut_mulEquiv.{w} (G := squareRoots 1)
    (𝟙 (𝟙_ (Over (Spec (CommRingCat.of ℚ)))))
  refine e.toEquiv.nontrivial_congr.2 ⟨⟨g, toUnit_unique _ _⟩, 1, fun h => hg ?_⟩
  exact congrArg Subtype.val h

attribute [local instance] ModObj.trivialAction in
/-- The trivial group joins only equal points. -/
theorem hom_trivial_iff {S : Scheme.{u}} {X T : Over S} (x y : T ⟶ X) :
    Nonempty (ActionPoint.of.{w} (G := 𝟙_ (Over S)) x ⟶ .of y) ↔ x = y := by
  constructor
  · rintro ⟨g, hg⟩
    rw [toUnit_unique g 1, one_smul] at hg
    exact hg
  · rintro rfl
    exact ⟨𝟙 _⟩

end Examples

end AlgebraicGeometry.ActionPointSanity
