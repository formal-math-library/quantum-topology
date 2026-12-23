import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Tests for the basepoint-free fundamental group of a path-connected space
-/

noncomputable section

namespace PathConnectedSpace.FundamentalGroupSanity

open FundamentalGroup (Concat)

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- `π₁(X)` is isomorphic to `π₁(X, x)` at every basepoint `x`. -/
theorem nonempty_mulEquiv_concat (x : X) :
    Nonempty (PathConnectedSpace.FundamentalGroup X ≃* Concat X x) :=
  ⟨fundamentalGroupMulEquiv X x⟩

/-- The isomorphism type of `π₁(X, x)` does not depend on `x`, through `π₁(X)`. -/
theorem nonempty_mulEquiv_concat_concat (x y : X) : Nonempty (Concat X x ≃* Concat X y) :=
  ⟨(fundamentalGroupMulEquiv X x).symm.trans (fundamentalGroupMulEquiv X y)⟩

/-- `π₁(X)` is the fundamental group at some point of `X`, with the product in which the class
of `f` times the class of `g` is the class of `f` followed by `g`. -/
theorem fundamentalGroup_eq_concat :
    ∃ x₀ : X, PathConnectedSpace.FundamentalGroup X = Concat X x₀ :=
  ⟨_, rfl⟩

/-- The comparison isomorphism is a change of basepoint: for some path `γ` from the basepoint of
`π₁(X)` to `x`, it sends the class of a loop `f` to the class of `γ⁻¹ · f · γ`. -/
theorem fundamentalGroupMulEquiv_mk (x : X) :
    ∃ γ : Path (PathConnectedSpace.nonempty (X := X)).some x,
      ∀ f : Path (PathConnectedSpace.nonempty (X := X)).some
          (PathConnectedSpace.nonempty (X := X)).some,
        fundamentalGroupMulEquiv X x (Concat.mk f) = Concat.mk (γ.symm.trans (f.trans γ)) :=
  ⟨somePath _ x, fun _ => rfl⟩

/-- The comparison isomorphisms preserve the unit and products of classes of loops. -/
theorem fundamentalGroupMulEquiv_mul (x : X) (a b : PathConnectedSpace.FundamentalGroup X) :
    fundamentalGroupMulEquiv X x (a * b) =
      fundamentalGroupMulEquiv X x a * fundamentalGroupMulEquiv X x b ∧
    fundamentalGroupMulEquiv X x 1 = 1 :=
  ⟨map_mul _ a b, map_one _⟩

omit [PathConnectedSpace X] in
/-- Every element of `π₁(X, x)` is the class of a loop at `x`. -/
theorem exists_mk_eq {x : X} (a : Concat X x) : ∃ f : Path x x, Concat.mk f = a := by
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective a
  induction b using Quotient.inductionOn with | h ℓ => ?_
  exact ⟨ℓ, rfl⟩

/-- At the basepoint of `π₁(X)` itself the comparison is an inner automorphism, conjugation by
the class of a loop: this is how far the identification of `π₁(X)` with `π₁(X, x)` is from being
canonical. -/
theorem fundamentalGroupMulEquiv_some :
    ∃ g : PathConnectedSpace.FundamentalGroup X, ∀ a : PathConnectedSpace.FundamentalGroup X,
      fundamentalGroupMulEquiv X (PathConnectedSpace.nonempty (X := X)).some a = g⁻¹ * a * g := by
  refine ⟨Concat.mk (somePath _ _), fun a => ?_⟩
  obtain ⟨f, rfl⟩ := exists_mk_eq a
  rw [mul_assoc, Concat.inv_mk, Concat.mk_mul_mk, Concat.mk_mul_mk]
  rfl

/-- The line is simply connected: `π₁(ℝ)` is trivial. -/
theorem subsingleton_real : Subsingleton (PathConnectedSpace.FundamentalGroup ℝ) :=
  ⟨fun _ _ => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩

/-- The subgroup `2πℤ` of the reals is infinite cyclic. -/
def zmultiplesTwoPiEquiv : AddSubgroup.zmultiples (2 * Real.pi) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * Real.pi)) (fun m n h => by
    have h' : (m : ℝ) * (2 * Real.pi) = n * (2 * Real.pi) := by simpa using h
    exact_mod_cast mul_right_cancel₀ (by positivity) h')).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom _))).symm

/-- The circle: `π₁(S¹) ≅ ℤ`. -/
theorem nonempty_mulEquiv_circle :
    Nonempty (PathConnectedSpace.FundamentalGroup Circle ≃* Multiplicative ℤ) :=
  ⟨(fundamentalGroupMulEquiv Circle 1).trans
    ((MulEquiv.inv' (_root_.FundamentalGroup Circle 1)).symm.trans
      (Circle.fundamentalGroupEquivZMultiples.trans
        ((MulEquiv.inv' (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))).symm.trans
          (AddEquiv.toMultiplicative zmultiplesTwoPiEquiv))))⟩

/-- `π₁(S¹)` is not trivial, unlike `π₁(ℝ)`. -/
theorem nontrivial_circle : Nontrivial (PathConnectedSpace.FundamentalGroup Circle) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_circle
  exact e.toEquiv.nontrivial

/-- `π₁(S¹)` and `π₁(ℝ)` are not isomorphic. -/
theorem isEmpty_mulEquiv_circle_real :
    IsEmpty (PathConnectedSpace.FundamentalGroup Circle ≃*
      PathConnectedSpace.FundamentalGroup ℝ) :=
  ⟨fun e => by
    have := subsingleton_real
    have := nontrivial_circle
    exact not_subsingleton _ e.toEquiv.subsingleton⟩

/-- The fundamental group of the circle is abelian, so there the choice of path does not
matter: at the basepoint of `π₁(S¹)` itself the comparison is the identity. -/
theorem fundamentalGroupMulEquiv_circle_some (a : PathConnectedSpace.FundamentalGroup Circle) :
    fundamentalGroupMulEquiv Circle (PathConnectedSpace.nonempty (X := Circle)).some a = a := by
  obtain ⟨g, hg⟩ := fundamentalGroupMulEquiv_some (X := Circle)
  obtain ⟨e⟩ := nonempty_mulEquiv_circle
  rw [hg a]
  apply e.injective
  rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

end PathConnectedSpace.FundamentalGroupSanity

end
