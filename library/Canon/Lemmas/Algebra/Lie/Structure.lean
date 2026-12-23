/-
Lie algebra structures on a module are the structures of Mathlib's Lie algebras.
-/
import Canon.Algebra.Lie.Structure
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Lie algebra structures and Mathlib's Lie algebras

A bilinear bracket on a module makes it a Lie algebra in the sense of `LieAlgebraStructure` exactly
if it comes from a Lie algebra in the sense of Mathlib's classes `LieRing` and `LieAlgebra`.

## Main result

* `LieAlgebraStructure.exists_bracket_eq_iff_exists_linearEquiv`
-/

universe v

namespace LieAlgebraStructure

variable {k : Type*} [CommRing k] {g : Type v} [AddCommGroup g] [Module k g]

/-- **Lie algebra structures are Mathlib's Lie algebras.**  A bilinear map is the bracket of a Lie
algebra structure on the module `g` exactly if a linear isomorphism from `g` to a Lie algebra of
Mathlib carries it to the bracket there. -/
theorem exists_bracket_eq_iff_exists_linearEquiv (b : g →ₗ[k] g →ₗ[k] g) :
    (∃ B : LieAlgebraStructure k g, B.bracket = b) ↔
      ∃ (L : Type v) (_ : LieRing L) (_ : LieAlgebra k L) (e : g ≃ₗ[k] L),
        ∀ x y, e (b x y) = ⁅e x, e y⁆ := by
  constructor
  · rintro ⟨B, rfl⟩
    have hskew (x y : g) : B.bracket x y = -B.bracket y x :=
      (LinearMap.IsAlt.neg B.bracket_self y x).symm
    let R : LieRing g :=
      { (inferInstance : AddCommGroup g) with
        bracket := fun x y => B.bracket x y
        add_lie := fun x y z => by rw [map_add, LinearMap.add_apply]
        lie_add := fun x y z => map_add _ _ _
        lie_self := B.bracket_self
        leibniz_lie := fun x y z => by
          rw [hskew x (B.bracket y z), hskew x z, map_neg, ← hskew (B.bracket z x) y,
            neg_eq_iff_add_eq_zero, add_left_comm, ← add_assoc]
          exact B.jacobi x y z }
    let A : LieAlgebra k g :=
      { (inferInstance : Module k g) with lie_smul := fun c x y => map_smul _ _ _ }
    exact ⟨g, R, A, LinearEquiv.refl k g, fun _ _ => rfl⟩
  · rintro ⟨L, _, _, e, he⟩
    refine ⟨⟨b, fun x => e.injective ?_, fun x y z => e.injective ?_⟩, rfl⟩
    · rw [he, lie_self, map_zero]
    · simp only [map_add, map_zero, he]
      rw [← lie_skew ⁅e x, e y⁆, ← lie_skew ⁅e y, e z⁆, ← lie_skew ⁅e z, e x⁆, ← neg_add, ← neg_add,
        neg_eq_zero]
      exact lie_jacobi _ _ _

end LieAlgebraStructure
