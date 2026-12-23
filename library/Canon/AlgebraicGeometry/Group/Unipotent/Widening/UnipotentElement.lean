import Canon.AlgebraicGeometry.Group.Unipotent
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.UnipotentElementWidening

/-- The ring element `3 ∈ ℤ/4` is unipotent: `3 - 1 = 2` and `2 ^ 2 = 0`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem isUnipotent_three_zmod_four : IsUnipotent (3 : ZMod 4) :=
  ⟨2, by decide⟩

/-- The unipotent element `3 ∈ ℤ/4` is not `1`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem three_ne_one_zmod_four : (3 : ZMod 4) ≠ 1 := by
  decide

/-- Read at `n = 1` (`3 ∈ GL_1(ℤ/4)`; that `ℤ/4` is no `M_n(k)` for other `n` is not proved here),
the assumption that is dropped fails at this instance: `ℤ/4` is not a field (`2` has no
inverse).
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem not_isField_zmod_four : ¬ IsField (ZMod 4) := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (show (2 : ZMod 4) ≠ 0 by decide)
  revert b
  decide

/-- The case `n = 1`: over a field `k` (`GL_1(k) = k^×`), an
element is unipotent iff it is `1`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem isUnipotent_iff_eq_one_of_field {k : Type*} [Field k] (a : k) :
    IsUnipotent a ↔ a = 1 := by
  change IsNilpotent (a - 1) ↔ a = 1
  rw [isNilpotent_iff_eq_zero, sub_eq_zero]

/-- The witness of width for `IsUnipotent`: in the ring `ℤ/4`, which is not a field, the element
`3 ≠ 1` is unipotent. (That in a field no element but `1` is unipotent is
`isUnipotent_iff_eq_one_of_field`, not this statement.)
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem isUnipotent_widening :
    IsUnipotent (3 : ZMod 4) ∧ (3 : ZMod 4) ≠ 1 ∧ ¬ IsField (ZMod 4) :=
  ⟨isUnipotent_three_zmod_four, three_ne_one_zmod_four, not_isField_zmod_four⟩

/-- The constant group functor `R ↦ ℤ/2` on commutative `F_2`-algebras (every map goes to the
identity). It is not affine (`not_isCorepresentable_constZModTwo`).
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
def constZModTwo : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The `F_2`-point of `constZModTwo` that is not the unit: `1 ∈ ℤ/2`, written multiplicatively.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
def constZModTwoPoint : constZModTwo.obj (.of (ZMod 2) (ZMod 2)) :=
  (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2))

/-- The point `constZModTwoPoint` is not the unit of the group.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem constZModTwoPoint_ne_one : constZModTwoPoint ≠ 1 := by
  change (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 0
  decide

/-- The point `g = constZModTwoPoint` of the constant functor `R ↦ ℤ/2` over `F_2` is unipotent:
under any representation `ρ`, `x = ρ(g)` has `x^2 = 1`, so `(x - 1)^2 = x^2 - 2x + 1 = 0` in
characteristic `2`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem isUnipotentPoint_constZModTwoPoint :
    AffineGroupScheme.IsUnipotentPoint (K := ZMod 2) constZModTwo constZModTwoPoint := by
  intro n ρ
  have hg : constZModTwoPoint * constZModTwoPoint = 1 := rfl
  set x := Units.val (α := Module.End (CommAlgCat.of (ZMod 2) (ZMod 2))
    (CommAlgCat.of (ZMod 2) (ZMod 2) ⊗[ZMod 2] (Fin n → ZMod 2)))
    ((ρ.app (.of (ZMod 2) (ZMod 2))).hom constZModTwoPoint) with hx
  have hx2 : x * x = 1 := by
    have hu : (ρ.app (.of (ZMod 2) (ZMod 2))).hom constZModTwoPoint *
        (ρ.app (.of (ZMod 2) (ZMod 2))).hom constZModTwoPoint = 1 := by
      rw [← map_mul, hg, map_one]
    exact congrArg (Units.val (α := Module.End (CommAlgCat.of (ZMod 2) (ZMod 2))
      (CommAlgCat.of (ZMod 2) (ZMod 2) ⊗[ZMod 2] (Fin n → ZMod 2)))) hu
  have h2 : (2 : Module.End (CommAlgCat.of (ZMod 2) (ZMod 2))
      (CommAlgCat.of (ZMod 2) (ZMod 2) ⊗[ZMod 2] (Fin n → ZMod 2))) = 0 := by
    rw [← map_ofNat (algebraMap (CommAlgCat.of (ZMod 2) (ZMod 2))
      (Module.End (CommAlgCat.of (ZMod 2) (ZMod 2))
        (CommAlgCat.of (ZMod 2) (ZMod 2) ⊗[ZMod 2] (Fin n → ZMod 2)))) 2]
    exact (congrArg _ (show (2 : CommAlgCat.of (ZMod 2) (ZMod 2)) = 0 from rfl)).trans
      (map_zero _)
  have key : ∀ {A : Type} [Ring A] (y : A), y * y = 1 → (2 : A) = 0 →
      (y - 1) * (y - 1) = 0 := by
    intro A _ y hy hA
    have hyy : y + y = 0 := by
      rw [← two_mul, hA, zero_mul]
    rw [sub_mul, mul_sub, mul_sub, hy, mul_one, one_mul, mul_one,
      show (1 : A) - y - (y - 1) = (1 + 1) - (y + y) by abel, one_add_one_eq_two, hA, hyy,
      sub_zero]
  exact ⟨2, (sq _).trans (key x hx2 h2)⟩

/-- The assumption that is dropped fails at this instance: the constant functor `R ↦ ℤ/2` is not
corepresentable, so it is no affine group scheme. A corepresenting algebra `A` would give
`Hom(A, 0) ≃ ℤ/2`, but there is one map to the zero algebra and `ℤ/2` has two elements.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Baker, Notes on Hopf algebras over fields, 3.10; Baumann and Riche, Notes on the geometric
Satake equivalence, arXiv:1703.07288.
Catalogue: nt-def-unipotent-element. -/
theorem not_isCorepresentable_constZModTwo :
    ¬ (constZModTwo ⋙ forget GrpCat).IsCorepresentable := by
  intro h
  have hsub : Subsingleton ((constZModTwo ⋙ forget GrpCat).coreprX ⟶
      CommAlgCat.of (ZMod 2) PUnit.{1}) :=
    ⟨fun f g => CommAlgCat.hom_ext (AlgHom.ext fun _ => Subsingleton.elim _ _)⟩
  let e := (constZModTwo ⋙ forget GrpCat).corepresentableBy.homEquiv
    (Y := CommAlgCat.of (ZMod 2) PUnit.{1})
  have h01 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) =
      Multiplicative.ofAdd 0 :=
    e.symm.injective (Subsingleton.elim _ _)
  exact absurd h01 (by decide)

/-- The witness of width for `IsUnipotentPoint`: the constant group functor `R ↦ ℤ/2` over `F_2`,
which is not affine, has the unipotent point `g ≠ 1`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.4.4.
See more: Szamuely, Lectures on linear algebraic groups, Definition 5.5; Conrad, Reductive group
schemes.
Catalogue: nt-def-unipotent-element. -/
theorem isUnipotentPoint_widening :
    AffineGroupScheme.IsUnipotentPoint (K := ZMod 2) constZModTwo constZModTwoPoint ∧
      constZModTwoPoint ≠ 1 ∧ ¬ (constZModTwo ⋙ forget GrpCat).IsCorepresentable :=
  ⟨isUnipotentPoint_constZModTwoPoint, constZModTwoPoint_ne_one,
    not_isCorepresentable_constZModTwo⟩

end AlgebraicGeometry.UnipotentElementWidening
