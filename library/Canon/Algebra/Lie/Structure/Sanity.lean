import Canon.Algebra.Lie.Structure
import Canon.Algebra.Lie.SkewBracket
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace LieAlgebraStructure

section Laws

variable {k : Type*} [CommRing k] {g h : Type*} [AddCommGroup g] [Module k g] [AddCommGroup h]
  [Module k h]

/-- The bracket is antisymmetric: `[x, y] = -[y, x]`, by expanding `[x + y, x + y] = 0`. -/
theorem bracket_antisymm (B : LieAlgebraStructure k g) (x y : g) :
    B.bracket x y = -B.bracket y x := by
  have h := B.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, B.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The Jacobi identity in the form of a derivation rule:
`[x, [y, z]] = [[x, y], z] + [y, [x, z]]`. -/
theorem bracket_leibniz (B : LieAlgebraStructure k g) (x y z : g) :
    B.bracket x (B.bracket y z) = B.bracket (B.bracket x y) z + B.bracket y (B.bracket x z) := by
  have h := B.jacobi x y z
  rw [B.bracket_antisymm x (B.bracket y z), B.bracket_antisymm y (B.bracket x z),
    B.bracket_antisymm x z]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have h' : B.bracket (B.bracket x y) z + B.bracket (B.bracket z x) y =
      -B.bracket (B.bracket y z) x := by
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  exact h'.symm

/-- A morphism sends commuting elements to commuting elements. -/
theorem Hom.bracket_map_eq_zero {B : LieAlgebraStructure k g} {C : LieAlgebraStructure k h}
    (f : Hom B C) {x y : g} (hxy : B.bracket x y = 0) :
    C.bracket (f.toLinearMap x) (f.toLinearMap y) = 0 := by
  rw [← f.map_bracket, hxy, map_zero]

end Laws

section Mathlib

variable (k : Type*) [CommRing k] (g : Type*)

/-- A Lie algebra of Mathlib (a `LieRing` that is a `LieAlgebra` over `k`) is a Lie algebra
structure, with bracket `⁅x, y⁆`. -/
def ofLieAlgebra [LieRing g] [LieAlgebra k g] : LieAlgebraStructure k g where
  bracket := LinearMap.mk₂ k (fun x y : g => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  bracket_self := lie_self
  jacobi x y z := by
    have h := lie_jacobi z x y
    simp only [LinearMap.mk₂_apply]
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← neg_add, ← neg_add,
      neg_eq_zero]
    exact h

/-- The bracket of `ofLieAlgebra` is Mathlib's bracket. -/
theorem ofLieAlgebra_bracket [LieRing g] [LieAlgebra k g] (x y : g) :
    (ofLieAlgebra k g).bracket x y = ⁅x, y⁆ :=
  rfl

variable {k g} [AddCommGroup g] [Module k g]

/-- Conversely a Lie algebra structure on a `k`-module makes it a `LieRing` of Mathlib, with
`⁅x, y⁆ = [x, y]`: the axioms of a Lie ring are additivity in each variable, `[x, x] = 0` and
the derivation rule. -/
abbrev toLieRing (B : LieAlgebraStructure k g) : LieRing g where
  bracket x y := B.bracket x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  lie_self := B.bracket_self
  leibniz_lie := B.bracket_leibniz

/-- And a `LieAlgebra` over `k` of Mathlib on that `LieRing`: the bracket is `k`-linear. -/
abbrev toLieAlgebra (B : LieAlgebraStructure k g) : @LieAlgebra k g _ B.toLieRing :=
  letI := B.toLieRing
  { (inferInstance : Module k g) with lie_smul := fun t x y => map_smul (B.bracket x) t y }

/-- Going to Mathlib's classes and back gives the structure again. -/
theorem ofLieAlgebra_toLieAlgebra (B : LieAlgebraStructure k g) :
    (letI := B.toLieRing; letI := B.toLieAlgebra; ofLieAlgebra k g) = B := by
  cases B
  rfl

end Mathlib

section Examples

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [CommRing k]

/-- The abelian Lie algebra on a module: the zero bracket. -/
def abelian (g : Type*) [AddCommGroup g] [Module k g] : LieAlgebraStructure k g where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp

/-- The Lie algebra `gl_n` of square matrices, from Mathlib's commutator bracket on an
associative algebra. -/
def gl (n : Type*) [Fintype n] [DecidableEq n] : LieAlgebraStructure k (Matrix n n k) :=
  ofLieAlgebra k (Matrix n n k)

/-- The bracket of `gl_n` is the commutator `[X, Y] = X Y - Y X`. -/
theorem gl_bracket (n : Type*) [Fintype n] [DecidableEq n] (X Y : Matrix n n k) :
    (gl k n).bracket X Y = X * Y - Y * X :=
  rfl

/-- In `gl_2` over `ℚ`: `[E₁₂, E₂₁] = E₁₁ - E₂₂`, so `gl_2` is not abelian. -/
theorem gl_two_bracket_single :
    (gl ℚ (Fin 2)).bracket (Matrix.single 0 1 1) (Matrix.single 1 0 1) =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  rw [gl_bracket]
  simp

/-- The matrix product is not a Lie bracket on `2 × 2` matrices: `1 * 1 ≠ 0`. -/
theorem not_exists_bracket_eq_mul :
    ¬ ∃ B : LieAlgebraStructure ℚ (Matrix (Fin 2) (Fin 2) ℚ), ∀ X Y, B.bracket X Y = X * Y := by
  rintro ⟨B, hB⟩
  have h := B.bracket_self 1
  rw [hB, mul_one] at h
  exact one_ne_zero h

/-- In characteristic `3` the product of the ground field satisfies the Jacobi identity
(`3 x y z = 0`) and is bilinear, yet it is not a Lie bracket: `1 * 1 ≠ 0`. -/
theorem not_exists_bracket_eq_mul_zmod_three :
    ¬ ∃ B : LieAlgebraStructure (ZMod 3) (ZMod 3), ∀ x y, B.bracket x y = x * y := by
  rintro ⟨B, hB⟩
  have h := B.bracket_self 1
  rw [hB, mul_one] at h
  exact one_ne_zero h

/-- An alternating bilinear map need not be a Lie bracket: on `ℚ³` the bracket with
`[e₀, e₁] = e₂`, `[e₀, e₂] = e₀` and `[e₁, e₂] = 0` fails the Jacobi identity at
`(e₀, e₁, e₂)`, where the sum is `-e₂`. -/
theorem not_exists_bracket_eq_alternating :
    ¬ ∃ B : LieAlgebraStructure ℚ (Fin 3 → ℚ), ∀ x y : Fin 3 → ℚ,
      B.bracket x y = ![x 0 * y 2 - x 2 * y 0, 0, x 0 * y 1 - x 1 * y 0] := by
  rintro ⟨B, hB⟩
  have h := congrFun (B.jacobi ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 2
  simp [hB] at h

end Examples

section Morphisms

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [CommRing k] {g h l : Type*} [AddCommGroup g] [Module k g] [AddCommGroup h]
  [Module k h] [AddCommGroup l] [Module k l]

/-- The identity morphism. -/
def Hom.id (B : LieAlgebraStructure k g) : Hom B B :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

/-- The composite of two morphisms. -/
def Hom.comp {B : LieAlgebraStructure k g} {C : LieAlgebraStructure k h}
    {D : LieAlgebraStructure k l} (f : Hom B C) (f' : Hom C D) : Hom B D :=
  ⟨f'.toLinearMap ∘ₗ f.toLinearMap, fun x y => by
    rw [LinearMap.comp_apply, f.map_bracket, f'.map_bracket]
    rfl⟩

/-- A morphism of Lie algebras of Mathlib is a morphism of the structures. -/
def Hom.ofLieHom {g h : Type*} [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h]
    (f : g →ₗ⁅k⁆ h) : Hom (ofLieAlgebra k g) (ofLieAlgebra k h) :=
  ⟨f, fun x y => f.map_lie x y⟩

/-- The trace is a morphism from `gl_n` to the abelian Lie algebra `k`: `tr (X Y - Y X) = 0`. -/
def traceHom (k : Type*) [CommRing k] (n : Type*) [Fintype n] [DecidableEq n] :
    Hom (gl k n) (abelian k k) :=
  ⟨Matrix.traceLinearMap n k k, fun X Y => by
    rw [gl_bracket]
    simp [abelian, Matrix.trace_mul_comm X Y]⟩

/-- The identity map of `2 × 2` matrices is not a morphism from `gl_2` to the abelian Lie
algebra on the same module. -/
theorem not_exists_hom_gl_abelian_eq_id :
    ¬ ∃ f : Hom (gl ℚ (Fin 2)) (abelian ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      f.toLinearMap = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := f.map_bracket (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  rw [hf, gl_two_bracket_single] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [abelian] at h00

end Morphisms

section SkewBracket

/-! ### The antisymmetric form of the laws -/

variable {F : Type*} [Field F] [CharZero F] {g : Type*} [AddCommGroup g] [Module F g]

/-- Over a field of characteristic zero, a bilinear map is the bracket of a Lie algebra structure,
vanishing on the diagonal with `[[x, y], z] + [[y, z], x] + [[z, x], y] = 0`, exactly when it is
the bracket of a `LieAlgebra.SkewBracket`, antisymmetric with
`[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`: the two notions of Lie algebra structure agree
there. -/
theorem exists_bracket_eq_iff_exists_skewBracket (b : g →ₗ[F] g →ₗ[F] g) :
    (∃ B : LieAlgebraStructure F g, B.bracket = b) ↔
      ∃ L : LieAlgebra.SkewBracket F g, L.bracket = b := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨⟨B.bracket, B.bracket_antisymm, fun x y z => ?_⟩, rfl⟩
    rw [B.bracket_antisymm x (B.bracket y z), B.bracket_antisymm y (B.bracket z x),
      B.bracket_antisymm z (B.bracket x y), ← neg_add, ← neg_add, neg_eq_zero, ← B.jacobi x y z]
    abel
  · rintro ⟨L, rfl⟩
    have hself : ∀ x, L.bracket x x = 0 := fun x => by
      have h2 : (2 : F) • L.bracket x x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [L.antisymm x x]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    refine ⟨⟨L.bracket, hself, fun x y z => ?_⟩, rfl⟩
    rw [L.antisymm (L.bracket x y) z, L.antisymm (L.bracket y z) x,
      L.antisymm (L.bracket z x) y, ← neg_add, ← neg_add, neg_eq_zero, ← L.jacobi x y z]
    abel

end SkewBracket

end LieAlgebraStructure
