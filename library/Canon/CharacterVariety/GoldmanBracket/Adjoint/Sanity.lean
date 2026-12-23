/-
Tests of the adjoint representation of the special linear group.
-/
import Canon.CharacterVariety.GoldmanBracket.Adjoint
import Canon.Lemmas.Goldman.Product.Infinitesimal
import Canon.Published3.CharacterVariety.AdjointCocycles
import Mathlib.Analysis.Matrix.Normed
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The adjoint representation of the special linear group, tested

* It acts by automorphisms of the Lie algebra; an element fixes exactly the matrices that commute
  with it, and only `1` and `-1` in `SL₂` act trivially over a field.
* The diagonal matrix with entries `t`, `t⁻¹` has the weights `1`, `t²` and `t⁻²` on `sl₂`, and the
  elementary matrix `1 + e` carries `f` to `f + h - e`.
* Over `ℂ` it is the restriction of the adjoint representation of the Lie group `GL_n(ℂ)`, and the
  1-cocycles of a group acting through it are the library's `Published3.adjointCocycles`.
-/

noncomputable section

open Matrix LieAlgebra.SpecialLinear
open scoped Manifold ContDiff

namespace ComparisonTheorems.GoldmanBracket.AdjointSanity

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The inverse in the special linear group is a left inverse of the matrix. -/
theorem inv_mul_self (g : SpecialLinearGroup n R) : g⁻¹.1 * g.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

/-- An element fixes exactly the matrices that it commutes with. -/
theorem adjoint_eq_self_iff (g : SpecialLinearGroup n R) (X : sl n R) :
    adjoint g X = X ↔ g.1 * X.1 = X.1 * g.1 := by
  have h1 : g.1 * g⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [Subtype.ext_iff]
  change g.1 * X.1 * g⁻¹.1 = X.1 ↔ _
  constructor <;> intro h
  · rw [← congrArg (· * g.1) h]
    simp only [mul_assoc, inv_mul_self, mul_one]
  · rw [h, mul_assoc, h1, mul_one]

/-- The group acts by automorphisms of the Lie algebra. -/
theorem adjoint_lie (g : SpecialLinearGroup n R) (X Y : sl n R) :
    adjoint g ⁅X, Y⁆ = ⁅adjoint g X, adjoint g Y⁆ := by
  refine Subtype.ext ?_
  change g.1 * (X.1 * Y.1 - Y.1 * X.1) * g⁻¹.1 =
    g.1 * X.1 * g⁻¹.1 * (g.1 * Y.1 * g⁻¹.1) - g.1 * Y.1 * g⁻¹.1 * (g.1 * X.1 * g⁻¹.1)
  have h : ∀ A B : Matrix n n R, g.1 * A * g⁻¹.1 * (g.1 * B * g⁻¹.1) = g.1 * (A * B) * g⁻¹.1 :=
    fun A B => by
      rw [mul_assoc (g.1 * A), ← mul_assoc g⁻¹.1, ← mul_assoc g⁻¹.1, inv_mul_self, one_mul]
      simp only [mul_assoc]
  rw [h, h, mul_sub, sub_mul]

/-- The matrix `a h + b e + c f` of `sl₂`. -/
def mat (a b c : R) : sl (Fin 2) R := ⟨!![a, b; c, -a], by simp [LieAlgebra.SpecialLinear.sl]⟩

/-- The diagonal matrix with entries `t`, `t⁻¹` fixes `h` and has the weights `t²` and `t⁻²` on `e`
and `f`. -/
theorem adjoint_diagonal (t : Rˣ) (a b c : R) :
    adjoint (⟨!![t.1, 0; 0, t⁻¹.1], by simp [det_fin_two]⟩ : SpecialLinearGroup (Fin 2) R)
      (mat a b c) = mat a (t.1 ^ 2 * b) (t⁻¹.1 ^ 2 * c) := by
  refine Subtype.ext ?_
  change !![t.1, 0; 0, t⁻¹.1] * !![a, b; c, -a] * (adjugate !![t.1, 0; 0, t⁻¹.1]) =
    !![a, t.1 ^ 2 * b; t⁻¹.1 ^ 2 * c, -a]
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · rw [mul_right_comm, Units.mul_inv, one_mul]
  · ring
  · ring
  · rw [mul_right_comm, Units.inv_mul, one_mul]

/-- The elementary matrix `1 + e` carries `f` to `f + h - e`. -/
theorem adjoint_elementary :
    adjoint (⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩ : SpecialLinearGroup (Fin 2) R)
      (mat 0 0 1) = mat 1 (-1) 1 := by
  refine Subtype.ext ?_
  change !![1, 1; 0, 1] * !![0, 0; 1, -0] * (adjugate !![1, 1; 0, 1]) = !![1, -1; 1, -1]
  rw [adjugate_fin_two]
  simp

/-- Over a field only `1` and `-1` in `SL₂` act trivially. -/
theorem adjoint_eq_one_iff {k : Type*} [Field k] (g : SpecialLinearGroup (Fin 2) k) :
    adjoint g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hX : ∀ X : sl (Fin 2) k, g.1 * X.1 = X.1 * g.1 := fun X =>
      (adjoint_eq_self_iff g X).1 (by rw [h]; rfl)
    have he := hX (mat 0 1 0)
    have hf := hX (mat 0 0 1)
    have hdet := g.2
    change g.1 * !![0, 1; 0, -0] = !![0, 1; 0, -0] * g.1 at he
    change g.1 * !![0, 0; 1, -0] = !![0, 0; 1, -0] * g.1 at hf
    have h0 := congrFun (congrFun he 0) 1
    have h1 := congrFun (congrFun he 1) 1
    have h2 := congrFun (congrFun hf 0) 0
    simp only [neg_zero, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add] at h0 h1 h2
    rw [det_fin_two, h1, h2, h0, mul_zero, sub_zero, mul_self_eq_one_iff] at hdet
    refine hdet.imp (fun h3 => ?_) fun h3 => ?_ <;>
      refine Subtype.ext (Matrix.ext fun i j => ?_) <;>
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]
  · rintro (rfl | rfl)
    · exact map_one _
    · exact LinearMap.ext fun X => (adjoint_eq_self_iff _ X).2 (by simp)

section Complex

open scoped Matrix.Norms.Operator

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- It is the restriction of the adjoint representation of the Lie group `GL_n(ℂ)`. -/
theorem adRepresentation_toGL {n : Type} [Fintype n] [DecidableEq n]
    (g : SpecialLinearGroup n ℂ) (X : sl n ℂ) :
    @id (Matrix n n ℂ) (LieGroup.adRepresentation 𝓘(ℂ, Matrix n n ℂ) (Matrix n n ℂ)ˣ
      (SpecialLinearGroup.toGL g) X.1) = (adjoint g X).1 :=
  Goldman.adRepresentation_units_apply _ _

end Complex

/-- The cocycles of a group that acts through `SL_n(ℂ)` are the library's. -/
theorem mem_cocycles₁_iff {Γ n : Type} [Group Γ] [Fintype n] [DecidableEq n]
    (ρ : Γ →* SpecialLinearGroup n ℂ) (u : Γ → sl n ℂ)
    (v : Γ → LinearAlgebraicGroup.lieAlgebra (SpecialLinearGroup.toGL (n := n) (R := ℂ)).range)
    (huv : ∀ γ, (v γ).1 = (u γ).1) :
    u ∈ groupCohomology.cocycles₁ (Rep.of (adjoint.comp ρ)) ↔
      v ∈ Published3.adjointCocycles (SpecialLinearGroup.toGL.rangeRestrict.comp ρ) := by
  refine (groupCohomology.mem_cocycles₁_iff _).trans (forall₂_congr fun γ δ => ?_)
  rw [huv, huv, huv, add_comm]
  exact Subtype.ext_iff

end ComparisonTheorems.GoldmanBracket.AdjointSanity

end
