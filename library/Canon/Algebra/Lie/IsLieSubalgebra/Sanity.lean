import Canon.Algebra.Lie.IsLieSubalgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Tests for Lie subalgebras

The submodules closed under the bracket are the underlying submodules of Mathlib's
`LieSubalgebra`; with the restricted bracket they are Lie algebras.  Examples in the Lie algebra
of `2 × 2` rational matrices with the commutator bracket: the matrices of trace zero, the line
spanned by one matrix, and the whole algebra.  The plane spanned by the matrix units `E₁₂` and
`E₂₁` is not a Lie subalgebra.
-/

namespace IsLieSubalgebraSanity

section General

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The underlying submodule of a `LieSubalgebra` is closed under the bracket. -/
theorem of_lieSubalgebra (K : LieSubalgebra R L) : K.toSubmodule.IsLieSubalgebra :=
  fun _ hx _ hy => K.lie_mem hx hy

/-- The Lie subalgebra, in Mathlib's sense, on a submodule that is closed under the bracket. -/
def toLieSubalgebra (h : Submodule R L) (hh : h.IsLieSubalgebra) : LieSubalgebra R L :=
  { h with lie_mem' := fun {x y} hx hy => hh x hx y hy }

/-- A submodule is closed under the bracket exactly when it is the underlying submodule of a
`LieSubalgebra`. -/
theorem iff_exists_lieSubalgebra (h : Submodule R L) :
    h.IsLieSubalgebra ↔ ∃ K : LieSubalgebra R L, K.toSubmodule = h :=
  ⟨fun hh => ⟨toLieSubalgebra h hh, rfl⟩, fun ⟨K, hK⟩ => hK ▸ of_lieSubalgebra K⟩

/-- With the restricted bracket a Lie subalgebra is itself a Lie algebra: the bracket of two of
its elements, taken in the subalgebra, is their bracket in the ambient Lie algebra. -/
theorem coe_bracket (h : Submodule R L) (hh : h.IsLieSubalgebra) (x y : toLieSubalgebra h hh) :
    ((⁅x, y⁆ : toLieSubalgebra h hh) : L) = ⁅(x : L), (y : L)⁆ :=
  rfl

/-- The zero submodule is a Lie subalgebra. -/
theorem bot : (⊥ : Submodule R L).IsLieSubalgebra := by
  intro x hx y _
  rw [(Submodule.mem_bot R).1 hx, zero_lie]
  exact zero_mem _

/-- The whole Lie algebra is a Lie subalgebra. -/
theorem top : (⊤ : Submodule R L).IsLieSubalgebra :=
  fun _ _ _ _ => Submodule.mem_top

/-- The intersection of two Lie subalgebras is a Lie subalgebra. -/
theorem inf (h k : Submodule R L) (hh : h.IsLieSubalgebra) (hk : k.IsLieSubalgebra) :
    (h ⊓ k).IsLieSubalgebra :=
  fun x hx y hy => ⟨hh x hx.1 y hy.1, hk x hx.2 y hy.2⟩

/-- The line spanned by one element is a Lie subalgebra, since `⁅x, x⁆ = 0`. -/
theorem span_singleton (x : L) : (R ∙ x).IsLieSubalgebra := by
  intro a ha b hb
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
  rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero]
  exact zero_mem _

/-- An ideal of a Lie algebra is a Lie subalgebra. -/
theorem of_lieIdeal (I : LieIdeal R L) : (I : Submodule R L).IsLieSubalgebra :=
  fun x _ y hy => lie_mem_right R L I x y hy

/-- The kernel of a homomorphism of Lie algebras is a Lie subalgebra. -/
theorem ker {L' : Type*} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    (LinearMap.ker (f : L →ₗ[R] L')).IsLieSubalgebra := by
  intro x hx y hy
  rw [LinearMap.mem_ker] at hx hy ⊢
  change f ⁅x, y⁆ = 0
  change f x = 0 at hx
  rw [LieHom.map_lie, hx, zero_lie]

end General

section Matrices

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The rational `2 × 2` matrices of trace zero form a Lie subalgebra of the Lie algebra of all
`2 × 2` matrices with the commutator bracket: the special linear Lie algebra. -/
theorem ker_trace :
    (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).IsLieSubalgebra := by
  intro x _ y _
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Ring.lie_def, Matrix.trace_sub,
    Matrix.trace_mul_comm x y, sub_self]

/-- The line spanned by the matrix unit `E₁₁` is a Lie subalgebra of the `2 × 2` matrices. -/
theorem span_single_zero_zero :
    (ℚ ∙ (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ)).IsLieSubalgebra :=
  span_singleton _

/-- The Lie algebra of all rational `2 × 2` matrices is a Lie subalgebra of itself. -/
theorem top_matrix : (⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsLieSubalgebra :=
  top

/-- In the Lie algebra of `2 × 2` matrices the bracket of the matrix units `E₁₂` and `E₂₁` is
`E₁₁ - E₂₂`. -/
theorem lie_single_single :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
        (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  rw [Ring.lie_def, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]

/-- The plane spanned by the matrix units `E₁₂` and `E₂₁` is not a Lie subalgebra: their
bracket `E₁₁ - E₂₂` does not lie in it. -/
theorem not_span_pair :
    ¬ (Submodule.span ℚ {(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
      Matrix.single 1 0 1}).IsLieSubalgebra := by
  intro h
  have hmem := h _ (Submodule.subset_span (Set.mem_insert _ _)) _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [lie_single_single, Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have h00 := congrFun (congrFun hab 0) 0
  simp [Matrix.single] at h00

end Matrices

end IsLieSubalgebraSanity
