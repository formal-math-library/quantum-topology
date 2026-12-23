import Canon.Algebra.Lie.IsLieIdeal
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Tests for Lie ideals

* The submodules that absorb the bracket are the underlying submodules of Mathlib's `LieIdeal`.
* An ideal absorbs the bracket on either side, is closed under the bracket, and the bracket is
  well defined modulo an ideal; kernels of homomorphisms, the centre, sums, intersections and
  inverse images of ideals are ideals; in an abelian Lie algebra every submodule is an ideal.
* In the Lie algebra of square matrices with the commutator bracket, the matrices of trace zero
  and the scalar matrices are ideals; the diagonal `2 × 2` matrices are closed under the bracket
  but are not an ideal.
-/

namespace IsLieIdealSanity

section General

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Property. The underlying submodule of a `LieIdeal` absorbs the bracket. -/
theorem of_lieIdeal (I : LieIdeal R L) : (I : Submodule R L).IsLieIdeal :=
  fun x _ hy => I.lie_mem (x := x) hy

/-- The Lie ideal, in Mathlib's sense, on a submodule that absorbs the bracket. -/
def toLieIdeal (h : Submodule R L) (hh : h.IsLieIdeal) : LieIdeal R L :=
  { h with lie_mem := fun {x m} hm => hh x m hm }

/-- Property. A submodule absorbs the bracket exactly when it is the underlying submodule of a
`LieIdeal`. -/
theorem iff_exists_lieIdeal (h : Submodule R L) :
    h.IsLieIdeal ↔ ∃ I : LieIdeal R L, (I : Submodule R L) = h :=
  ⟨fun hh => ⟨toLieIdeal h hh, rfl⟩, fun ⟨I, hI⟩ => hI ▸ of_lieIdeal I⟩

/-- Property. An ideal is two-sided: it also contains `⁅y, x⁆` for `y` in the ideal and `x`
arbitrary. -/
theorem lie_mem_left (h : Submodule R L) (hh : h.IsLieIdeal) (y : L) (hy : y ∈ h) (x : L) :
    ⁅y, x⁆ ∈ h := by
  rw [← lie_skew]
  exact h.neg_mem (hh x y hy)

/-- Property. A submodule that contains `⁅y, x⁆` for `y` in it and `x` arbitrary is an ideal:
the condition may be put on either side of the bracket. -/
theorem of_lie_mem_left (h : Submodule R L) (hh : ∀ y ∈ h, ∀ x : L, ⁅y, x⁆ ∈ h) :
    h.IsLieIdeal := by
  intro x y hy
  rw [← lie_skew]
  exact h.neg_mem (hh y hy x)

/-- Property. An ideal is closed under the bracket, that is, it is a Lie subalgebra. -/
theorem lie_mem (h : Submodule R L) (hh : h.IsLieIdeal) (x : L) (_hx : x ∈ h) (y : L)
    (hy : y ∈ h) : ⁅x, y⁆ ∈ h :=
  hh x y hy

/-- Property. The bracket is well defined modulo an ideal: changing both arguments by elements
of the ideal changes the bracket by an element of the ideal.  This is what makes the quotient by
an ideal a Lie algebra. -/
theorem lie_sub_lie_mem (h : Submodule R L) (hh : h.IsLieIdeal) (x x' y y' : L)
    (hx : x - x' ∈ h) (hy : y - y' ∈ h) : ⁅x, y⁆ - ⁅x', y'⁆ ∈ h := by
  have e : ⁅x, y⁆ - ⁅x', y'⁆ = ⁅x - x', y⁆ + ⁅x', y - y'⁆ := by
    rw [sub_lie, lie_sub]
    abel
  rw [e]
  exact h.add_mem (lie_mem_left h hh _ hx y) (hh x' _ hy)

/-- Example. The zero submodule is an ideal. -/
theorem bot : (⊥ : Submodule R L).IsLieIdeal := by
  intro x y hy
  rw [(Submodule.mem_bot R).1 hy, lie_zero]
  exact zero_mem _

/-- Example. The whole Lie algebra is an ideal. -/
theorem top : (⊤ : Submodule R L).IsLieIdeal :=
  fun _ _ _ => Submodule.mem_top

/-- Property. The intersection of two ideals is an ideal. -/
theorem inf (h k : Submodule R L) (hh : h.IsLieIdeal) (hk : k.IsLieIdeal) :
    (h ⊓ k).IsLieIdeal :=
  fun x y hy => ⟨hh x y hy.1, hk x y hy.2⟩

/-- Property. The sum of two ideals is an ideal. -/
theorem sup (h k : Submodule R L) (hh : h.IsLieIdeal) (hk : k.IsLieIdeal) :
    (h ⊔ k).IsLieIdeal := by
  intro x y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [lie_add]
  exact Submodule.mem_sup.2 ⟨_, hh x a ha, _, hk x b hb, rfl⟩

/-- Example. The kernel of a homomorphism of Lie algebras is an ideal. -/
theorem ker {L' : Type*} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    (LinearMap.ker (f : L →ₗ[R] L')).IsLieIdeal := by
  intro x y hy
  rw [LinearMap.mem_ker] at hy ⊢
  change f ⁅x, y⁆ = 0
  change f y = 0 at hy
  rw [LieHom.map_lie, hy, lie_zero]

/-- Property. The inverse image of an ideal under a homomorphism of Lie algebras is an ideal. -/
theorem comap {L' : Type*} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (h : Submodule R L')
    (hh : h.IsLieIdeal) : (h.comap (f : L →ₗ[R] L')).IsLieIdeal := by
  intro x y hy
  rw [Submodule.mem_comap] at hy ⊢
  change f ⁅x, y⁆ ∈ h
  rw [LieHom.map_lie]
  exact hh (f x) (f y) hy

/-- Example. The centre of a Lie algebra, the elements whose bracket with everything vanishes,
is an ideal. -/
theorem center (z : Submodule R L) (hz : ∀ y : L, y ∈ z ↔ ∀ x : L, ⁅x, y⁆ = 0) :
    z.IsLieIdeal := by
  intro x y hy
  rw [(hz y).1 hy x]
  exact zero_mem _

/-- Property. In a Lie algebra with vanishing bracket every submodule is an ideal. -/
theorem of_lie_eq_zero (hL : ∀ x y : L, ⁅x, y⁆ = 0) (h : Submodule R L) : h.IsLieIdeal := by
  intro x y _
  rw [hL x y]
  exact zero_mem _

/-- Property. Over a field, the setting of the sources, a linear subspace `h` of a Lie algebra
is an ideal exactly when `⁅x, y⁆ ∈ h` for all `x` in the algebra and all `y ∈ h`. -/
theorem iff_of_field {K : Type*} [Field K] [LieAlgebra K L] (h : Subspace K L) :
    h.IsLieIdeal ↔ ∀ x : L, ∀ y : L, y ∈ h → ⁅x, y⁆ ∈ h :=
  Iff.rfl

end General

section Matrices

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Example. The matrices of trace zero form an ideal of the Lie algebra of all `n × n` matrices
with the commutator bracket: the special linear Lie algebra inside the general linear one. -/
theorem ker_trace : (LinearMap.ker (Matrix.traceLinearMap n R R)).IsLieIdeal := by
  intro x y _
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Ring.lie_def, Matrix.trace_sub,
    Matrix.trace_mul_comm x y, sub_self]

/-- Example. The scalar matrices form an ideal of the Lie algebra of all `n × n` matrices: they
commute with every matrix. -/
theorem span_one : (R ∙ (1 : Matrix n n R)).IsLieIdeal := by
  intro x y hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [lie_smul, Ring.lie_def, mul_one, one_mul, sub_self, smul_zero]
  exact zero_mem _

/-- Example. The rational `2 × 2` matrices of trace zero form an ideal of the Lie algebra of all
rational `2 × 2` matrices. -/
theorem ker_trace_fin_two : (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).IsLieIdeal :=
  ker_trace

/-- Example. The rational scalar `2 × 2` matrices form an ideal of the Lie algebra of all
rational `2 × 2` matrices. -/
theorem span_one_fin_two : (ℚ ∙ (1 : Matrix (Fin 2) (Fin 2) ℚ)).IsLieIdeal :=
  span_one

/-- Value. In the Lie algebra of `2 × 2` matrices the bracket of the matrix units `E₁₂` and `E₁₁`
is `-E₁₂`. -/
theorem lie_single_single :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
        (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = -Matrix.single 0 1 1 := by
  rw [Ring.lie_def, Matrix.single_mul_single_of_ne (h := by decide),
    Matrix.single_mul_single_same, mul_one, zero_sub]

/-- Property. The diagonal `2 × 2` matrices are closed under the bracket: any two of them
commute. -/
theorem lie_mem_range_diagonal (x y : Matrix (Fin 2) (Fin 2) ℚ)
    (hx : x ∈ LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℚ ℚ))
    (hy : y ∈ LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℚ ℚ)) :
    ⁅x, y⁆ ∈ LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℚ ℚ) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have e : ⁅Matrix.diagonal a, Matrix.diagonal b⁆ = 0 := by
    rw [Ring.lie_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm, sub_self]
  change ⁅Matrix.diagonal a, Matrix.diagonal b⁆ ∈ _
  rw [e]
  exact zero_mem _

/-- Non-example. The diagonal `2 × 2` matrices, although closed under the bracket, are not an
ideal of the Lie algebra of all `2 × 2` matrices: `⁅E₁₂, E₁₁⁆ = -E₁₂` is not diagonal. -/
theorem not_range_diagonal :
    ¬ (LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℚ ℚ)).IsLieIdeal := by
  intro h
  have hmem := h (Matrix.single 0 1 1) (Matrix.single 0 0 1)
    ⟨fun i => if i = 0 then 1 else 0, by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.diagonal]⟩
  rw [lie_single_single] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h01 := congrFun (congrFun ha 0) 1
  simp [Matrix.single, Matrix.diagonal] at h01

end Matrices

end IsLieIdealSanity
