import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A Lie algebra with a nondegenerate combination of trace forms is reductive

Let `L` be a finite-dimensional Lie algebra over an algebraically closed field of characteristic
zero.  By Lie's theorem the brackets `[x, y]` with `y` in the radical act by zero on every
irreducible representation, so they are orthogonal to everything for the trace form of every
finite-dimensional representation.  If some bilinear form that is a linear combination of such
trace forms is nondegenerate, these brackets vanish, and the radical is the centre.

## Main results

* `ComparisonTheorems.BasicClassical.trace_lie_mul_eq_zero`: brackets with the radical are orthogonal to
  everything for the trace form of a representation.
* `ComparisonTheorems.BasicClassical.hasCentralRadical_of_forall_lie`: if such brackets are orthogonal
  to everything for a form without radical, the radical of the Lie algebra is its centre.
-/

namespace ComparisonTheorems.BasicClassical

open LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- If the brackets with the radical of a Lie algebra are orthogonal to everything for a bilinear
form, and only zero is orthogonal to everything, then the radical is the centre. -/
theorem hasCentralRadical_of_forall_lie (B : LinearMap.BilinForm K L)
    (hB : ∀ x : L, (∀ z : L, B x z = 0) → x = 0)
    (h : ∀ x y z : L, y ∈ LieAlgebra.radical K L → B ⁅x, y⁆ z = 0) :
    LieAlgebra.HasCentralRadical K L :=
  LieAlgebra.hasCentralRadical_of_radical_le K L fun y hy ↦
    (mem_maxTrivSubmodule K L L y).2 fun x ↦ hB _ fun z ↦ h x y z hy

variable [CharZero K] [IsAlgClosed K] [Module.Finite K L]

/-- A bracket with an element of the radical, followed or preceded by any element of the Lie
algebra, acts nilpotently on every finite-dimensional representation. -/
theorem isNilpotent_toEnd_lie_mul {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [Module.Finite K V] {y : L} (hy : y ∈ LieAlgebra.radical K L) (x z : L) :
    IsNilpotent (toEnd K L V ⁅x, y⁆ * toEnd K L V z) := by
  induction hn : Module.finrank K V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨1, Subsingleton.elim _ _⟩
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable K (LieAlgebra.radical K L) V
    let N : LieSubmodule K L V := weightSpaceOfIsLieTower K V χ
    have hN : ∀ v ∈ N, ∀ w (hw : w ∈ LieAlgebra.radical K L), ⁅w, v⁆ = χ ⟨w, hw⟩ • v :=
      fun v hv w hw ↦ (mem_weightSpace χ v).1 hv ⟨w, hw⟩
    have h0 : ∀ v ∈ N, ⁅⁅x, y⁆, v⁆ = 0 := fun v hv ↦ by
      rw [lie_lie, hN v hv y hy, hN _ (N.lie_mem hv) y hy, lie_smul, sub_self]
    have hlt : Module.finrank K (V ⧸ N.toSubmodule) < n := by
      have h1 := Submodule.finrank_quotient_add_finrank N.toSubmodule
      have h2 : Nontrivial N.toSubmodule := hχ
      have h3 := Module.finrank_pos (R := K) (M := N.toSubmodule)
      omega
    obtain ⟨m, hm⟩ := ih _ hlt (V := V ⧸ N) rfl
    refine ⟨m + 1, LinearMap.ext fun v ↦ ?_⟩
    have hmk : ∀ k : ℕ, LieSubmodule.Quotient.mk (N := N)
        (((toEnd K L V ⁅x, y⁆ * toEnd K L V z) ^ k) v) =
          ((toEnd K L (V ⧸ N) ⁅x, y⁆ * toEnd K L (V ⧸ N) z) ^ k) (LieSubmodule.Quotient.mk v) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [pow_succ' (toEnd K L (V ⧸ N) ⁅x, y⁆ * _), Module.End.mul_apply, ← ihk, pow_succ']
        rfl
    have hv : ((toEnd K L V ⁅x, y⁆ * toEnd K L V z) ^ m) v ∈ N := by
      have h1 := hmk m
      rw [hm, LinearMap.zero_apply] at h1
      exact (LieSubmodule.Quotient.mk_eq_zero' (N := N)).1 h1
    rw [pow_succ', Module.End.mul_apply]
    exact h0 _ (N.lie_mem hv)

/-- For a homomorphism `ρ` from the Lie algebra to the matrices and an element `y` of the radical,
the matrix `ρ [x, y] ρ z` is nilpotent for all `x` and `z`. -/
theorem isNilpotent_lie_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : L →ₗ⁅K⁆ Matrix ι ι K)
    {y : L} (hy : y ∈ LieAlgebra.radical K L) (x z : L) : IsNilpotent (ρ ⁅x, y⁆ * ρ z) := by
  let ρ' : L →ₗ⁅K⁆ Module.End K (ι → K) := (lieEquivMatrix'.symm : _ ≃ₗ⁅K⁆ _).toLieHom.comp ρ
  let _ : LieRingModule L (ι → K) := LieRingModule.compLieHom (ι → K) ρ'
  have _ : LieModule K L (ι → K) := LieModule.compLieHom (ι → K) ρ'
  have h := (isNilpotent_toEnd_lie_mul (V := ι → K) hy x z).map
    (LinearMap.toMatrixAlgEquiv' : Module.End K (ι → K) ≃ₐ[K] Matrix ι ι K)
  have h1 : ∀ w : L, LinearMap.toMatrixAlgEquiv' (toEnd K L (ι → K) w) = ρ w := fun w ↦
    LinearMap.toMatrix'_toLin' (ρ w)
  rwa [map_mul, h1, h1] at h

/-- **Brackets with the radical are orthogonal to everything for trace forms.**  For a homomorphism
`ρ` from the Lie algebra to the matrices and an element `y` of the radical, the trace of
`ρ [x, y] ρ z` is zero for all `x` and `z`. -/
theorem trace_lie_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : L →ₗ⁅K⁆ Matrix ι ι K)
    {y : L} (hy : y ∈ LieAlgebra.radical K L) (x z : L) : Matrix.trace (ρ ⁅x, y⁆ * ρ z) = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent (isNilpotent_lie_mul ρ hy x z)).eq_zero

end ComparisonTheorems.BasicClassical
