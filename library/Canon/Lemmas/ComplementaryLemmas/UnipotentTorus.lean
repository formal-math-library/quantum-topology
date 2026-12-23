import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Complex.Basic

/-!
# The torus acting on the functions on the unipotent group of `SL_m`

The functions on the group of upper unitriangular matrices are the polynomials in the entries above
the diagonal. The torus acts on the group by conjugation, and `torusAction` is the derivative of this
action on the functions.
-/

noncomputable section

namespace ComplementaryLemmas.UnipotentTorus

open MvPolynomial DualNumber

/-- The places above the diagonal of a square matrix; they stand for the positive roots of `SL_m`. -/
abbrev Upper (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}

/-- The diagonal matrices of trace zero. -/
abbrev Cartan (m : ℕ) : Submodule ℂ (Fin m → ℂ) :=
  LinearMap.ker (Fintype.linearCombination ℂ fun _ : Fin m => (1 : ℂ))

/-- The positive root `h ↦ h_i - h_j` for `i < j`. -/
def posRoot (m : ℕ) (p : Upper m) : Module.Dual ℂ (Cartan m) where
  toFun h := h.1 p.1.1 - h.1 p.1.2
  map_add' _ _ := add_sub_add_comm ..
  map_smul' c _ := (mul_sub c _ _).symm

/-- The element of the Cartan algebra with the entries `1` and `-1` at the two places of a positive
root. -/
def coroot {m : ℕ} (p : Upper m) : Cartan m :=
  ⟨Pi.single p.1.1 1 - Pi.single p.1.2 1, by
    simp [Fintype.linearCombination_apply, Finset.sum_sub_distrib]⟩

/-- A positive root has the value `2` at its coroot. -/
theorem posRoot_coroot {m : ℕ} (p : Upper m) : posRoot m p (coroot p) = 2 := by
  have hp := p.2.ne
  simp [posRoot, coroot, hp, hp.symm]
  norm_num

/-- The matrix with ones on the diagonal, the entries `x` above it and zeros below it. -/
def unipotent {A : Type*} [CommRing A] {m : ℕ} (x : Upper m → A) : Matrix (Fin m) (Fin m) A :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0

/-- The generic unipotent matrix `n` moved by the torus: `(1 - εh) n (1 + εh)` over the dual
numbers. -/
def moved {m : ℕ} (h : Cartan m) : Matrix (Fin m) (Fin m) (MvPolynomial (Upper m) ℂ)[ε] :=
  Matrix.diagonal (fun i => 1 - h.1 i • ε) * unipotent (fun p => TrivSqZeroExt.inl (X p)) *
    Matrix.diagonal (fun i => 1 + h.1 i • ε)

/-- The entries of the moved matrix above the diagonal. -/
theorem moved_apply {m : ℕ} (h : Cartan m) (p : Upper m) : moved h p.1.1 p.1.2 =
    TrivSqZeroExt.inl (X p) + TrivSqZeroExt.inr (-posRoot m p h • X p) := by
  have e : posRoot m p h = h.1 p.1.1 - h.1 p.1.2 := rfl
  rw [moved, Matrix.mul_diagonal, Matrix.diagonal_mul, unipotent, dif_pos p.2, e]
  ext1
  · simp
  · simp [sub_smul, smul_eq_C_mul]
    ring

/-- The moved matrix is unipotent. -/
theorem moved_eq_unipotent {m : ℕ} (h : Cartan m) :
    moved h = unipotent fun p => moved h p.1.1 p.1.2 := by
  refine Matrix.ext fun i j => ?_
  rw [unipotent]
  split_ifs with hlt he
  · rfl
  · subst he
    rw [moved, Matrix.mul_diagonal, Matrix.diagonal_mul, unipotent, dif_neg hlt, if_pos rfl]
    ext1
    · simp
    · simp
  · rw [moved, Matrix.mul_diagonal, Matrix.diagonal_mul, unipotent, dif_neg hlt, if_neg he,
      mul_zero, zero_mul]

/-- The derivative of the action of the torus on the functions on the unipotent group: it sends `f`
to the coefficient of `ε` in `f((1 - εh) n (1 + εh))`. -/
def torusAction (m : ℕ) :
    Cartan m →ₗ[ℂ] Derivation ℂ (MvPolynomial (Upper m) ℂ) (MvPolynomial (Upper m) ℂ) where
  toFun h := mkDerivation ℂ fun p => (moved h p.1.1 p.1.2).snd
  map_add' g h := by
    refine derivation_ext fun p => ?_
    rw [Derivation.add_apply]
    simp only [moved_apply, mkDerivation_X]
    simp [add_smul, add_comm]
  map_smul' c h := by
    refine derivation_ext fun p => ?_
    rw [Derivation.smul_apply]
    simp only [moved_apply, mkDerivation_X]
    simp [mul_smul]

/-- The torus acts on the entry at the place of a positive root by minus this root. -/
theorem torusAction_X {m : ℕ} (h : Cartan m) (p : Upper m) :
    torusAction m h (X p) = -posRoot m p h • X p := by
  change mkDerivation ℂ _ (X p) = _
  rw [mkDerivation_X, moved_apply]
  simp

/-- For every function `f` on the unipotent group, `f((1 - εh) n (1 + εh)) = f(n) + ε (h · f)(n)`. -/
theorem aeval_moved {m : ℕ} (h : Cartan m) (f : MvPolynomial (Upper m) ℂ) :
    aeval (fun p => moved h p.1.1 p.1.2) f =
      TrivSqZeroExt.inl f + TrivSqZeroExt.inr (torusAction m h f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, TrivSqZeroExt.inr_zero,
      add_zero]
    rfl
  | add f g hf hg =>
    rw [map_add, hf, hg, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  | mul_X f p hf =>
    rw [map_mul, hf, aeval_X, moved_apply, Derivation.leibniz, torusAction_X]
    ext1
    · simp
    · simp
      ring

end ComplementaryLemmas.UnipotentTorus
