import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# The minors of a square matrix with a left and a right null vector

Let `F` be a square matrix over a domain with `F *ᵥ u = 0` and `y ᵥ* F = 0`.  The cofactors are
then proportional to the products `u j * y k`, so that a cofactor divided by `u l * y l`, when
the division is possible, is a common divisor of all maximal proper minors.

## Main results

* `Matrix.mul_adjugate_eq_mul_adjugate_diag`
* `Matrix.exists_dvd_all_minors`
-/

open Matrix

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The cofactors in one column are proportional to a null vector. -/
theorem mul_adjugate_eq_of_mulVec_eq_zero {F : Matrix n n R} {u : n → R} (hu : F *ᵥ u = 0)
    {l : n} (hl : u l ≠ 0) (i j k : n) : u i * F.adjugate j k = u j * F.adjugate i k := by
  rw [adjugate_apply, adjugate_apply, ← det_updateRow_smul, ← det_updateRow_smul, ← sub_eq_zero]
  have h : (F.updateRow k (u i • Pi.single j 1 + (-1 : R) • (u j • Pi.single i 1))).det = 0 := by
    refine exists_mulVec_eq_zero_iff.1 ⟨u, fun h => hl (congrFun h l), funext fun p => ?_⟩
    rcases eq_or_ne p k with rfl | hp
    · simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_comm]
    · simp only [mulVec, updateRow_ne hp, Pi.zero_apply]
      exact congrFun hu p
  rwa [det_updateRow_add, det_updateRow_smul _ _ (-1 : R), neg_one_mul, ← sub_eq_add_neg] at h

/-- The cofactors of a matrix with null vectors on both sides are proportional to the products of
their entries. -/
theorem mul_adjugate_eq_mul_adjugate_diag {F : Matrix n n R} {u y : n → R} (hu : F *ᵥ u = 0)
    (hy : y ᵥ* F = 0) {l : n} (hul : u l ≠ 0) (hyl : y l ≠ 0) (j k : n) :
    u l * y l * F.adjugate j k = u j * y k * F.adjugate l l := by
  have h1 : u l * F.adjugate j k = u j * F.adjugate l k :=
    mul_adjugate_eq_of_mulVec_eq_zero hu hul l j k
  have h2 : y l * F.adjugate l k = y k * F.adjugate l l := by
    have h := mul_adjugate_eq_of_mulVec_eq_zero (F := Fᵀ) ((mulVec_transpose F y).trans hy) hyl
      l k l
    rwa [← adjugate_transpose, transpose_apply, transpose_apply] at h
  linear_combination y l * h1 + u j * h2

omit [IsDomain R] in
/-- A maximal proper minor is zero or a cofactor up to sign. -/
theorem dvd_det_submatrix_of_forall_dvd_adjugate {F : Matrix n n R} {d : R}
    (h : ∀ j k, d ∣ F.adjugate j k) {N : ℕ} (hN : Fintype.card n = N + 1) (f g : Fin N → n) :
    d ∣ (F.submatrix f g).det := by
  classical
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hf
    rw [det_zero_of_row_eq hne (funext fun c => congrArg (fun p => F p (g c)) hab)]
    exact dvd_zero d
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hg
    rw [det_zero_of_column_eq hne fun c => congrArg (F (f c)) hab]
    exact dvd_zero d
  let e : n ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN
  have key : ∀ f : Fin N → n, Function.Injective f →
      ∃ (k : Fin (N + 1)) (σ : Equiv.Perm (Fin N)), f = e.symm ∘ k.succAbove ∘ σ := fun f hf => by
    obtain ⟨k, hk⟩ : ∃ k, k ∉ Set.range (e ∘ f) := by
      by_contra! hsur
      simpa using Fintype.card_le_of_surjective (e ∘ f) hsur
    choose σ hσ using fun i => Fin.exists_succAbove_eq (x := e (f i)) (y := k)
      fun he => hk ⟨i, he⟩
    have hinj : Function.Injective σ := fun a b hab => hf (e.injective (by
      rw [← hσ a, ← hσ b, hab]))
    exact ⟨k, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj),
      funext fun i => (e.symm_apply_eq.2 (hσ i)).symm⟩
  obtain ⟨k, σ, rfl⟩ := key f hf
  obtain ⟨j, τ, rfl⟩ := key g hg
  have hA : d ∣ ((F.submatrix e.symm e.symm).submatrix k.succAbove j.succAbove).det := by
    have h1 := h (e.symm j) (e.symm k)
    have h2 := adjugate_fin_succ_eq_det_submatrix (F.submatrix e.symm e.symm) j k
    rw [adjugate_submatrix_equiv_self] at h2
    change F.adjugate (e.symm j) (e.symm k) = _ at h2
    rw [h2] at h1
    exact ((isUnit_one.neg.pow _).dvd_mul_left).1 h1
  rw [show F.submatrix (e.symm ∘ k.succAbove ∘ σ) (e.symm ∘ j.succAbove ∘ τ) =
    ((((F.submatrix e.symm e.symm).submatrix k.succAbove j.succAbove).submatrix σ id).submatrix
      id τ) from rfl, det_permute', det_permute]
  exact (hA.mul_left _).mul_left _

/-- **The common divisor.**  If `a = u l` and `b = y l` divide an element as soon as they divide
all its multiples by `u j * y k`, then the cofactor at `(l, l)` is `a * b * δ` for a common divisor
`δ` of all maximal proper minors. -/
theorem exists_dvd_all_minors {F : Matrix n n R} {u y : n → R} (hu : F *ᵥ u = 0)
    (hy : y ᵥ* F = 0) {l : n} (hul : u l ≠ 0) (hyl : y l ≠ 0)
    (ha : ∀ z, (∀ j k, u l ∣ u j * y k * z) → u l ∣ z)
    (hb : ∀ z, (∀ j k, y l ∣ u j * y k * z) → y l ∣ z) :
    ∃ δ, F.adjugate l l = u l * y l * δ ∧
      ∀ N, Fintype.card n = N + 1 → ∀ f g : Fin N → n, δ ∣ (F.submatrix f g).det := by
  have hcross := mul_adjugate_eq_mul_adjugate_diag hu hy hul hyl
  obtain ⟨D, hD⟩ := ha (F.adjugate l l) fun j k =>
    ⟨y l * F.adjugate j k, by rw [← hcross j k]; ring⟩
  obtain ⟨δ, hδ⟩ := hb D fun j k => ⟨F.adjugate j k, mul_left_cancel₀ hul (by
    have := hcross j k
    rw [hD] at this
    linear_combination -this)⟩
  refine ⟨δ, by rw [hD, hδ, mul_assoc], fun N hN =>
    dvd_det_submatrix_of_forall_dvd_adjugate (fun j k => ⟨u j * y k,
      mul_left_cancel₀ (mul_ne_zero hul hyl) ?_⟩) hN⟩
  rw [hcross, hD, hδ]
  ring

end Matrix
