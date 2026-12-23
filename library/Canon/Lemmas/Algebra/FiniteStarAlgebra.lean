import Canon.Algebra.MultiMatrix
import Canon.Lemmas.Algebra.StarSemisimple
import Canon.Lemmas.FurtherTheory.AGS.PositiveStar
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Finite-dimensional C*-algebras without their norm

A complex `*`-algebra of finite dimension is a finite direct sum of full matrix algebras exactly
when `star x * x = 0` only for `x = 0` (`MultiMatrixAlgebra.exists_starAlgEquiv_iff`). This holds in
every finite-dimensional C*-algebra (`MultiMatrixAlgebra.exists_starAlgEquiv`).
-/

open Matrix
open scoped ComplexOrder

namespace MultiMatrixAlgebra

/-- An involution of a matrix algebra for which `σ x * x = 0` only for `x = 0` is, up to an
isomorphism of algebras, the conjugate transposition. -/
theorem exists_algEquiv_involution {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ → Matrix n n ℂ} (hσ : ∀ x, σ (σ x) = x)
    (hadd : ∀ x y, σ (x + y) = σ x + σ y) (hmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hsmul : ∀ (c : ℂ) (x), σ (c • x) = star c • σ x) (hpos : ∀ x, σ x * x = 0 → x = 0) :
    ∃ ψ : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ, ∀ x, ψ (σ x) = (ψ x)ᴴ :=
  @FurtherTheory.exists_algEquiv_conjTranspose n _ _ (Matrix n n ℂ) _
    { star := σ, star_involutive := hσ, star_mul := hmul, star_add := hadd } _
    (@StarModule.mk ℂ (Matrix n n ℂ) _ ⟨σ⟩ _ hsmul) AlgEquiv.refl hpos

variable {m : ℕ} {d : Fin m → ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Each component of an isomorphism of algebras onto a sum of matrix algebras becomes a
`*`-homomorphism after an automorphism of the matrix algebra. -/
theorem exists_algEquiv_apply_star (h : ∀ x : A, star x * x = 0 → x = 0)
    (φ : A ≃ₐ[ℂ] MultiMatrixAlgebra d) (i : Fin m) [NeZero (d i)] :
    ∃ ψ : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ,
      ∀ a : A, ψ (φ (star a) i) = (ψ (φ a i))ᴴ := by
  let E (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) : A := φ.symm (Pi.single i M)
  have hφE (M) : φ (E M) = Pi.single i M := φ.apply_symm_apply _
  have hEi (M) : φ (E M) i = M := by rw [hφE, Pi.single_eq_same]
  have hl (a : A) (M) : a * E M = E (φ a i * M) := φ.injective (by
    rw [map_mul, hφE, hφE]
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj])
  have hr (a : A) (M) : E M * a = E (M * φ a i) := φ.injective (by
    rw [map_mul, hφE, hφE]
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj])
  have hmul (M N) : E (M * N) = E M * E N := by rw [hl, hEi]
  have h0 {M} (hM : E M = 0) : M = 0 := by rw [← hEi M, hM, map_zero, Pi.zero_apply]
  have hone : φ (star (E 1)) i = 1 := by
    obtain ⟨c, hc⟩ : φ (star (E 1)) i ∈ Set.range (scalar (Fin (d i))) := by
      refine mem_range_scalar_iff_commute_single'.2 fun j k => ?_
      rw [← hEi (single j k 1)]
      show φ _ i * φ _ i = φ _ i * φ _ i
      rw [← Pi.mul_apply, ← Pi.mul_apply, ← map_mul, ← map_mul, ← star_star (E (single j k 1)),
        ← star_mul, ← star_mul, hl, hr, mul_one, one_mul]
    have hcc : c * c = c := by
      have h1 : φ (star (E 1)) i = φ (star (E 1)) i * φ (star (E 1)) i := by
        rw [← Pi.mul_apply, ← map_mul, ← star_mul, ← hmul, mul_one]
      rw [← hc, ← map_mul] at h1
      exact (scalar_inj.1 h1).symm
    rcases eq_or_ne c 0 with rfl | hc0
    · refine absurd (h0 (h (E 1) ?_)) one_ne_zero
      rw [hl, ← hc, map_zero, zero_mul]
      exact φ.injective (by rw [hφE, Pi.single_zero, map_zero])
    · rw [← hc, mul_right_cancel₀ hc0 (hcc.trans (one_mul c).symm), map_one]
  have hstar (a : A) : φ (star a) i = φ (star (E (φ a i))) i := by
    rw [← mul_one (φ a i), ← hl, star_mul, map_mul, Pi.mul_apply, hone, one_mul]
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_involution (σ := fun M => φ (star (E M)) i)
    (fun M => by rw [← hstar, star_star, hEi])
    (fun M N => by simp [E, Pi.single_add]) (fun M N => by simp [hmul])
    (fun c M => by simp [E, Pi.single_smul]) fun M hM => h0 (h _ (by
      rw [hl, hM]
      exact φ.injective (by rw [hφE, Pi.single_zero, map_zero])))
  exact ⟨ψ, fun a => by rw [hstar, hψ]⟩

/-- **A complex `*`-algebra of finite dimension is a finite direct sum of full matrix algebras
exactly when `star x * x = 0` only for `x = 0`.** -/
theorem exists_starAlgEquiv_iff [FiniteDimensional ℂ A] :
    (∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, NeZero (n i)) ∧ Nonempty (A ≃⋆ₐ[ℂ] MultiMatrixAlgebra n)) ↔
      ∀ x : A, star x * x = 0 → x = 0 := by
  constructor
  · rintro ⟨k, n, -, ⟨e⟩⟩ x hx
    refine (map_eq_zero_iff e e.injective).1 (funext fun i => conjTranspose_mul_self_eq_zero.1 ?_)
    have := congrFun ((map_mul e _ _).symm.trans ((congrArg e hx).trans (map_zero e))) i
    rwa [map_star] at this
  · intro h
    have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
    have := Canon.isSemisimpleRing_of_star_mul_self_eq_zero h
    obtain ⟨k, n, hn, ⟨φ⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
    choose ψ hψ using exists_algEquiv_apply_star h φ
    exact ⟨k, n, hn, ⟨.ofAlgEquiv (φ.trans (.piCongrRight fun i => ψ i))
      fun a => funext fun i => hψ i a⟩⟩

/-- **Every finite-dimensional C*-algebra is a finite direct sum of full matrix algebras.** -/
theorem exists_starAlgEquiv (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, NeZero (n i)) ∧ Nonempty (A ≃⋆ₐ[ℂ] MultiMatrixAlgebra n) :=
  exists_starAlgEquiv_iff.2 fun _ => CStarRing.star_mul_self_eq_zero_iff _ |>.1

end MultiMatrixAlgebra
