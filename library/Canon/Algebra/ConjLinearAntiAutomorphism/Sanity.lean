import Canon.Algebra.ConjLinearAntiAutomorphism
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for conjugate-linear anti-automorphisms

The star of a star algebra, in particular complex conjugation and the conjugate transpose, is
one; the identity of `ℂ` (linear), the entrywise conjugation of `2 × 2` matrices (multiplicative)
and the zero map are not, nor is a map of the dual numbers that is not additive; two of them compose to a linear automorphism and such a map fixes `1`.
-/

namespace Algebra.ConjLinearAntiAutomorphismSanity

open Matrix

/-- The star operation of a complex star algebra is a conjugate-linear anti-automorphism. -/
theorem star_isConjLinearAntiAutomorphism {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] : IsConjLinearAntiAutomorphism (R := ℂ) (star : A → A) :=
  ⟨star_involutive.bijective, star_add, fun c x => by rw [star_smul]; rfl, star_mul⟩

/-- Complex conjugation is a conjugate-linear anti-automorphism of `ℂ`. -/
theorem conj_isConjLinearAntiAutomorphism :
    IsConjLinearAntiAutomorphism (R := ℂ) (starRingEnd ℂ : ℂ → ℂ) :=
  ⟨(starRingAut : ℂ ≃+* ℂ).bijective, map_add _, fun c x => map_mul _ c x,
    fun x y => (map_mul _ x y).trans (mul_comm _ _)⟩

/-- The conjugate transpose of `2 × 2` matrices is a conjugate-linear anti-automorphism. -/
theorem conjTranspose_isConjLinearAntiAutomorphism :
    IsConjLinearAntiAutomorphism (R := ℂ)
      (Matrix.conjTranspose : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
  star_isConjLinearAntiAutomorphism (A := Matrix (Fin 2) (Fin 2) ℂ)

/-- The identity of `ℂ` is linear, so it is not conjugate-linear. -/
theorem not_id : ¬ IsConjLinearAntiAutomorphism (R := ℂ) (_root_.id : ℂ → ℂ) := fun h => by
  have := congrArg Complex.im (h.2.2.1 Complex.I 1)
  simp at this
  norm_num at this

/-- The zero map is not bijective, so it is not a conjugate-linear anti-automorphism. -/
theorem not_zero : ¬ IsConjLinearAntiAutomorphism (R := ℂ) (fun _ : ℂ => (0 : ℂ)) := fun h =>
  zero_ne_one (h.1.1 (a₁ := 0) (a₂ := 1) rfl)

/-- Entrywise conjugation of `2 × 2` matrices keeps the order of products, so it is not a
conjugate-linear anti-automorphism, though it is bijective and conjugate-linear. -/
theorem not_map_conj : ¬ IsConjLinearAntiAutomorphism (R := ℂ)
    (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.map (starRingEnd ℂ)) := fun h => by
  have h' := congrFun (congrFun (h.2.2.2 !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h'

open TrivSqZeroExt in
/-- On the dual numbers `ℂ ⊕ ℂ ε` the map that conjugates and doubles `ε` on units only is
bijective, conjugate-linear and multiplicative but not additive, so it is no conjugate-linear
anti-automorphism. -/
theorem not_unitwise : ¬ IsConjLinearAntiAutomorphism (R := ℂ) fun x : TrivSqZeroExt ℂ ℂ =>
    (inl (starRingEnd ℂ x.fst) + inr ((if x.fst = 0 then 1 else 2) * starRingEnd ℂ x.snd) :
      TrivSqZeroExt ℂ ℂ) := fun h => by
  have h' := congrArg TrivSqZeroExt.snd (h.2.1 (inl 1) (inr 1))
  simp at h'

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [Algebra R A] {s t : A → A}

/-- A conjugate-linear anti-automorphism fixes the unit. -/
theorem map_one (h : IsConjLinearAntiAutomorphism (R := R) s) : s 1 = 1 := by
  obtain ⟨y, hy⟩ := h.1.2 1
  have := h.2.2.2 1 y
  rwa [one_mul, hy, one_mul, eq_comm] at this

/-- A conjugate-linear anti-automorphism sends a scalar to its conjugate. -/
theorem map_algebraMap (h : IsConjLinearAntiAutomorphism (R := R) s) (c : R) :
    s (algebraMap R A c) = algebraMap R A (starRingEnd R c) := by
  rw [Algebra.algebraMap_eq_smul_one, h.2.2.1, map_one h, ← Algebra.algebraMap_eq_smul_one]

/-- The composite of two of them is linear and multiplicative. -/
theorem comp_linear_mul (h : IsConjLinearAntiAutomorphism (R := R) s)
    (h' : IsConjLinearAntiAutomorphism (R := R) t) :
    (∀ (c : R) x, s (t (c • x)) = c • s (t x)) ∧ ∀ x y, s (t (x * y)) = s (t x) * s (t y) := by
  refine ⟨fun c x => ?_, fun x y => ?_⟩
  · rw [h'.2.2.1, h.2.2.1, starRingEnd_self_apply]
  · rw [h'.2.2.2, h.2.2.2]

/-- A conjugate-linear anti-automorphism is additive: it preserves sums and zero. -/
theorem map_zero_and_add (h : IsConjLinearAntiAutomorphism (R := R) s) :
    s 0 = 0 ∧ ∀ x y, s (x + y) = s x + s y :=
  ⟨by simpa using h.2.2.1 0 1, h.2.1⟩

end Algebra.ConjLinearAntiAutomorphismSanity
