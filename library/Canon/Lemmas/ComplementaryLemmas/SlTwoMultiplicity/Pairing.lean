import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Action

/-!
# A pairing of polynomials

The divided difference of the longest permutation of `i` variables makes the product of two
polynomials into a pairing for which every divided difference is its own adjoint.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

/-- The divided difference of the longest permutation of `i` variables. -/
def top : (i : ℕ) → Module.End ℤ (MvPolynomial (Fin i) ℤ)
  | 0 => 1
  | n + 1 => divDiffOfPerm ℤ (Perm.longestElement n)

variable {i : ℕ}

/-- The divided difference of the longest permutation kills every divided difference. -/
theorem top_dd (j : Fin (i - 1)) (f : MvPolynomial (Fin i) ℤ) : top i (dd i j f) = 0 := by
  cases i with
  | zero => exact j.elim0
  | succ n =>
    have h := (Schubert.leaves ℤ n).mul (Perm.longestElement n) (Perm.coxeterGen n j)
    rw [if_neg, Schubert.divDiffOfPerm_coxeterGen] at h
    · have := LinearMap.congr_fun h f
      rw [Module.End.mul_apply, divDiff, LinearMap.neg_apply, map_neg, LinearMap.zero_apply,
        neg_eq_zero] at this
      exact this
    · have h₁ := Schubert.coxeterLength_le_longestElement n
        (Perm.longestElement n * Perm.coxeterGen n j)
      have h₂ := Schubert.coxeterLength_coxeterGen n j
      omega

/-- The divided difference of the longest permutation is linear over the symmetric polynomials. -/
theorem top_mul {s : MvPolynomial (Fin i) ℤ} (hs : s.IsSymmetric) (f : MvPolynomial (Fin i) ℤ) :
    top i (s * f) = s * top i f := by
  cases i with
  | zero => rfl
  | succ n => exact Schubert.hLin ℤ n (Perm.longestElement n) ⟨s, hs⟩ f

/-- The divided difference of the longest permutation takes the staircase monomial to `1`. -/
theorem top_stair : top i (∏ a : Fin i, X a ^ (i - 1 - (a : ℕ))) = 1 := by
  cases i with
  | zero => simp [top]
  | succ n => exact (Schubert.leaves ℤ n).top

/-- Every divided difference is its own adjoint. -/
theorem top_dd_mul (j : Fin (i - 1)) (f g : MvPolynomial (Fin i) ℤ) :
    top i (dd i j f * g) = top i (f * dd i j g) := by
  have h : dd i j (f * rename (sw j) g) = dd i j f * g - f * dd i j g := dd_unique j (by
    have h₁ := mul_dd j f
    have h₂ := mul_dd j g
    have h₃ : rename (sw j) (rename (sw j) g) = g := by
      rw [rename_rename, ← Perm.coe_mul, sw, swap_mul_self, Perm.coe_one, rename_id_apply]
    rw [map_mul, h₃]
    linear_combination g * h₁ - f * h₂)
  rw [← sub_eq_zero, ← map_sub, ← h, top_dd]

section Last

variable {d m : ℕ}

/-- The embedding of the last `d` of `m` indices. -/
def shift (hm : d ≤ m) (a : Fin d) : Fin m := ⟨a + (m - d), by omega⟩

/-- The embedding of the last indices is injective. -/
theorem shift_injective (hm : d ≤ m) : Function.Injective (shift hm) := fun a b h => by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa [shift] using this)

/-- The polynomial in the last `d` of `m` variables that is left when the other variables are set to
zero. -/
def last (R : Type*) [CommRing R] (d m : ℕ) : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin d) R :=
  aeval fun a => if h : m - d ≤ (a : ℕ) ∧ (a : ℕ) - (m - d) < d then X ⟨a - (m - d), h.2⟩ else 0

variable (R : Type*) [CommRing R]

/-- The last variables stay. -/
theorem last_X (hm : d ≤ m) (a : Fin d) : last R d m (X (shift hm a)) = X a := by
  rw [last, aeval_X, dif_pos ⟨by simp [shift], by simp [shift]⟩]
  congr 1
  exact Fin.ext (by simp [shift])

/-- The other variables become zero. -/
theorem last_X_of_lt {a : Fin m} (ha : (a : ℕ) < m - d) : last R d m (X a) = 0 := by
  rw [last, aeval_X, dif_neg fun h => by omega]

/-- A polynomial in the last variables stays. -/
theorem last_rename (hm : d ≤ m) (f : MvPolynomial (Fin d) R) :
    last R d m (rename (shift hm) f) = f := by
  have : (last R d m).comp (rename (shift hm)) = AlgHom.id R _ := algHom_ext fun a => by
    rw [AlgHom.comp_apply, rename_X, last_X R hm]
    rfl
  exact DFunLike.congr_fun this f

/-- Setting variables to zero and extending the coefficients. -/
theorem last_map (f : MvPolynomial (Fin m) ℤ) :
    last R d m (map (algebraMap ℤ R) f) = map (algebraMap ℤ R) (last ℤ d m f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, map_X, last, last, aeval_X, aeval_X]
    split_ifs
    · rw [map_X]
    · rw [map_zero]

/-- The crossing at the last strands. -/
def shiftCrossing (hm : d ≤ m) (j : Fin (d - 1)) : Fin (m - 1) := ⟨j + (m - d), by omega⟩

/-- The left strand of a crossing at the last strands. -/
theorem lft_shiftCrossing (hm : d ≤ m) (j : Fin (d - 1)) :
    lft (shiftCrossing hm j) = shift hm (lft j) := rfl

/-- The right strand of a crossing at the last strands. -/
theorem rgt_shiftCrossing (hm : d ≤ m) (j : Fin (d - 1)) :
    rgt (shiftCrossing hm j) = shift hm (rgt j) :=
  Fin.ext (by simp [rgt, shift, shiftCrossing]; omega)

/-- The divided differences at the last variables, when the other variables are set to zero. -/
theorem last_dd (hm : d ≤ m) (j : Fin (d - 1)) (f : MvPolynomial (Fin m) ℤ) :
    last ℤ d m (dd m (shiftCrossing hm j) f) = dd d j (last ℤ d m f) := by
  refine (dd_unique j ?_).symm
  have hs : (last ℤ d m).comp (rename (sw (shiftCrossing hm j))) =
      (rename (sw j)).comp (last ℤ d m) := algHom_ext fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
    by_cases ha : (a : ℕ) < m - d
    · rw [sw, swap_apply_of_ne_of_ne, last_X_of_lt ℤ ha, map_zero]
      · exact fun h => by rw [h, lft_shiftCrossing] at ha; simp [shift] at ha
      · exact fun h => by rw [h, rgt_shiftCrossing] at ha; simp [shift] at ha
    · obtain ⟨b, rfl⟩ : ∃ b, shift hm b = a := ⟨⟨a - (m - d), by omega⟩, Fin.ext (by
        simp only [shift]; omega)⟩
      rw [sw, lft_shiftCrossing, rgt_shiftCrossing, (shift_injective hm).swap_apply, last_X,
        last_X, rename_X]
      rfl
  have h := congrArg (last ℤ d m) (mul_dd (shiftCrossing hm j) f)
  rw [map_mul, map_sub, map_sub, lft_shiftCrossing, rgt_shiftCrossing, last_X, last_X] at h
  rw [h]
  exact congrArg (_ - ·) (DFunLike.congr_fun hs f)

end Last

end ComplementaryLemmas.SlTwoMultiplicity
