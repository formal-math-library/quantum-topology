/-
The Cartan decomposition of GL(2) over a field with a valuation.
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.NumberTheory.LocalField.Basic

/-!
# The Cartan decomposition of `GL(2, F)`

## Main definitions

* `ComplementaryLemmas.DepthZero.incl`: integral matrices with integral inverse, as elements of `GL(2, F)`.
* `ComplementaryLemmas.DepthZero.diag t`: the diagonal matrix with entries `1` and `t`.

## Main results

* `ComplementaryLemmas.DepthZero.exists_cartan`: every element of `GL(2, F)` is a scalar times a product
  `k₁ diag(1, t) k₂`, with `k₁` and `k₂` in `GL(2, 𝒪_F)` and `t` in `𝒪_F`.
-/

noncomputable section

open Matrix ValuativeRel GeneralLinearGroup

namespace ComplementaryLemmas.DepthZero

/-- The diagonal matrices with first entry one. -/
def diag {R : Type*} [CommRing R] : Rˣ →* GL (Fin 2) R :=
  Units.map
    { toFun t := diagonal ![1, t]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' s t := by
        rw [diagonal_mul_diagonal]
        congr 1
        ext i
        fin_cases i <;> simp }

theorem val_diag {R : Type*} [CommRing R] (t : Rˣ) :
    (diag t : Matrix (Fin 2) (Fin 2) R) = diagonal ![1, (t : R)] := rfl

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The inclusion of `GL(2, 𝒪_F)` in `GL(2, F)`. -/
abbrev incl : GL (Fin 2) 𝒪[F] →* GL (Fin 2) F := GeneralLinearGroup.map (𝒪[F]).subtype

/-- The permutation matrix that exchanges the two coordinates, if `i = 1`. -/
def swap (i : Fin 2) : GL (Fin 2) 𝒪[F] :=
  if i = 0 then 1 else
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem swap_mul_apply (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) 𝒪[F]) :
    ((swap (F := F) i).val * M * (swap (F := F) j).val) 0 0 = M i j := by
  fin_cases i <;> fin_cases j <;> simp [swap, mul_apply, vecMul, dotProduct]

theorem swap_mul_swap (i : Fin 2) : (swap i : GL (Fin 2) 𝒪[F]) * swap i = 1 := by
  fin_cases i
  · simp [swap]
  · exact Units.ext (by simp [swap, one_fin_two])

/-- The lower triangular unipotent matrices. -/
def lower (c : 𝒪[F]) : GL (Fin 2) 𝒪[F] :=
  ⟨!![1, 0; c, 1], !![1, 0; -c, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- An integral matrix with an entry `1` is `k₁ diag(1, t) k₂`. -/
theorem exists_eq_mul_diagonal_mul (M : Matrix (Fin 2) (Fin 2) 𝒪[F]) {i j : Fin 2}
    (h : M i j = 1) :
    ∃ (k₁ k₂ : GL (Fin 2) 𝒪[F]) (t : 𝒪[F]), M = k₁.val * diagonal ![1, t] * k₂.val := by
  have hs (i : Fin 2) : (swap (F := F) i).val * (swap (F := F) i).val = 1 :=
    congrArg Units.val (swap_mul_swap i)
  obtain ⟨N, hN⟩ : ∃ N, (swap (F := F) i).val * M * (swap (F := F) j).val = N := ⟨_, rfl⟩
  have hN1 : N 0 0 = 1 := hN ▸ (swap_mul_apply i j M).trans h
  have hM : M = (swap (F := F) i).val * N * (swap (F := F) j).val := by
    rw [← hN, mul_assoc, mul_assoc, hs j, mul_one, ← mul_assoc, hs i, one_mul]
  have hNt : N = (lower (N 1 0)).val * diagonal ![1, N 1 1 - N 1 0 * N 0 1] *
      (upperRightHom (N 0 1)).val := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [lower, hN1, mul_apply, vecMul_diagonal]
  refine ⟨swap i * lower (N 1 0), upperRightHom (N 0 1) * swap j, N 1 1 - N 1 0 * N 0 1,
    hM.trans ((congrArg (fun N' => (swap (F := F) i).val * N' * (swap (F := F) j).val) hNt).trans
      (by simp only [Units.val_mul, mul_assoc]))⟩

/-- **The Cartan decomposition of `GL(2, F)`.** -/
theorem exists_cartan (g : GL (Fin 2) F) : ∃ (a t : Fˣ) (k₁ k₂ : GL (Fin 2) 𝒪[F]),
    (t : F) ∈ 𝒪[F] ∧ g = scalar (Fin 2) a * (incl k₁ * diag t * incl k₂) := by
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun p : Fin 2 × Fin 2 => valuation F (g p.1 p.2)
  have he : g i j ≠ 0 := fun h => by
    have h0 (p q : Fin 2) : g p q = 0 := by
      have := hij (p, q)
      simpa [h] using this
    exact g.det_ne_zero (by rw [det_fin_two, h0 0 0, h0 0 1]; simp)
  obtain ⟨e, he'⟩ : ∃ e : Fˣ, (e : F) = g i j := ⟨Units.mk0 _ he, rfl⟩
  have hpos : 0 < valuation F e := zero_lt_iff.2 ((valuation F).ne_zero_iff.2 e.ne_zero)
  let M : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun p q => ⟨(e : F)⁻¹ * g p q, by
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (he' ▸ hij (p, q))⟩
  obtain ⟨k₁, k₂, t, hM⟩ := exists_eq_mul_diagonal_mul M (i := i) (j := j)
    (Subtype.ext ((congrArg ((e : F)⁻¹ * ·) he'.symm).trans (inv_mul_cancel₀ e.ne_zero)))
  have hg : (g : Matrix (Fin 2) (Fin 2) F) = (e : F) • (𝒪[F]).subtype.mapMatrix M := by
    ext p q
    exact (mul_inv_cancel_left₀ e.ne_zero _).symm
  have ht : (t : F) ≠ 0 := fun h => g.det_ne_zero (by
    have h' : t = 0 := Subtype.ext h
    rw [hg, det_smul, ← RingHom.map_det, hM, det_mul, det_mul, h']
    simp)
  refine ⟨e, Units.mk0 _ ht, k₁, k₂, t.2, Units.ext ?_⟩
  rw [hg, hM, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_diag]
  have hd : (𝒪[F]).subtype.mapMatrix (diagonal ![1, t]) = diagonal ![1, (t : F)] := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  rw [hd, smul_eq_diagonal_mul]
  rfl

end ComplementaryLemmas.DepthZero
