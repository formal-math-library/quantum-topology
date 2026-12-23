import Canon.Lemmas.Burau.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Vectors fixed by the Burau matrices of a braid

The Burau matrices `Burau.rep x y n β` of a braid `β` on `n` strands act on `R^n`. The vectors
that a braid fixes are in bijection with those fixed by a conjugate braid, and with those fixed
by the braid on one more strand that is obtained by adding a strand and one crossing of the two
last strands. Hence the number of fixed vectors takes the same value on braids that are related
by Markov moves; for a finite ring it counts colourings of the closure of the braid.

The map that adds a strand enters as any homomorphism `φ` from the braid group on `n` strands to
the braid group on `n + 1` strands that sends each generator to the generator with the same
index.

## Main statements

* `Burau.rep_map_mulVec_snoc`: the Burau matrix of a braid with one strand added acts on the
  first `n` coordinates as the matrix of the braid, and fixes the last coordinate.
* `Burau.card_fixed_one`, `Burau.card_le_card_fixed`, `Burau.card_fixed_lt`: counting the vectors
  that a matrix fixes.
* `Burau.card_fixed_conj`: conjugate braids fix the same number of vectors.
* `Burau.card_fixed_map_mul_σ`, `Burau.card_fixed_map_mul_σ_inv`: adding a strand and a crossing
  of the two last strands does not change the number of fixed vectors.
-/

namespace Burau

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A two-by-two block in a position that does not touch the last coordinate acts on a vector
with one more coordinate through the first coordinates, and keeps the last one. -/
theorem blockFun_snoc (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R) (a : R) :
    blockFun M (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) (Fin.snoc v a : Fin (n + 1) → R) =
      Fin.snoc (blockFun M i v) a := by
  have hlt := i.isLt
  have hlo : lo (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) = (lo i).castSucc := rfl
  have hhi : hi (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) = (hi i).castSucc := rfl
  funext k
  induction k using Fin.lastCases with
  | last =>
    have h1 : Fin.last n ≠ lo (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) := fun e => by
      have := congrArg Fin.val e
      simp [lo_val] at this
      omega
    have h2 : Fin.last n ≠ hi (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) := fun e => by
      have := congrArg Fin.val e
      simp [hi_val] at this
      omega
    rw [blockFun_of_ne _ _ _ h1 h2, Fin.snoc_last, Fin.snoc_last]
  | cast k =>
    rw [Fin.snoc_castSucc]
    simp only [blockFun, hlo, hhi, Fin.snoc_castSucc, Fin.castSucc_inj]

/-- A two-by-two block in the last position acts on a vector with one more coordinate through
its two last coordinates. -/
theorem blockFun_last_snoc (M : Matrix (Fin 2) (Fin 2) R) (v : Fin (n + 1) → R) (a : R) :
    blockFun M (Fin.last n : Fin (n + 2 - 1)) (Fin.snoc v a : Fin (n + 2) → R) =
      Fin.snoc (Function.update v (Fin.last n) (M 0 0 * v (Fin.last n) + M 0 1 * a))
        (M 1 0 * v (Fin.last n) + M 1 1 * a) := by
  have hlo : lo (Fin.last n : Fin (n + 2 - 1)) = (Fin.last n).castSucc := rfl
  have hhi : hi (Fin.last n : Fin (n + 2 - 1)) = Fin.last (n + 1) := rfl
  have hne : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_lt_last _).ne'
  funext k
  induction k using Fin.lastCases with
  | last =>
    rw [← hhi, blockFun_hi, hlo, hhi, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
  | cast k =>
    rw [Fin.snoc_castSucc]
    by_cases hk : k = Fin.last n
    · subst hk
      rw [← hlo, blockFun_lo, hlo, hhi, Fin.snoc_castSucc, Fin.snoc_last,
        Function.update_self]
    · have h1 : k.castSucc ≠ lo (Fin.last n : Fin (n + 2 - 1)) := by
        rw [hlo]
        exact fun e => hk (Fin.castSucc_injective _ e)
      have h2 : k.castSucc ≠ hi (Fin.last n : Fin (n + 2 - 1)) := by
        rw [hhi]
        exact (Fin.castSucc_lt_last k).ne
      rw [blockFun_of_ne _ _ _ h1 h2, Fin.snoc_castSucc, Function.update_of_ne hk]

/-- An invertible matrix undoes its inverse on vectors. -/
theorem mulVec_inv_mulVec (U : (Matrix (Fin n) (Fin n) R)ˣ) (v : Fin n → R) :
    U.val *ᵥ ((U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

/-- The inverse of an invertible matrix undoes the matrix on vectors. -/
theorem inv_mulVec_mulVec (U : (Matrix (Fin n) (Fin n) R)ˣ) (v : Fin n → R) :
    (U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val *ᵥ (U.val *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- Multiplying by the inverse of an invertible matrix: `U⁻¹ w = w'` if and only if
`w = U w'`. -/
theorem inv_mulVec_eq_iff (U : (Matrix (Fin n) (Fin n) R)ˣ) (w w' : Fin n → R) :
    (U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val *ᵥ w = w' ↔ w = U.val *ᵥ w' := by
  constructor
  · rintro rfl
    rw [mulVec_inv_mulVec]
  · rintro rfl
    rw [inv_mulVec_mulVec]

section Map

variable (x y : Rˣ) {φ : Braid.BraidGroup n →* Braid.BraidGroup (n + 1)}

/-- The Burau matrix of a braid with one strand added acts on the first `n` coordinates as the
Burau matrix of the braid, and fixes the last coordinate. -/
theorem rep_map_mulVec_snoc
    (hφ : ∀ i : Fin (n - 1), φ (Braid.BraidGroup.σ i) = Braid.BraidGroup.σ ⟨i.val, by omega⟩)
    (γ : Braid.BraidGroup n) (v : Fin n → R) (a : R) :
    (rep x y (n + 1) (φ γ)).val *ᵥ (Fin.snoc v a : Fin (n + 1) → R) =
      Fin.snoc ((rep x y n γ).val *ᵥ v) a := by
  induction γ using braid_induction generalizing v with
  | one => simp
  | σ i =>
    rw [hφ, rep_σ, rep_σ, gen_val, gen_val, blockMat_mulVec, blockMat_mulVec, blockFun_snoc]
  | inv β ih =>
    rw [map_inv, map_inv, map_inv, inv_mulVec_eq_iff, ih, mulVec_inv_mulVec]
  | mul β γ ihβ ihγ =>
    rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ihγ, ihβ,
      mulVec_mulVec]

end Map

/-- The block matrix of a power is the power of the block matrix. -/
theorem blockMat_pow (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (k : ℕ) :
    blockMat (M ^ k) i = blockMat M i ^ k :=
  map_pow (blockHom i) M k

/-- The identity matrix fixes every vector. -/
theorem card_fixed_one (R : Type*) [CommRing R] (n : ℕ) :
    Nat.card {v : Fin n → R // (1 : Matrix (Fin n) (Fin n) R) *ᵥ v = v} = Nat.card R ^ n := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun v => one_mulVec v), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]

/-- Over a finite ring, a finite set of vectors that a matrix fixes has at most as many elements
as the matrix has fixed vectors. -/
theorem card_le_card_fixed [Finite R] (A : Matrix (Fin n) (Fin n) R) (T : Finset (Fin n → R))
    (h : ∀ v ∈ T, A *ᵥ v = v) : T.card ≤ Nat.card {v : Fin n → R // A *ᵥ v = v} := by
  classical
  have := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, h v hv⟩

/-- Over a finite ring, a matrix that moves some vector fixes fewer vectors than there are. -/
theorem card_fixed_lt [Finite R] (A : Matrix (Fin n) (Fin n) R) {v : Fin n → R}
    (hv : A *ᵥ v ≠ v) : Nat.card {v : Fin n → R // A *ᵥ v = v} < Nat.card R ^ n := by
  classical
  have := Fintype.ofFinite R
  have h := Fintype.card_subtype_lt (p := fun v : Fin n → R => A *ᵥ v = v) hv
  rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h

/-- Conjugate braids fix the same number of vectors. -/
theorem card_fixed_conj (x y : Rˣ) (α γ : Braid.BraidGroup n) :
    Nat.card {v : Fin n → R // (rep x y n (α⁻¹ * γ * α)).val *ᵥ v = v} =
      Nat.card {v : Fin n → R // (rep x y n γ).val *ᵥ v = v} := by
  let e : (Fin n → R) ≃ (Fin n → R) :=
    { toFun := fun v => (rep x y n α).val *ᵥ v
      invFun := fun v => ((rep x y n α)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val *ᵥ v
      left_inv := fun v => inv_mulVec_mulVec _ v
      right_inv := fun v => mulVec_inv_mulVec _ v }
  refine Nat.card_congr (e.subtypeEquiv fun v => ?_)
  change _ ↔ (rep x y n γ).val *ᵥ ((rep x y n α).val *ᵥ v) = (rep x y n α).val *ᵥ v
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, ← mulVec_mulVec,
    ← mulVec_mulVec, inv_mulVec_eq_iff]

section Stabilise

variable (x y : Rˣ) {φ : Braid.BraidGroup (n + 1) →* Braid.BraidGroup (n + 2)}

/-- The vectors fixed by a braid with one strand added and a positive crossing of the two last
strands: the first coordinates are a vector fixed by the braid, and they determine the last
coordinate. -/
theorem rep_map_mul_σ_mulVec_snoc_eq_iff
    (hφ : ∀ i : Fin (n + 1 - 1),
      φ (Braid.BraidGroup.σ i) = Braid.BraidGroup.σ ⟨i.val, by omega⟩)
    (γ : Braid.BraidGroup (n + 1)) (v : Fin (n + 1) → R) (a : R) :
    (rep x y (n + 2) (φ γ * Braid.BraidGroup.σ (Fin.last n))).val *ᵥ
        (Fin.snoc v a : Fin (n + 2) → R) = Fin.snoc v a ↔
      (rep x y (n + 1) γ).val *ᵥ v = v ∧ a = y * v (Fin.last n) := by
  rw [map_mul, Units.val_mul, ← mulVec_mulVec, rep_σ, gen_val, blockMat_mulVec,
    blockFun_last_snoc, rep_map_mulVec_snoc x y hφ, Fin.snoc_inj]
  simp only [block_apply_zero_zero, block_apply_zero_one, block_apply_one_zero,
    block_apply_one_one, zero_mul, add_zero]
  have key : ∀ h3 : a = y * v (Fin.last n),
      (1 - (x : R) * y) * v (Fin.last n) + x * a = v (Fin.last n) := by
    intro h3
    rw [h3]
    ring
  constructor
  · rintro ⟨h1, h2⟩
    rw [key h2.symm, Function.update_eq_self] at h1
    exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    rw [key h2, Function.update_eq_self]
    exact ⟨h1, h2.symm⟩

/-- The vectors fixed by a braid with one strand added and a negative crossing of the two last
strands: the first coordinates are a vector fixed by the braid, and they determine the last
coordinate. -/
theorem rep_map_mul_σ_inv_mulVec_snoc_eq_iff
    (hφ : ∀ i : Fin (n + 1 - 1),
      φ (Braid.BraidGroup.σ i) = Braid.BraidGroup.σ ⟨i.val, by omega⟩)
    (γ : Braid.BraidGroup (n + 1)) (v : Fin (n + 1) → R) (a : R) :
    (rep x y (n + 2) (φ γ * (Braid.BraidGroup.σ (Fin.last n))⁻¹)).val *ᵥ
        (Fin.snoc v a : Fin (n + 2) → R) = Fin.snoc v a ↔
      (rep x y (n + 1) γ).val *ᵥ v = v ∧ a = y * v (Fin.last n) := by
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have hy : ((y⁻¹ : Rˣ) : R) * (y : R) = 1 := Units.inv_mul y
  rw [map_mul, Units.val_mul, ← mulVec_mulVec, map_inv, rep_σ, gen_inv_val, blockMat_mulVec,
    blockFun_last_snoc, rep_map_mulVec_snoc x y hφ, Fin.snoc_inj]
  have e00 : blockInv x y 0 0 = 0 := rfl
  have e01 : blockInv x y 0 1 = ((y⁻¹ : Rˣ) : R) := rfl
  have e10 : blockInv x y 1 0 = ((x⁻¹ : Rˣ) : R) := rfl
  have e11 : blockInv x y 1 1 = 1 - ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R) := rfl
  simp only [e00, e01, e10, e11, zero_mul, zero_add]
  have key : ∀ h3 : a = y * v (Fin.last n), ((y⁻¹ : Rˣ) : R) * a = v (Fin.last n) := by
    intro h3
    rw [h3, ← mul_assoc, hy, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : a = y * v (Fin.last n) := by
      linear_combination (-(x : R) * y) * h2 +
        ((y : R) * v (Fin.last n) - ((y⁻¹ : Rˣ) : R) * y * a) * hx - a * hy
    rw [key h3, Function.update_eq_self] at h1
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    rw [key h2, Function.update_eq_self]
    refine ⟨h1, ?_⟩
    rw [h2]
    linear_combination (-((x⁻¹ : Rˣ) : R) * v (Fin.last n)) * hy

end Stabilise

/-- The bijection behind `card_fixed_map_mul_σ` and `card_fixed_map_mul_σ_inv`: if a matrix `A`
fixes the vector `(v, a)` exactly when the matrix `B` fixes `v` and `a = c v_n`, then `A` and `B`
fix the same number of vectors. -/
theorem card_fixed_eq_of_snoc (c : R) (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ (v : Fin (n + 1) → R) (a : R),
      A *ᵥ (Fin.snoc v a : Fin (n + 2) → R) = Fin.snoc v a ↔
        B *ᵥ v = v ∧ a = c * v (Fin.last n)) :
    Nat.card {w : Fin (n + 2) → R // A *ᵥ w = w} =
      Nat.card {v : Fin (n + 1) → R // B *ᵥ v = v} := by
  have hw : ∀ w : Fin (n + 2) → R, A *ᵥ w = w →
      B *ᵥ (Fin.init w : Fin (n + 1) → R) = Fin.init w ∧
        w (Fin.last (n + 1)) = c * (Fin.init w : Fin (n + 1) → R) (Fin.last n) := by
    intro w hw
    apply (h _ _).1
    rw [Fin.snoc_init_self]
    exact hw
  refine Nat.card_congr
    { toFun := fun w => ⟨Fin.init w.1, (hw w.1 w.2).1⟩
      invFun := fun v => ⟨Fin.snoc v.1 (c * v.1 (Fin.last n)), (h _ _).2 ⟨v.2, rfl⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨w, hw'⟩
    apply Subtype.ext
    change (Fin.snoc (Fin.init w) (c * (Fin.init w : Fin (n + 1) → R) (Fin.last n)) :
      Fin (n + 2) → R) = w
    rw [← (hw w hw').2, Fin.snoc_init_self]
  · rintro ⟨v, hv⟩
    apply Subtype.ext
    change (Fin.init (Fin.snoc v (c * v (Fin.last n)) : Fin (n + 2) → R) :
      Fin (n + 1) → R) = v
    exact Fin.init_snoc _ _

section Stabilise

variable (x y : Rˣ) {φ : Braid.BraidGroup (n + 1) →* Braid.BraidGroup (n + 2)}

/-- Adding a strand and a positive crossing of the two last strands does not change the number
of vectors that a braid fixes. -/
theorem card_fixed_map_mul_σ
    (hφ : ∀ i : Fin (n + 1 - 1),
      φ (Braid.BraidGroup.σ i) = Braid.BraidGroup.σ ⟨i.val, by omega⟩)
    (γ : Braid.BraidGroup (n + 1)) :
    Nat.card {w : Fin (n + 2) → R //
        (rep x y (n + 2) (φ γ * Braid.BraidGroup.σ (Fin.last n))).val *ᵥ w = w} =
      Nat.card {v : Fin (n + 1) → R // (rep x y (n + 1) γ).val *ᵥ v = v} :=
  card_fixed_eq_of_snoc (y : R) _ _ (rep_map_mul_σ_mulVec_snoc_eq_iff x y hφ γ)

/-- Adding a strand and a negative crossing of the two last strands does not change the number
of vectors that a braid fixes. -/
theorem card_fixed_map_mul_σ_inv
    (hφ : ∀ i : Fin (n + 1 - 1),
      φ (Braid.BraidGroup.σ i) = Braid.BraidGroup.σ ⟨i.val, by omega⟩)
    (γ : Braid.BraidGroup (n + 1)) :
    Nat.card {w : Fin (n + 2) → R //
        (rep x y (n + 2) (φ γ * (Braid.BraidGroup.σ (Fin.last n))⁻¹)).val *ᵥ w = w} =
      Nat.card {v : Fin (n + 1) → R // (rep x y (n + 1) γ).val *ᵥ v = v} :=
  card_fixed_eq_of_snoc (y : R) _ _ (rep_map_mul_σ_inv_mulVec_snoc_eq_iff x y hφ γ)

end Stabilise

end Burau
