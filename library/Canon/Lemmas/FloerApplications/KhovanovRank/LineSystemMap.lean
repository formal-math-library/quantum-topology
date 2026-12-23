/-
Changes of coefficients and triangular slots in rectangle counts with transport on the lines.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.LineSquare
import Mathlib.Algebra.Group.Submonoid.Defs

/-!
# Coefficients and triangularity

A change of the coefficient ring acts on the count of a system of lines entry by entry, and on a
line whose steps and carried family have no entry that lowers the slot, for an order of the
slots, the count lowers it at no entry.

## Main results

* `Grid.LineSystem.totalMatrix_map`: naturality in the coefficients.
* `Grid.LineSystem.totalMatrix_apply_eq_zero`: triangularity.
* `Grid.LineTransport.path_full_scalar`: the full turns on a line of scalars.
-/

open Finset Matrix

namespace Grid

namespace LineTransport

variable {n : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (L : LineTransport n R A) (p : Fin n)

/-- The paths stay in a multiplicative monoid that contains the steps. -/
theorem path_mem {U : Submonoid A} (hu : ∀ j, L.up j ∈ U) (hd : ∀ j, L.down j ∈ U) (a b : ℤ) :
    L.path p a b ∈ U := by
  unfold path
  split_ifs
  · induction (b - a).toNat with
    | zero => exact U.one_mem
    | succ m ih => exact U.mul_mem ih (hu _)
  · induction (a - b).toNat with
    | zero => exact U.one_mem
    | succ m ih => exact U.mul_mem ih (hd _)

/-- The paths of two transports correspond along a multiplicative map matching the steps. -/
theorem map_path {R' A' : Type*} [CommSemiring R'] [Semiring A'] [Algebra R' A']
    (L' : LineTransport n R' A') (φ : A →* A') (hu : ∀ j, φ (L.up j) = L'.up j)
    (hd : ∀ j, φ (L.down j) = L'.down j) (a b : ℤ) : φ (L.path p a b) = L'.path p a b := by
  unfold path
  split_ifs
  · induction (b - a).toNat with
    | zero => exact map_one φ
    | succ m ih => rw [upProd, map_mul, ih, hu, upProd]
  · induction (a - b).toNat with
    | zero => exact map_one φ
    | succ m ih => rw [downProd, map_mul, ih, hd, downProd]

/-- Every position is visited once in a full turn. -/
theorem visits_full (j : Fin n) : visits p (Ico 0 (n : ℤ)) j = 1 := by
  refine le_antisymm (visits_le_one p (a := 0) (by simp) j) (card_pos.2 ⟨arcLength p j, ?_⟩)
  rw [mem_filter]
  exact ⟨mem_Ico.2 ⟨by omega, by exact_mod_cast arcLength_lt p j⟩, shift_arcLength p j⟩

/-- On a line that moves only upwards by scalars, the full turns. -/
theorem path_full_scalar (hu : ∀ j, L.up j = L.weight j • 1) (hd : ∀ j, L.down j = 1) :
    L.path p 0 n = (∏ j, L.weight j) • 1 ∧ L.path p n 0 = 1 := by
  refine ⟨?_, ?_⟩
  · have h : ∀ m : ℕ,
        L.upProd p 0 m = (∏ i ∈ Ico (0 : ℤ) m, L.weight (shift i p)) • 1 := fun m => by
      induction m with
      | zero => simp [upProd]
      | succ m ih =>
        rw [upProd, ih, hu, zero_add, smul_mul_smul_comm, one_mul]
        congr 1
        have e : Ico (0 : ℤ) ((m + 1 : ℕ) : ℤ) = insert (m : ℤ) (Ico 0 (m : ℤ)) := by
          ext i
          simp
          omega
        rw [e, prod_insert (by simp), mul_comm]
    rw [path, if_pos (by omega), show ((n : ℤ) - 0).toNat = n by omega, h, prod_comp_shift]
    simp [visits_full]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · have := p.isLt
      omega
    · exact L.path_eq_one_of_down p hd (by exact_mod_cast hn)

end LineTransport

namespace LineSystem

variable {n : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {S : Fin n → Type*}
  [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)] (Q : LineSystem n R S)

/-- The entries of the count: the rectangles, and on the diagonal the carried families. -/
theorem totalMatrix_apply (x y : Equiv.Perm (Fin n)) (s t : ∀ c, S c) :
    Q.totalMatrix (x, s) (y, t) =
      (∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if r.tgt = y then ∏ c, (Q.line c).factor r.rect.chain (x c) c (s c) (t c) else 0) +
      if x = y then ∑ c, site c (Q.conn c (x c)) s t else 0 := by
  rw [totalMatrix, compRingEquiv_apply, comp_apply, stateMatrix, Matrix.add_apply,
    Matrix.add_apply]
  congr 1
  · rw [rectBlock, of_apply, Matrix.sum_apply]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> rfl
  · rw [diagonal_apply]
    split_ifs
    · rw [diagonalMatrix, Matrix.sum_apply]
    · rfl

/-- **Naturality in the coefficients.** -/
theorem totalMatrix_map (Q' : LineSystem n R' S) (φ : R →+* R')
    (hu : ∀ c j, ((Q.line c).up j).map φ = (Q'.line c).up j)
    (hd : ∀ c j, ((Q.line c).down j).map φ = (Q'.line c).down j)
    (hw : ∀ c j, φ ((Q.line c).weight j) = (Q'.line c).weight j)
    (hG : ∀ c j, (Q.conn c j).map φ = Q'.conn c j) :
    Q.totalMatrix.map φ = Q'.totalMatrix := by
  ext ⟨x, s⟩ ⟨y, t⟩
  have hsite : ∀ c (A : Matrix (S c) (S c) R), φ (site c A s t) = site c (A.map φ) s t := by
    intro c A
    rw [site, site, piProd_apply, piProd_apply, map_prod]
    refine prod_congr rfl fun i _ => ?_
    rcases eq_or_ne i c with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      simp [Matrix.one_apply, apply_ite φ]
  rw [Matrix.map_apply, totalMatrix_apply, totalMatrix_apply, map_add, map_sum, apply_ite φ,
    map_sum, map_zero]
  simp only [apply_ite φ, map_zero, map_prod, hsite, hG]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · refine prod_congr rfl fun c _ => ?_
    have hp := (Q.line c).map_path (x c) (Q'.line c) (φ.mapMatrix (m := S c)).toMonoidHom
      (fun j => hu c j)
      (fun j => hd c j) 0 (colJump r.rect.chain c)
    rw [LineTransport.factor, LineTransport.factor, ← hp, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, map_prod]
    simp [hw]
  · rfl

/-- The square matrices with no entry that lowers a rank of the slots. -/
def upperMonoid {T : Type*} [Fintype T] [DecidableEq T] (rk : T → ℕ) :
    Submonoid (Matrix T T R) where
  carrier := {A | ∀ i j, rk j < rk i → A i j = 0}
  one_mem' i j h := Matrix.one_apply_ne fun e => by rw [e] at h; exact lt_irrefl _ h
  mul_mem' {A B} hA hB i j h := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (rk k) (rk i) with hk | hk
    · rw [hA i k hk, zero_mul]
    · rw [hB k j (lt_of_lt_of_le h hk), mul_zero]

/-- **Triangularity**: at a line whose steps and carried family lower the rank at no entry, so
does the count. -/
theorem totalMatrix_apply_eq_zero (c : Fin n) (rk : S c → ℕ)
    (hu : ∀ j, (Q.line c).up j ∈ upperMonoid rk) (hd : ∀ j, (Q.line c).down j ∈ upperMonoid rk)
    (hG : ∀ j, Q.conn c j ∈ upperMonoid rk) {x y : Equiv.Perm (Fin n)} {s t : ∀ i, S i}
    (h : rk (t c) < rk (s c)) : Q.totalMatrix (x, s) (y, t) = 0 := by
  have hsite : ∀ i (A : Matrix (S i) (S i) R), (i = c → ∀ a b, rk b < rk a →
      (Function.update (fun j => (1 : Matrix (S j) (S j) R)) i A) c a b = 0) →
      site i A s t = 0 := fun i A hA => by
    rw [site, piProd_apply]
    refine prod_eq_zero (mem_univ c) ?_
    rcases eq_or_ne i c with rfl | hic
    · exact hA rfl _ _ h
    · rw [Function.update_of_ne hic.symm]
      exact Matrix.one_apply_ne fun e => by rw [e] at h; exact lt_irrefl _ h
  have hdiag : ∑ i, site i (Q.conn i (x i)) s t = 0 := sum_eq_zero fun i _ => hsite i _ (by
    rintro rfl a b hab
    rw [Function.update_self]
    exact hG _ a b hab)
  rw [totalMatrix_apply, hdiag, ite_self, add_zero]
  refine sum_eq_zero fun r _ => ?_
  split_ifs
  · refine prod_eq_zero (mem_univ c) ?_
    rw [LineTransport.factor, Matrix.smul_apply, (Q.line c).path_mem _ hu hd _ _ _ _ h, smul_zero]
  · rfl

end LineSystem

end Grid
