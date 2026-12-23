/-
Lemmas only: the operators of a list of pairs as constant matrices in characteristic two.
-/
import Canon.Lemmas.Dowlin.PairFactorisation
import Canon.Lemmas.FloerApplications.KhovanovRank.LineSquare
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Pairs as constant matrices

In characteristic two the extension of a scalar by pairs `(f i, g i)` is multiplication by
`L + ∑ i, f i • X i + g i • Y i`, for constant square-zero matrices `X i`, `Y i` such that `X i`,
`Y i` anticommute to one and all other products commute
(`FarFloer.KhovanovRank.PairSystem.total`).  The combinations of these matrices square to the
quadratic form `∑ i, a i * b i` and anticommute to its bilinear form.

## Main declarations

* `FarFloer.KhovanovRank.PairSystem`, `FarFloer.KhovanovRank.PairSystem.element`.
* `FarFloer.KhovanovRank.PairSystem.extend`, `FarFloer.KhovanovRank.PairSystem.total_extend`.
-/

open Finset Matrix
open scoped Kronecker

namespace FarFloer.KhovanovRank

variable {K : Type*} [CommRing K] {R : Type*} [CommRing R] [Algebra K R] {ι B : Type*} [Fintype ι]
  [Fintype B] [DecidableEq B]

/-- The matrices of a family of pairs. -/
structure PairSystem (ι B K : Type*) [CommRing K] [Fintype B] [DecidableEq B] where
  /-- The matrix of the first scalar of a pair. -/
  X : ι → Matrix B B K
  /-- The matrix of the second scalar of a pair. -/
  Y : ι → Matrix B B K
  X_sq : ∀ i, X i * X i = 0
  Y_sq : ∀ i, Y i * Y i = 0
  anti : ∀ i, X i * Y i + Y i * X i = 1
  comm_X : ∀ i j, X i * X j = X j * X i
  comm_Y : ∀ i j, Y i * Y j = Y j * Y i
  comm : ∀ i j, i ≠ j → X i * Y j = Y j * X i

namespace PairSystem

/-- No pairs. -/
def empty [IsEmpty ι] [Unique B] : PairSystem ι B K where
  X := isEmptyElim
  Y := isEmptyElim
  X_sq := isEmptyElim
  Y_sq := isEmptyElim
  anti := isEmptyElim
  comm_X := isEmptyElim
  comm_Y := isEmptyElim
  comm := isEmptyElim

/-- One more pair. -/
def extend (S : PairSystem ι B K) : PairSystem (Option ι) (Bool × B) K where
  X o := o.elim (single true false (1 : K) ⊗ₖ (1 : Matrix B B K))
    fun i => (1 : Matrix Bool Bool K) ⊗ₖ S.X i
  Y o := o.elim (single false true (1 : K) ⊗ₖ (1 : Matrix B B K))
    fun i => (1 : Matrix Bool Bool K) ⊗ₖ S.Y i
  X_sq := by rintro (_ | i) <;> simp [← mul_kronecker_mul, S.X_sq]
  Y_sq := by rintro (_ | i) <;> simp [← mul_kronecker_mul, S.Y_sq]
  anti := by
    rintro (_ | i)
    · simp only [Option.elim_none, ← mul_kronecker_mul, mul_one, ← add_kronecker,
        single_mul_single_same]
      rw [show single true true (1 : K) + single false false (1 : K) = (1 : Matrix Bool Bool K) by
        ext a b; cases a <;> cases b <;> simp, one_kronecker_one]
    · simp [← mul_kronecker_mul, ← kronecker_add, S.anti]
  comm_X := by rintro (_ | i) (_ | j) <;> simp [← mul_kronecker_mul, S.comm_X]
  comm_Y := by rintro (_ | i) (_ | j) <;> simp [← mul_kronecker_mul, S.comm_Y]
  comm := by
    rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · simp [← mul_kronecker_mul]
    · simp [← mul_kronecker_mul]
    · simp [← mul_kronecker_mul, S.comm i j fun e => h (congrArg some e)]

/-- A combination of the matrices. -/
def element (S : PairSystem ι B K) (a b : ι → K) : Matrix B B K :=
  ∑ i, (a i • S.X i + b i • S.Y i)

/-- The same matrices over an algebra. -/
def map (S : PairSystem ι B K) (R : Type*) [CommRing R] [Algebra K R] : PairSystem ι B R where
  X i := (algebraMap K R).mapMatrix (S.X i)
  Y i := (algebraMap K R).mapMatrix (S.Y i)
  X_sq i := by rw [← map_mul, S.X_sq, map_zero]
  Y_sq i := by rw [← map_mul, S.Y_sq, map_zero]
  anti i := by rw [← map_mul, ← map_mul, ← map_add, S.anti, map_one]
  comm_X i j := by rw [← map_mul, S.comm_X, map_mul]
  comm_Y i j := by rw [← map_mul, S.comm_Y, map_mul]
  comm i j h := by rw [← map_mul, S.comm i j h, map_mul]

/-- A combination with constant coefficients over an algebra. -/
theorem map_element (S : PairSystem ι B K) (a b : ι → K) : (S.element a b).map (algebraMap K R) =
      (S.map R).element (fun i => algebraMap K R (a i)) fun i => algebraMap K R (b i) := by
  ext x y
  simp [element, map, Matrix.sum_apply, map_sum]
  simp [Algebra.smul_def]

/-- Combinations are linear in the coefficients. -/
theorem element_sum_mul (S : PairSystem ι B K) {E : Type*} [Fintype E] (c : E → K)
    (a b : E → ι → K) : S.element (fun i => ∑ e, c e * a e i) (fun i => ∑ e, c e * b e i) =
      ∑ e, c e • S.element (a e) (b e) := by
  simp only [element, smul_sum, smul_add, smul_smul, sum_smul]
  rw [sum_comm]
  simp [sum_add_distrib]

variable [CharP K 2] (S : PairSystem ι B K)

omit [Fintype B] [DecidableEq B] in
/-- The matrices have characteristic two. -/
theorem add_self (M : Matrix B B K) : M + M = 0 :=
  Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _

/-- Two combinations anticommute to the bilinear form. -/
theorem element_mul_add (a b a' b' : ι → K) :
    S.element a b * S.element a' b' + S.element a' b' * S.element a b =
      (∑ i, (a i * b' i + b i * a' i)) • (1 : Matrix B B K) := by
  classical
  simp only [element, sum_mul, mul_sum]
  rw [sum_comm (γ := ι), ← sum_add_distrib, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, Fintype.sum_eq_single i fun j hj => ?_]
  · simp only [add_mul, mul_add, smul_mul_smul, S.X_sq, S.Y_sq, smul_zero, zero_add, add_zero]
    rw [← S.anti i, mul_comm (a' i), mul_comm (b' i), smul_add, add_smul, add_smul]
    abel
  · simp only [add_mul, mul_add, smul_mul_smul, S.comm_X j i, S.comm_Y j i,
      S.comm j i hj, ← S.comm i j hj.symm, mul_comm (a' j), mul_comm (b' j)]
    abel_nf
    simp [add_self, two_mul]

/-- A combination squares to the quadratic form. -/
theorem element_mul_self (a b : ι → K) :
    S.element a b * S.element a b = (∑ i, a i * b i) • (1 : Matrix B B K) := by
  classical
  rw [element, Grid.sum_mul_sum_self_of_commute add_self, sum_smul]
  · refine sum_congr rfl fun i _ => ?_
    simp only [add_mul, mul_add, smul_mul_smul, S.X_sq, S.Y_sq, smul_zero, zero_add, add_zero]
    rw [← S.anti i, smul_add, mul_comm (b i), add_comm]
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    simp only [add_mul, mul_add, smul_mul_smul, S.comm_X i j, S.comm_Y i j, S.comm i j hij,
      ← S.comm j i hij.symm, mul_comm (a i), mul_comm (b i)]
    abel

variable (R) in
/-- The scalar extended by the pairs `(f i, g i)`. -/
def total (L : R) (f g : ι → R) : Matrix B B R :=
  L • 1 + (S.map R).element f g

omit [CharP K 2] in
/-- Extending by a pair adds it to the system. -/
theorem total_extend (h2 : (2 : R) = 0) {M : Type*} [AddCommGroup M] [Module R M]
    {D : M →ₗ[R] M} (e : M ≃ₗ[R] B → R) {L : R} {f g : ι → R}
    (he : ∀ v, e (D v) = S.total R L f g *ᵥ e v) (a b : R) :
    ∃ e' : (M × M) ≃ₗ[R] (Bool × B → R), ∀ v, e' (D.pairExtend a b v) =
      S.extend.total R L (fun o => o.elim a f) (fun o => o.elim b g) *ᵥ e' v := by
  refine ⟨(e.prodCongr e).trans
    { toFun := fun v p => cond p.1 (v.2 p.2) (v.1 p.2)
      map_add' := fun u v => funext fun ⟨c, s⟩ => by cases c <;> simp
      map_smul' := fun r v => funext fun ⟨c, s⟩ => by cases c <;> simp
      invFun := fun u => (fun s => u (false, s), fun s => u (true, s))
      left_inv := fun v => by simp
      right_inv := fun u => funext fun ⟨c, s⟩ => by cases c <;> rfl }, ?_⟩
  rintro ⟨x, y⟩
  funext ⟨c, s⟩
  have hy := congrFun (he y) s
  have hx := congrFun (he x) s
  have hneg : ∀ r : R, -r = r := fun r => neg_eq_iff_add_eq_zero.2 (by rw [← two_mul, h2, zero_mul])
  have hsame : ∀ (N : Matrix B B K) (v : Bool × B → R) c,
      (((1 : Matrix Bool Bool K) ⊗ₖ N).map (algebraMap K R) *ᵥ v) (c, s) =
        (N.map (algebraMap K R) *ᵥ fun t => v (c, t)) s := fun N v c => by
    cases c <;> simp [mulVec, dotProduct, Fintype.sum_prod_type]
  have hsingle : ∀ (p q c : Bool) (v : Bool × B → R),
      ((single p q (1 : K) ⊗ₖ (1 : Matrix B B K)).map (algebraMap K R) *ᵥ v) (c, s) =
        if p = c then v (q, s) else 0 := fun p q c v => by
    cases p <;> cases q <;> cases c <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, apply_ite]
  simp only [total, map, element, RingHom.mapMatrix_apply, add_mulVec, smul_mulVec, one_mulVec,
    sum_mulVec, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hx hy ⊢
  simp only [extend, Fintype.sum_option, Option.elim_none, Option.elim_some, hsame, hsingle]
  cases c <;> simp [hx, hy, sub_eq_add_neg, hneg] <;> abel

end PairSystem

end FarFloer.KhovanovRank
