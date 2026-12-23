import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.Cluster.FiniteType.CartanBridge
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Tests of Cartan counterparts, Cartan matrices of finite type and Cartan–Killing types
-/

namespace Matrix.CartanCounterpartTest

open QuantumGroup

/-- The counterparts of the exchange matrices of types `A₂`, `C₂` and `G₂`. -/
theorem cartanCounterpart_rank_two :
    cartanCounterpart !![(0 : ℤ), 1; -1, 0] = CartanMatrix.A 2 ∧
      cartanCounterpart !![(0 : ℤ), 1; -2, 0] = CartanMatrix.C 2 ∧
      cartanCounterpart !![(0 : ℤ), 3; -1, 0] = CartanMatrix.G₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Two orientations of the diagram of `A₃`, and the negative of an exchange matrix, have one
counterpart. -/
theorem cartanCounterpart_orientations :
    cartanCounterpart !![(0 : ℤ), 1, 0; -1, 0, 1; 0, -1, 0] = CartanMatrix.A 3 ∧
      cartanCounterpart !![(0 : ℤ), 1, 0; -1, 0, -1; 0, 1, 0] = CartanMatrix.A 3 ∧
      ∀ (I : Type) [DecidableEq I] (B : Matrix I I ℤ),
        cartanCounterpart (-B) = cartanCounterpart B := by
  refine ⟨by decide, by decide, fun I _ B => ?_⟩
  ext i j
  simp [cartanCounterpart]

/-- The diagonal is `2` whatever the diagonal of `B` is. -/
theorem cartanCounterpart_diagonal : cartanCounterpart !![(5 : ℤ)] = !![2] := by decide

/-- The matrix of type `A₁` is of finite type. -/
theorem isFiniteTypeCartan_A_one : (CartanMatrix.A 1).IsFiniteTypeCartan := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- The matrices of types `A₃`, `B₃`, `C₃` and `G₂` are of finite type. -/
theorem isFiniteTypeCartan_examples :
    (CartanMatrix.A 3).IsFiniteTypeCartan ∧ (CartanMatrix.B 3).IsFiniteTypeCartan ∧
      (CartanMatrix.C 3).IsFiniteTypeCartan ∧ CartanMatrix.G₂.IsFiniteTypeCartan := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩ <;>
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- The rank two criterion: the matrix `[[2, -b], [-c, 2]]` with `b, c` positive, or both zero, is
of finite type exactly when `b * c ≤ 3`. -/
theorem isFiniteTypeCartan_rank_two (b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b = 0 ↔ c = 0) :
    (!![2, -b; -c, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsFiniteTypeCartan ↔ b * c ≤ 3 := by
  constructor
  · rintro ⟨-, hdet⟩
    have h' := hdet Finset.univ
    let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 := Equiv.subtypeUnivEquiv Finset.mem_univ
    change 0 < ((!![2, -b; -c, 2] : Matrix (Fin 2) (Fin 2) ℤ).submatrix e e).det at h'
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fin_two] at h'
    simp at h'
    linarith
  · intro hbc
    have hb3 : b ≤ 3 := by
      rcases hc.eq_or_lt with hc0 | hc0
      · rw [h.2 hc0.symm]
        norm_num
      · nlinarith
    have hc3 : c ≤ 3 := by
      rcases hb.eq_or_lt with hb0 | hb0
      · rw [h.1 hb0.symm]
        norm_num
      · nlinarith
    interval_cases b <;> interval_cases c <;>
      first
      | (exfalso; omega)
      | (refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          first
          | decide
          | (intro i j; fin_cases i <;> fin_cases j <;> decide))

/-- The affine matrices of rank two are not of finite type. -/
theorem not_isFiniteTypeCartan_affine :
    ¬ (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsFiniteTypeCartan ∧
      ¬ (!![2, -4; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsFiniteTypeCartan :=
  ⟨fun h => absurd ((isFiniteTypeCartan_rank_two 2 2 (by decide) (by decide) (by decide)).1 h)
      (by decide),
    fun h => absurd ((isFiniteTypeCartan_rank_two 4 1 (by decide) (by decide) (by decide)).1 h)
      (by decide)⟩

/-- The matrix of the affine triangle: all proper principal minors are positive, the determinant
is zero. -/
theorem not_isFiniteTypeCartan_triangle :
    ¬ (!![2, -1, -1; -1, 2, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).IsFiniteTypeCartan := by
  rintro ⟨-, h⟩
  exact absurd (h Finset.univ) (by decide)

/-- A positive determinant does not suffice: two hyperbolic blocks have determinant `25`, and a
principal minor equal to `-5`. -/
theorem det_pos_not_sufficient :
    (!![2, -3, 0, 0; -3, 2, 0, 0; 0, 0, 2, -3; 0, 0, -3, 2] :
        Matrix (Fin 4) (Fin 4) ℤ).det = 25 ∧
      ¬ (!![2, -3, 0, 0; -3, 2, 0, 0; 0, 0, 2, -3; 0, 0, -3, 2] :
        Matrix (Fin 4) (Fin 4) ℤ).IsFiniteTypeCartan := by
  refine ⟨by decide, ?_⟩
  rintro ⟨-, h⟩
  exact absurd (h {0, 1}) (by decide)

/-- Matrices with positive principal minors that are not generalized Cartan matrices: a zero
without the opposite zero, a positive entry off the diagonal, and a diagonal entry other than
`2`. -/
theorem not_isFiniteTypeCartan_not_generalizedCartan :
    ¬ (!![2, -1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsFiniteTypeCartan ∧
      ¬ (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsFiniteTypeCartan ∧
      ¬ (!![(3 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).IsFiniteTypeCartan :=
  ⟨fun h => absurd ((h.1.eq_zero_iff 1 0).1 (by decide)) (by decide),
    fun h => absurd (h.1.nonpos 0 1 (by decide)) (by decide),
    fun h => absurd (h.1.diag 0) (by decide)⟩

/-- The empty matrix is of finite type. -/
theorem isFiniteTypeCartan_empty (A : Matrix (Fin 0) (Fin 0) ℤ) : A.IsFiniteTypeCartan :=
  ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun s => by
    rw [Matrix.det_isEmpty]
    exact one_pos⟩

/-- For a symmetrizable matrix, given with symmetrizers, the principal minors are all positive
exactly when the symmetrized form is positive definite on the root lattice: the Cartan matrices
of finite type are those of the Cartan data of finite type. -/
theorem isFiniteTypeCartan_iff_isFiniteType {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) : C.cartan.IsFiniteTypeCartan ↔ C.IsFiniteType := by
  constructor
  · rintro ⟨-, hA⟩ β hβ
    have hd : ∀ i, (0 : ℤ) < (C.d i : ℤ) := fun i => by exact_mod_cast C.d_pos i
    have h := Cluster.sum_mul_pos_of_posDef
      (Cluster.posDef_diagonal_mul_of_minors_pos hd C.symm hA) hβ
    refine h.trans_eq ?_
    rw [CartanDatum.rootNorm_eq_dotProduct]
    simp only [dotProduct, mulVec, of_apply, CartanDatum.pairing, diagonal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro hC
    refine ⟨⟨C.cartan_diag, C.cartan_nonpos, fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩, fun s => ?_⟩
    · have := C.symm i j
      rw [h, mul_zero, eq_comm, mul_eq_zero] at this
      exact this.resolve_left (by exact_mod_cast (C.d_pos j).ne')
    · have := C.symm i j
      rw [h, mul_zero, mul_eq_zero] at this
      exact this.resolve_left (by exact_mod_cast (C.d_pos i).ne')
    · let D : CartanDatum {i // i ∈ s} :=
        { cartan := C.cartan.submatrix (fun i => (i : I)) (fun i => (i : I))
          d := fun i => C.d i
          cartan_diag := fun i => C.cartan_diag i
          cartan_nonpos := fun i j h => C.cartan_nonpos i j fun he => h (Subtype.ext he)
          d_pos := fun i => C.d_pos i
          symm := fun i j => C.symm i j }
      have hD : D.IsFiniteType := by
        intro β hβ
        let γ : I → ℤ := fun i => if h : i ∈ s then β ⟨i, h⟩ else 0
        have hγ : γ ≠ 0 := fun h0 => hβ (funext fun i => by simpa [γ, i.2] using congrFun h0 i)
        refine (hC γ hγ).trans_eq ?_
        rw [CartanDatum.rootNorm_eq_dotProduct, CartanDatum.rootNorm_eq_dotProduct]
        simp only [dotProduct, mulVec, of_apply, CartanDatum.pairing, Finset.mul_sum]
        have hout : ∀ f : I → ℤ, (∀ i ∉ s, f i = 0) → ∑ i, f i = ∑ i : s, f i := fun f hf => by
          rw [Finset.sum_coe_sort s f]
          exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hf i hi).symm
        rw [hout _ fun i hi => Finset.sum_eq_zero fun j _ => by simp [γ, hi]]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hout _ fun j hj => by simp [γ, hj]]
        exact Finset.sum_congr rfl fun j _ => by simp [γ, D, i.2, j.2]
      exact hD.det_cartan_pos

/-- Having the same Cartan–Killing type is an equivalence relation. -/
theorem sameCartanKillingType_equivalence {I J K : Type*} (A : Matrix I I ℤ)
    (A' : Matrix J J ℤ) (A'' : Matrix K K ℤ) :
    A.SameCartanKillingType A ∧
      (A.SameCartanKillingType A' → A'.SameCartanKillingType A) ∧
      (A.SameCartanKillingType A' → A'.SameCartanKillingType A'' →
        A.SameCartanKillingType A'') := by
  refine ⟨⟨Equiv.refl I, by simp⟩, ?_, ?_⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.symm, by ext; simp⟩
  · rintro ⟨e, rfl⟩ ⟨f, rfl⟩
    exact ⟨e.trans f, by ext; simp⟩

/-- `D₃` is of type `A₃`, and `B₂` of type `C₂`. -/
theorem sameCartanKillingType_coincidences :
    (CartanMatrix.D 3).SameCartanKillingType (CartanMatrix.A 3) ∧
      (CartanMatrix.B 2).SameCartanKillingType (CartanMatrix.C 2) :=
  ⟨⟨_, CartanMatrix.D_three'⟩, ⟨Equiv.swap 0 1, by decide⟩⟩

/-- `B₃` is not of type `C₃`, and `A₃` is not of the type `A₂ × A₁`. -/
theorem not_sameCartanKillingType :
    ¬ (CartanMatrix.B 3).SameCartanKillingType (CartanMatrix.C 3) ∧
      ¬ (CartanMatrix.A 3).SameCartanKillingType
        (!![2, -1, 0; -1, 2, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℤ) := by
  unfold SameCartanKillingType
  refine ⟨?_, ?_⟩ <;> decide

end Matrix.CartanCounterpartTest
