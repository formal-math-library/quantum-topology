/-
Finite type, longest words, the weight form and the sum of the positive roots in the two
parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Other.Proofs.QuantumGroup.WeylGroup

/-!
# The combinatorics of a Cartan datum in the two parts of the library

For a Cartan datum of finite type the notions that enter the quantum invariant of a simple Lie
algebra agree in the two parts of the library: finite type, the words of the longest element, the order of
the weight lattice modulo the root lattice, the invariant form and the sum of the positive roots.

## Main statements

* `QuantumGroup.CartanDatum.isFiniteType_toOther`, `QuantumGroup.CartanDatum.isLongestWord_toOther`
* `QuantumGroup.CartanDatum.natCast_connectionIndex_toOther`: `|X / Y| = det a`.
* `QuantumGroup.CartanDatum.weightDenominator_mul_eq_index`: the denominator `L` of the form
  divides `D`.
* `QuantumGroup.CartanDatum.weightExponent_mul_index_div`: `(D / L) * L (x, y) = D (x, y)`.
* `QuantumGroup.CartanDatum.twoRho_toOther`
-/

noncomputable section

open Matrix

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The simple coroot of the root lattice is the one of the other part of the library. -/
theorem coroot_rootLattice_toOther (i : I) (μ : I →₀ ℤ) :
    C.toOther.rootLattice.coroot i μ = C.simpleCoroot i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j n =>
    simp [Canon.CartanDatum.rootLattice, simpleCoroot, Finsupp.linearCombination_single]

/-- The simple reflections of the root lattice agree. -/
theorem simpleReflection_toOther_apply (i : I) (μ : I →₀ ℤ) :
    C.toOther.simpleReflection i μ = C.rootLatticeReflection i μ := by
  rw [Canon.CartanDatum.simpleReflection, Canon.RootDatum.reflection_apply,
    rootLatticeReflection_apply, coroot_rootLattice_toOther]
  simp [Canon.CartanDatum.rootLattice]

/-- The actions of a word on the root lattice agree. -/
theorem wordProd_toOther_apply (w : List I) (μ : I →₀ ℤ) :
    C.toOther.wordProd w μ = C.wordProd w μ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Canon.CartanDatum.wordProd_cons, LinearEquiv.mul_apply, simpleReflection_toOther_apply,
      ih, wordProd_cons, AddMonoidHom.comp_apply]

/-- Two words have the same action in one library when they have it in the other. -/
theorem wordProd_toOther_eq_iff (v w : List I) :
    C.toOther.wordProd v = C.toOther.wordProd w ↔ C.wordProd v = C.wordProd w := by
  rw [LinearEquiv.ext_iff, DFunLike.ext_iff]
  simp only [wordProd_toOther_apply]

/-- A word of the longest element in this library is one in the other. -/
theorem isLongestWord_toOther {w : List I} (hw : C.IsLongestWord w) :
    C.toOther.IsLongestWord w := by
  refine ⟨fun v hv => hw.1 v ((C.wordProd_toOther_eq_iff v w).1 hv), fun i => ?_⟩
  rw [wordProd_toOther_apply]
  exact IsLongestWord.wordProd_single_nonpos C hw i

variable [Fintype I]

/-- The form on the root lattice agrees with the square length. -/
theorem form_toOther_self (x : I →₀ ℤ) : C.toOther.form x x = C.rootNorm x := by
  classical
  rw [rootNorm_eq_sum, Canon.CartanDatum.form, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Canon.CartanDatum.dot,
    Finset.mul_sum, mul_comm, mul_left_comm]

/-- Finite type agrees in the two parts of the library. -/
theorem isFiniteType_toOther (hC : C.IsFiniteType) : C.toOther.IsFiniteType :=
  ⟨inferInstance, fun x hx => by
    rw [form_toOther_self]
    exact hC _ fun h => hx (DFunLike.coe_injective h)⟩

variable [hdec : DecidableEq I]

/-- The order of the weight lattice modulo the root lattice is the determinant of the Cartan
matrix. -/
theorem natCast_connectionIndex_toOther (hC : C.IsFiniteType) :
    (C.toOther.connectionIndex : ℤ) = C.index := by
  classical
  rw [(C.isFiniteType_toOther hC).connectionIndex_eq_natAbs_det]
  convert Int.natAbs_of_nonneg (C.index_pos hC).le using 3
  rw [index]
  congr 1

/-- The matrix of the form in the other part of the library, divided by the symmetrisers. -/
theorem dotMatrix_toOther :
    C.toOther.dotMatrix =
      Matrix.diagonal (fun i => (C.d i : ℚ)) * C.cartan.map (Int.castRingHom ℚ) := by
  ext i j
  simp [Canon.CartanDatum.dotMatrix, Canon.CartanDatum.dot, Matrix.diagonal_mul]

/-- The forms on the weight lattice agree: `D (x, y)` is the integer `scaledWeightForm x y`. -/
theorem index_mul_weightForm_toOther (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1)
    (x y : I → ℤ) :
    (C.index : ℚ) * C.toOther.weightForm x y = C.scaledWeightForm x y := by
  obtain ⟨i₀, hi₀⟩ := hd
  obtain rfl : hdec = Classical.decEq I := Subsingleton.elim _ _
  let := Classical.decEq I
  have hg : C.toOther.symmetriserGcd = 1 := Canon.CartanDatum.symmetriserGcd_eq_one i₀ hi₀
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (C.isFiniteType_toOther hC).isUnit_dotMatrix
  set q : I → ℚ := fun i => (C.d i : ℚ) * y i
  set A : Matrix I I ℚ := C.cartan.map (Int.castRingHom ℚ)
  set B : Matrix I I ℚ := C.cartan.adjugate.map (Int.castRingHom ℚ)
  have hAB : A * B = (C.index : ℚ) • 1 := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    ext i j
    rcases eq_or_ne i j with rfl | h <;>
      simp [index, ← Matrix.diagonal_intCast, *]
  have hsolve : C.toOther.dotMatrix *ᵥ (B *ᵥ fun i => (y i : ℚ)) = (C.index : ℚ) • q := by
    rw [dotMatrix_toOther, ← Matrix.mulVec_mulVec _ _ A, Matrix.mulVec_mulVec _ A, hAB,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
    congr 1
    funext i
    simp [q, Matrix.mulVec_diagonal]
  have hinv : (C.index : ℚ) • (C.toOther.dotMatrix⁻¹ *ᵥ q) = B *ᵥ fun i => (y i : ℚ) := by
    rw [← Matrix.mulVec_smul, ← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [Canon.CartanDatum.weightForm, hg, Nat.cast_one, div_one, ← smul_eq_mul,
    ← dotProduct_smul]
  simp only [toOther_d]
  rw [show (fun i => ((C.d i : ℚ) * y i)) = q from rfl]
  convert congrArg (fun v => (fun i => ((C.d i : ℚ) * x i)) ⬝ᵥ v) hinv using 1
  rw [scaledWeightForm_eq_sum]
  simp [dotProduct, Matrix.mulVec, B, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- The denominator of the form divides the determinant of the Cartan matrix. -/
theorem weightDenominator_mul_eq_index (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1) :
    (C.toOther.weightDenominator : ℤ) * (C.index / C.toOther.weightDenominator) = C.index := by
  refine Int.mul_ediv_cancel' ?_
  set L := C.toOther.weightDenominator
  have hL : 0 < L := Canon.CartanDatum.weightDenominator_pos
  have hmem := Nat.sInf_mem (Canon.CartanDatum.exists_mul_weightForm_eq C.toOther)
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = C.index := ⟨_, C.natCast_connectionIndex_toOther hC⟩
  rw [← hD, Int.natCast_dvd_natCast]
  refine Nat.dvd_of_mod_eq_zero (by_contra fun hne => ?_)
  have hlt : D % L < L := Nat.mod_lt _ hL
  refine (Nat.notMem_of_lt_sInf (m := D % L) hlt) ⟨Nat.pos_of_ne_zero hne, fun μ ν => ?_⟩
  obtain ⟨n, hn⟩ := hmem.2 μ ν
  refine ⟨C.scaledWeightForm μ ν - (D / L : ℕ) * n, ?_⟩
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← C.index_mul_weightForm_toOther hC hd μ ν,
    ← hD, Int.cast_natCast, ← show (L : ℚ) * _ = n from hn, ← mul_assoc, ← sub_mul]
  congr 1
  rw [eq_sub_iff_add_eq', ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj, Nat.div_add_mod']

/-- The exponent of the other part of the library, scaled by `D / L`, is the integer `D (x, y)`. -/
theorem weightExponent_mul_index_div (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1)
    (x y : I → ℤ) :
    (C.index / C.toOther.weightDenominator) *
      ((C.toOther.symmetriserGcd : ℤ) * C.toOther.weightExponent x y) =
        C.scaledWeightForm x y := by
  obtain ⟨i₀, hi₀⟩ := id hd
  rw [Canon.CartanDatum.symmetriserGcd_eq_one i₀ (D := C.toOther) hi₀, Nat.cast_one, one_mul]
  have h := congrArg (Int.cast : ℤ → ℚ) (C.weightDenominator_mul_eq_index hC hd)
  push_cast at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [Canon.CartanDatum.weightExponent_cast, ← C.index_mul_weightForm_toOther hC hd, ← h]
  ring

omit [DecidableEq I] in
/-- The sums of the positive roots agree. -/
theorem twoRho_toOther (hC : C.IsFiniteType) : C.toOther.twoRho = C.twoRho := by
  classical
  refine DFunLike.coe_injective (hC.toWeight_injective (funext fun i => ?_))
  rw [hC.toWeight_twoRho_apply, toWeight_apply, ← simpleCoroot_eq_sum,
    ← coroot_rootLattice_toOther]
  exact (C.isFiniteType_toOther hC).coroot_twoRho i

end CartanDatum

end QuantumGroup
