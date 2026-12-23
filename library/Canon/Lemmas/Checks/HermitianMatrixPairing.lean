/-
The linking form of a hermitian matrix over the Laurent polynomials.
-/
import Canon.Alexander.HermitianLinkingForm
import Canon.Lemmas.Alexander.CyclicPairing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The linking form of a hermitian matrix

Let `M` be a hermitian matrix over `Λ = ℤ[T;T⁻¹]` with nonzero determinant. Then
`(v, w) ↦ vᵀ M(T⁻¹)⁻¹ w̄` is a hermitian and nonsingular pairing of the module `Λⁿ ⧸ M Λⁿ` with
values in `Q ⧸ Λ`. This is how Friedl and Powell (*A calculation of Blanchfield pairings of
3-manifolds and knots*, Section 1.3) prove that the Blanchfield pairing of a knot is hermitian and
nonsingular.

* `Checks.HermitianMatrix.exists_isHermitianLinkingForm`: this statement, for
  `Alexander.IsHermitianLinkingForm`.
-/

open scoped LaurentPolynomial
open LaurentPolynomial Matrix Alexander
open Alexander.CyclicPairing (Λ Q ι)

noncomputable section

namespace Checks.HermitianMatrix

/-- The conjugation of `Q` extends the involution of `Λ`. -/
theorem conjugation_algebraMap (r : Λ) : conjugation (ι r) = ι (invert r) := by
  simp [conjugation]

/-- Conjugating twice changes nothing. -/
theorem conjugation_conjugation (q : Q) : conjugation (conjugation q) = q := by
  have h : conjugation.comp conjugation = RingHom.id Q := IsLocalization.ringHom_ext
    (nonZeroDivisors Λ) <| RingHom.ext fun r => by
      simp [conjugation_algebraMap, LaurentPolynomial.involutive_invert r]
  exact RingHom.congr_fun h q

/-- A Laurent polynomial is zero in `Q ⧸ Λ`. -/
theorem mk_eq_zero_iff {q : Q} :
    (Submodule.Quotient.mk q : BlanchfieldTarget) = 0 ↔ ∃ r : Λ, ι r = q := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one]

variable {n : Type*} [Fintype n]

/-- The standard sesquilinear form `∑ i, u i * w̄ i` over the field of fractions. -/
def sesq (u w : n → Q) : Q := u ⬝ᵥ (conjugation ∘ w)

/-- The standard form is hermitian. -/
theorem conjugation_sesq (u w : n → Q) : conjugation (sesq u w) = sesq w u := by
  simp [sesq, dotProduct, map_sum, conjugation_conjugation, mul_comm]

variable {M : Matrix n n Λ}

/-- A hermitian matrix is selfadjoint for the standard form. -/
theorem sesq_mulVec (hM : M.map invert = Mᵀ) (u w : n → Q) :
    sesq (M.map ι *ᵥ u) w = sesq u (M.map ι *ᵥ w) := by
  have h (i j) : ι (M i j) = conjugation (ι (M j i)) := by
    rw [conjugation_algebraMap, ← show invert (M j i) = M i j from congrFun₂ hM j i]
  simp only [sesq, dotProduct, mulVec, Function.comp_apply, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

/-- The standard form of two vectors over `Λ` is in `Λ`. -/
theorem mk_sesq (v w : n → Λ) :
    (Submodule.Quotient.mk (sesq (ι ∘ v) (ι ∘ w)) : BlanchfieldTarget) = 0 :=
  mk_eq_zero_iff.2 ⟨∑ i, v i * invert (w i), by
    simp [sesq, dotProduct, conjugation_algebraMap]⟩

/-- The image of a vector under the matrix, over the field of fractions. -/
theorem comp_mulVec (M : Matrix n n Λ) (x : n → Λ) :
    ι ∘ (M *ᵥ x) = M.map ι *ᵥ (ι ∘ x) :=
  funext fun i => RingHom.map_mulVec ι M x i

variable [DecidableEq n]

/-- The solution over `Q` of the equation `M u = v`. -/
def solve (M : Matrix n n Λ) (v : n → Λ) : n → Q := (M.map ι)⁻¹ *ᵥ (ι ∘ v)

/-- Over the field of fractions a matrix with nonzero determinant is invertible. -/
theorem isUnit_det (hd : M.det ≠ 0) : IsUnit (M.map ι).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2 hd

/-- The solution solves the equation. -/
theorem mulVec_solve (hd : M.det ≠ 0) (v : n → Λ) : M.map ι *ᵥ solve M v = ι ∘ v := by
  rw [solve, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det hd), one_mulVec]

/-- A solution of the equation is the solution. -/
theorem solve_eq (hd : M.det ≠ 0) {u : n → Q} {v : n → Λ} (h : M.map ι *ᵥ u = ι ∘ v) :
    solve M v = u := by
  rw [solve, ← h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det hd), one_mulVec]

/-- The value `vᵀ (Mᵀ)⁻¹ w̄` of the pairing of two vectors, in `Q ⧸ Λ`. -/
def value (M : Matrix n n Λ) (v w : n → Λ) : BlanchfieldTarget :=
  Submodule.Quotient.mk (sesq (solve M v) (ι ∘ w))

/-- The value is additive in the first vector. -/
theorem value_add (v v' w : n → Λ) : value M (v + v') w = value M v w + value M v' w := by
  rw [value, value, value, ← Submodule.Quotient.mk_add, sesq, sesq, sesq, ← add_dotProduct, solve,
    solve, solve, ← mulVec_add]
  congr 4
  exact funext fun i => map_add ι _ _

/-- The value is linear in the first vector. -/
theorem value_smul (r : Λ) (v w : n → Λ) : value M (r • v) w = r • value M v w := by
  have h : ι ∘ (r • v) = ι r • (ι ∘ v) := funext fun i => map_mul ι r (v i)
  rw [value, value, ← Submodule.Quotient.mk_smul, solve, h, mulVec_smul, sesq, smul_dotProduct,
    smul_eq_mul, ← Algebra.smul_def]
  rfl

/-- The value is additive in the second vector. -/
theorem value_add_right (v w w' : n → Λ) : value M v (w + w') = value M v w + value M v w' := by
  rw [value, value, value, ← Submodule.Quotient.mk_add, sesq, sesq, sesq, ← dotProduct_add]
  congr 2
  exact funext fun i => by simp

/-- The value on an image under `M` is zero. -/
theorem value_mulVec (hd : M.det ≠ 0) (x w : n → Λ) : value M (M *ᵥ x) w = 0 := by
  rw [value, solve_eq hd (comp_mulVec M x).symm]
  exact mk_sesq x w

/-- The value against an image under `M` is zero. -/
theorem value_mulVec_right (hM : M.map invert = Mᵀ) (hd : M.det ≠ 0) (v y : n → Λ) :
    value M v (M *ᵥ y) = 0 := by
  rw [value, comp_mulVec, ← sesq_mulVec hM, mulVec_solve hd]
  exact mk_sesq v y

/-- The pairing `(v, w) ↦ vᵀ (Mᵀ)⁻¹ w̄` on the cokernel of `M`. -/
def pairing (M : Matrix n n Λ) (hd : M.det ≠ 0) :
    ((n → Λ) ⧸ LinearMap.range M.mulVecLin) →ₗ[Λ]
      ((n → Λ) ⧸ LinearMap.range M.mulVecLin) → BlanchfieldTarget :=
  Submodule.liftQ _
    { toFun v b := value M v b.out
      map_add' v v' := funext fun b => value_add v v' b.out
      map_smul' r v := funext fun b => value_smul r v b.out }
    (by
      rintro _ ⟨x, rfl⟩
      exact funext fun b => value_mulVec hd x b.out)

/-- The pairing on classes of vectors. -/
theorem pairing_mk (hM : M.map invert = Mᵀ) (hd : M.det ≠ 0) (v w : n → Λ) :
    pairing M hd (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = value M v w := by
  change value M v (Submodule.Quotient.mk w : (n → Λ) ⧸ LinearMap.range M.mulVecLin).out = _
  obtain ⟨y, hy⟩ := (Submodule.Quotient.eq (LinearMap.range M.mulVecLin)).1
    (Submodule.Quotient.mk_out (Submodule.Quotient.mk w : (n → Λ) ⧸ LinearMap.range M.mulVecLin))
  rw [← sub_add_cancel (Quotient.out _) w, value_add_right, ← hy, mulVecLin_apply,
    value_mulVec_right hM hd, zero_add]

/-- For a hermitian matrix `M` over `Λ` with nonzero determinant there is a hermitian linking form
on `Λⁿ ⧸ M Λⁿ` whose value on the classes of `v` and `w` is `vᵀ M(T⁻¹)⁻¹ w̄`. -/
theorem exists_isHermitianLinkingForm (M : Matrix n n Λ) (hM : M.map invert = Mᵀ)
    (hd : M.det ≠ 0) :
    ∃ β : ((n → Λ) ⧸ LinearMap.range M.mulVecLin) →ₗ[Λ]
        ((n → Λ) ⧸ LinearMap.range M.mulVecLin) → BlanchfieldTarget,
      IsHermitianLinkingForm β ∧ ∀ v w : n → Λ,
        β (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = Submodule.Quotient.mk
          ((ι ∘ v) ⬝ᵥ (((M.map invert).map ι)⁻¹ *ᵥ (ι ∘ invert ∘ w))) := by
  have hs (i : n) (u : n → Q) : sesq u (ι ∘ Pi.single i 1) = u i := by
    have : conjugation ∘ ι ∘ Pi.single i (1 : Λ) = Pi.single i 1 := funext fun j => by
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    rw [sesq, this, dotProduct_single, mul_one]
  refine ⟨pairing M hd, ⟨fun a b q h => ?_, ?_, fun f => ?_⟩, fun v w => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [pairing_mk hM, value, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff] at h
    obtain ⟨r, hr⟩ := h
    rw [pairing_mk hM, value, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff]
    refine ⟨invert r, ?_⟩
    rw [← conjugation_algebraMap, hr, map_sub, conjugation_sesq, ← mulVec_solve hd w,
      sesq_mulVec hM, mulVec_solve hd]
  · refine (injective_iff_map_eq_zero _).2 fun a h => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have h' (i : n) : ∃ r : Λ, ι r = solve M v i := by
      have := congrFun h (Submodule.Quotient.mk (Pi.single i 1))
      rwa [pairing_mk hM, value, hs, Pi.zero_apply, mk_eq_zero_iff] at this
    choose r hr using h'
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨r, ?_⟩
    refine (IsFractionRing.injective Λ Q).comp_left ?_
    change ι ∘ (M *ᵥ r) = ι ∘ v
    rw [comp_mulVec, ← mulVec_solve hd v]
    exact congrArg _ (funext hr)
  · choose q hq using fun i => Submodule.Quotient.mk_surjective _
      (f (Submodule.Quotient.mk (Pi.single i 1)))
    have hf (w : n → Λ) : f (Submodule.Quotient.mk w) = Submodule.Quotient.mk (sesq q (ι ∘ w)) := by
      have hw : w = ∑ i, w i • Pi.single i (1 : Λ) := by
        simpa [← Pi.single_smul'] using (Finset.univ_sum_single w).symm
      conv_lhs => rw [hw, ← Submodule.mkQ_apply, map_sum, map_sum]
      rw [sesq, dotProduct, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smulₛₗ, Submodule.mkQ_apply, ← hq i, ← Submodule.Quotient.mk_smul,
        Submodule.mkQ_apply, Function.comp_apply, Function.comp_apply, conjugation_algebraMap,
        mul_comm, ← Algebra.smul_def]
      rfl
    have h' (j : n) : ∃ r : Λ, ι r = (M.map ι *ᵥ q) j := by
      have h := hf (M *ᵥ Pi.single j 1)
      have h0 : Submodule.Quotient.mk (p := LinearMap.range M.mulVecLin) (M *ᵥ Pi.single j 1) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single j 1, rfl⟩
      rw [comp_mulVec, ← sesq_mulVec hM, hs, h0, map_zero] at h
      exact mk_eq_zero_iff.1 h.symm
    choose v hv using h'
    refine ⟨Submodule.Quotient.mk v, funext fun b => ?_⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [pairing_mk hM, value, solve_eq hd (funext fun j => (hv j).symm), hf]
  · rw [pairing_mk hM, value, hM, transpose_map, ← transpose_nonsing_inv, dotProduct_mulVec,
      vecMul_transpose]
    exact congrArg _ (congrArg _ (funext fun i => conjugation_algebraMap (w i)))

end Checks.HermitianMatrix
