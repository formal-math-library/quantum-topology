import Canon.Lemmas.ComplementaryLemmas.FieldProducts
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.StateField

/-!
# The Virasoro modes of a lattice of rank one

For a positive integer `N` the lattice `√(2N) ℤ` is even. This file chooses the fields of its
vertex operators and computes the modes of half the square of the current.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable (N : ℕ)

/-- The length `√(2N)` of a generator of the lattice. -/
def root : ℂ := (Real.sqrt (2 * N) : ℝ)

theorem root_sq : root N ^ 2 = ((2 * N : ℤ) : ℂ) := by
  rw [root, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem translationSum_vacuum : translationSum (root N) vacuum = 0 := by
  rw [vacuum, translationSum_single]
  simp

/-- The conformal vector, half the square of the first oscillator. -/
def conformal : FockSum := Finsupp.single 0 ((2⁻¹ : ℂ) • (X 0 * X 0))

theorem conformal_eq : conformal =
    (2⁻¹ : ℂ) • currentMode (root N) (-1) (Finsupp.single 0 (X 0)) := by
  have h := mode_neg ((0 : ℤ) / root N) 0 (X 0)
  rw [Nat.cast_zero, neg_zero, zero_sub] at h
  rw [currentMode_single, h, conformal, Finsupp.smul_single]

theorem currentMode_conformal (n : ℕ) : currentMode (root N) n conformal =
    if n = 1 then Finsupp.single 0 (X 0) else 0 := by
  rw [conformal, currentMode_single, Int.cast_zero, zero_div]
  have h := mode_conformalVector n
  rw [conformalVector] at h
  rw [h]
  split_ifs
  · rfl
  · rw [Finsupp.single_zero]

variable [NeZero N]

theorem two_mul_ne_zero' : (2 * N : ℤ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))

theorem root_ne_zero : root N ≠ 0 := by
  intro h
  have h1 := root_sq N
  rw [h, zero_pow two_ne_zero] at h1
  exact two_mul_ne_zero' N (by exact_mod_cast h1.symm)

/-- The field of a vector of the sum of the Fock spaces. -/
def stateField : FockSum →ₗ[ℂ] VertexOperator ℂ FockSum :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose

theorem stateField_vacuum : stateField N vacuum = identity ℂ FockSum :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose_spec.1

theorem stateField_current : stateField N (Finsupp.single 0 (X 0)) = currentField (root N) :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose_spec.2.1

theorem stateField_single_one (k : ℤ) :
    stateField N (Finsupp.single k 1) = vertexField (root N) (2 * N) k :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose_spec.2.2.1 k

theorem ncoeff_stateField_neg_one_vacuum (a : FockSum) :
    ncoeff (stateField N a) (-1) vacuum = a :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose_spec.2.2.2.1 a

theorem stateField_mem_localFields (a : FockSum) : stateField N a ∈
    localFields vacuum (translationSum (root N)) (Set.range (stateField N)) :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose_spec.2.2.2.2.1 a

theorem stateField_ncoeff (a b : FockSum) (n : ℤ) :
    stateField N (ncoeff (stateField N a) n b) = product (stateField N a) (stateField N b) n :=
  (exists_stateField (root_sq N) (even_two_mul _) (two_mul_ne_zero' N)).choose_spec.2.2.2.2.2 a b n

theorem isLocal_stateField (a b : FockSum) : IsLocal (stateField N a) (stateField N b) :=
  (stateField_mem_localFields N a).2.2 _ ⟨b, rfl⟩

theorem borcherdsIdentity_stateField : BorcherdsIdentity (stateField N) (stateField N) :=
  Local.borcherdsIdentity (isLocal_stateField N) (stateField_ncoeff N)

theorem ncoeff_stateField_translationSum (a : FockSum) (n : ℤ) :
    ncoeff (stateField N (translationSum (root N) a)) n = -n • ncoeff (stateField N a) (n - 1) := by
  have h := (stateField_mem_localFields N a).2.1 (-1) vacuum
  rw [ncoeff_stateField_neg_one_vacuum, translationSum_vacuum, map_zero, zero_sub, neg_smul,
    one_smul, neg_neg] at h
  rw [h, stateField_ncoeff, stateField_vacuum]
  exact ncoeff_product_identity _ n

/-- The field of the conformal vector is half the normally ordered square of the current. -/
theorem stateField_conformal : stateField N conformal =
    (2⁻¹ : ℂ) • product (currentField (root N)) (currentField (root N)) (-1) := by
  rw [conformal_eq N, map_smul, ← ncoeff_currentField, ← stateField_current, stateField_ncoeff]

/-- The modes of the conformal vector move those of the current. -/
theorem ncoeff_conformal_currentMode (m n : ℤ) (v : FockSum) :
    ncoeff (stateField N conformal) m (currentMode (root N) n v) =
      currentMode (root N) n (ncoeff (stateField N conformal) m v) -
        n • currentMode (root N) (m + n - 1) v := by
  have h := (isLocal_stateField N (Finsupp.single 0 (X 0)) conformal).borcherds n m 0 v
  simp only [← stateField_ncoeff, zero_add, commutatorExpansion_zero] at h
  rw [stateField_current] at h
  simp only [ncoeff_currentField, currentMode_conformal] at h
  rw [finsum_eq_single _ 1 fun j hj => by
      rw [if_neg hj, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero],
    if_pos rfl, stateField_current, ncoeff_currentField, Ring.choose_one_right,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, add_comm n m,
    Nat.cast_one] at h
  rw [h, sub_sub_cancel]

/-- The modes of the conformal vector on the vectors `single j 1`. -/
theorem ncoeff_conformal_single (m : ℕ) (j : ℤ) :
    ncoeff (stateField N conformal) m (Finsupp.single j 1) =
      if m = 0 then Finsupp.single j ((j / root N : ℂ) • X 0) else
        if m = 1 then ((j / root N : ℂ) ^ 2 / 2) • Finsupp.single j 1 else 0 := by
  have h0 : ∀ n : ℤ, 0 < n → currentMode (root N) n (Finsupp.single j 1) = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [currentMode_single, mode_pos, pderiv_one, smul_zero, Finsupp.single_zero]
  have h1 : currentMode (root N) 0 (Finsupp.single j 1) =
      (j / root N : ℂ) • Finsupp.single j 1 := by
    rw [currentMode_single, mode_zero, Finsupp.smul_single]
  have h2 : currentMode (root N) (-1) (Finsupp.single j 1) = Finsupp.single j (X 0) := by
    have h := mode_neg (j / root N) 0 1
    rw [Nat.cast_zero, neg_zero, zero_sub, one_mul] at h
    rw [currentMode_single, h]
  rw [stateField_conformal, map_smul, Pi.smul_apply, LinearMap.smul_apply, ncoeff_product_neg_one]
  simp only [ncoeff_currentField]
  rw [finsum_eq_single (fun i : ℕ => currentMode (root N) (m - 1 - i)
      (currentMode (root N) i (Finsupp.single j 1))) 0 fun i hi => by
        rw [h0 _ (by omega), map_zero],
    finsum_eq_single (fun i : ℕ => currentMode (root N) (-1 - i)
      (currentMode (root N) (m + i) (Finsupp.single j 1))) 0 fun i hi => by
        rw [h0 _ (by omega), map_zero], Nat.cast_zero, sub_zero, sub_zero, add_zero, h1, map_smul]
  split_ifs with hm hm'
  · subst hm
    rw [Nat.cast_zero, h1, map_smul, zero_sub, h2, Finsupp.smul_single]
    module
  · subst hm'
    rw [Nat.cast_one, h0 1 one_pos, map_zero, sub_self, h1]
    module
  · rw [h0 m (by omega), map_zero, h0 (m - 1) (by omega), smul_zero, add_zero, smul_zero]

/-- The mode `L₋₁` is the translation. -/
theorem ncoeff_conformal_zero (v : FockSum) :
    ncoeff (stateField N conformal) 0 v = translationSum (root N) v := by
  have h := eq_top_of_single_mem (r := root N)
    (U := LinearMap.eqLocus (ncoeff (stateField N conformal) 0) (translationSum (root N)))
    (fun j => by
      have h := ncoeff_conformal_single N 0 j
      have h' := mode_neg (j / root N) 0 1
      rw [Nat.cast_zero, neg_zero, zero_sub, one_mul] at h'
      rw [if_pos rfl, Nat.cast_zero] at h
      rw [LinearMap.mem_eqLocus, h, translationSum_single, translation.map_one_eq_zero, zero_add,
        h']) fun n v hv => by
      rw [LinearMap.mem_eqLocus] at hv ⊢
      rw [ncoeff_conformal_currentMode, hv, zero_add]
      exact (translationSum_currentMode _ n v).symm
  exact LinearMap.congr_fun (LinearMap.eqLocus_eq_top.1 h) v

end ComplementaryLemmas.LatticeBoson
