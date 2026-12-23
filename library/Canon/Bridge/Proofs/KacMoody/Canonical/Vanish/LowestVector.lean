/-
The class of the lowest weight vector of a cyclotomic tensor product algebra.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.Crystal.LowestMonomials
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.StandardVectorMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.StandardVectorLift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.StringsModule

/-!
# The class of the lowest weight vector

In a tensor product of integrable highest weight modules the bottom `F_i^(N) v` of a string has
the norm of its head `v`, up to a power of `q`. So, along a longest reduced word of a Cartan datum
of finite type, the lowest weight vector of `V(λ)` is, up to a scalar, the image of a class in
`K₀(T^(λ))` whose norm is a power of `q`.

## Main results

* `Canon.QuantumGroup.HighestWeightTensor.exists_quasiRTwistedForm_dividedF_smul_self`: the norm
  of the bottom of a string.
* `Canon.TensorProductAlgebra.exists_lowestClass`: the class of the lowest weight vector.
-/

noncomputable section

universe u v

namespace Canon.QuantumGroup.HighestWeightTensor

open TensorProduct StringDecomposition

variable {I : Type u} {D : CartanDatum I} {ℓ : ℕ} {n : Fin ℓ → I → ℕ}

/-- `E_i F_i^(b+1) v = [k - b] F_i^(b) v` for a vector `v` of weight `k` killed by `E_i`. -/
theorem E_dividedF_succ_smul (i : I) {k : ℤ} {v : HighestWeightTensor D n}
    (hv : v ∈ weightLine D (HighestWeightTensor D n) i k)
    (he : (E i : QuantumGroup D.rootLattice qVar) • v = 0) (b : ℕ) :
    (E i : QuantumGroup D.rootLattice qVar) •
        (dividedF i (b + 1) : QuantumGroup D.rootLattice qVar) • v =
      weightBracket D i (k - b) • (dividedF i b : QuantumGroup D.rootLattice qVar) • v := by
  have h := triple_e_pow_succ (e := actionMap (D := D) (HighestWeightTensor D n) (E i))
      (f := actionMap (D := D) (HighestWeightTensor D n) (F i))
    (b := weightBracket D i) (fun j x hx => F_mem_weightLine i j hx)
    (fun j x hx => E_F_weightLine i j hx) hv
    (by rw [show actionMap (D := D) (HighestWeightTensor D n) (E i) v = 0 from he, map_zero]) b
  rw [actionMap_pow, actionMap_pow, sum_weightBracket_eq] at h
  rw [dividedF, dividedF, smul_assoc, smul_assoc, smul_comm (E i : QuantumGroup D.rootLattice qVar),
    show (E i : QuantumGroup D.rootLattice qVar) • F i ^ (b + 1) • v = _ from h, smul_smul,
        smul_smul, qFactorial_succ]
  congr 1
  have := NegativeHalf.qNat_qVar_pow_ne_zero (D := D) i b
  field_simp

/-- The bracket at a natural weight is the quantum integer. -/
theorem weightBracket_natCast (i : I) (a : ℕ) :
    weightBracket D i (a : ℤ) = qNat (qVar ^ D.d i) a := by
  have hd := qGap_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
  rw [zpow_one, zpow_neg, zpow_one] at hd
  rw [weightBracket, VermaModule.commutatorScalar, ← sub_inv_mul_qNat, ← mul_assoc,
    inv_mul_cancel₀ hd, one_mul]

/-- The bottom `F_i^(N) v` of the string of a vector `v` of weight `N` killed by `E_i` has the
norm of `v`, up to a power of `q`. -/
theorem exists_quasiRTwistedForm_dividedF_smul_self (i : I) {N : ℕ} {v : HighestWeightTensor D n}
    (hv : v ∈ weightLine D (HighestWeightTensor D n) i (N : ℤ))
    (he : (E i : QuantumGroup D.rootLattice qVar) • v = 0) :
    ∃ e : ℤ, quasiRTwistedForm D n ((dividedF i N : QuantumGroup D.rootLattice qVar) • v)
        ((dividedF i N : QuantumGroup D.rootLattice qVar) • v) =
      ((qVar ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) * quasiRTwistedForm D n v v := by
  suffices key : ∀ m ≤ N, ∃ e : ℤ,
      qFactorial (qVar ^ D.d i) m * qFactorial (qVar ^ D.d i) (N - m) *
        quasiRTwistedForm D n ((dividedF i m : QuantumGroup D.rootLattice qVar) • v)
          ((dividedF i m : QuantumGroup D.rootLattice qVar) • v) =
      ((qVar ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qFactorial (qVar ^ D.d i) N *
        quasiRTwistedForm D n v v by
    obtain ⟨e, he'⟩ := key N le_rfl
    refine ⟨e, mul_left_cancel₀ (NegativeHalf.qFactorial_qVar_pow_ne_zero (D := D) i N) ?_⟩
    rw [Nat.sub_self, qFactorial_zero, mul_one] at he'
    rw [he']
    ring
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨0, ?_⟩
    simp [dividedF, qFactorial_zero]
  | succ m ih =>
    intro hm
    obtain ⟨e, ih⟩ := ih (by omega)
    set y := (dividedF i m : QuantumGroup D.rootLattice qVar) • v with hy
    have hyw : y ∈ weightLine D (HighestWeightTensor D n) i ((N : ℤ) - 2 * m) := by
      rw [hy, dividedF, smul_assoc, ← actionMap_pow]
      exact Submodule.smul_mem _ _ (pow_mem (fun j x hx => F_mem_weightLine i j hx) hv m)
    have hstep : (dividedF i (m + 1) : QuantumGroup D.rootLattice qVar) • v =
        (qNat (qVar ^ D.d i) (m + 1))⁻¹ • (F i : QuantumGroup D.rootLattice qVar) • y := by
      rw [hy, dividedF, dividedF, smul_assoc, smul_assoc,
        smul_comm (F i : QuantumGroup D.rootLattice qVar), smul_smul, qFactorial_succ, mul_inv,
        pow_succ', mul_smul (F i : QuantumGroup D.rootLattice qVar)
          (F i ^ m : QuantumGroup D.rootLattice qVar) v, mul_comm]
    have hbar : barQ (qNat (qVar ^ D.d i) (m + 1))⁻¹ = (qNat (qVar ^ D.d i) (m + 1))⁻¹ := by
      rw [map_inv₀, show barQ (qNat (qVar ^ D.d i) (m + 1)) =
        (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl, map_qNat,
        ← qNat_inv (qVar ^ D.d i)]
      congr 2
      ext
      simp [← inv_pow]
    obtain ⟨a, ha⟩ : ∃ a, N - m = a + 1 := ⟨N - m - 1, by omega⟩
    have hNa : (N : ℤ) - m = ((a + 1 : ℕ) : ℤ) := by omega
    have hrec : quasiRTwistedForm D n ((dividedF i (m + 1) : QuantumGroup D.rootLattice qVar) • v)
        ((dividedF i (m + 1) : QuantumGroup D.rootLattice qVar) • v) =
        (qNat (qVar ^ D.d i) (m + 1))⁻¹ *
          (((qVar ^ D.d i)⁻¹ * (qVar ^ D.d i) ^ ((N : ℤ) - 2 * m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          qNat (qVar ^ D.d i) (a + 1) * quasiRTwistedForm D n y y := by
      rw [LinearMap.congr_fun (congrArg (quasiRTwistedForm D n) hstep) _,
        LinearMap.map_smulₛₗ (quasiRTwistedForm D n), LinearMap.smul_apply,
        quasiRTwistedForm_smul, tau_F,
        MulOpposite.unop_op,
        smul_assoc, mul_smul, E_dividedF_succ_smul i hv he, ← hy,
        smul_comm (Ki i : QuantumGroup D.rootLattice qVar), (mem_weightLine i).1 hyw,
        RingHom.coe_coe, hbar, hNa, weightBracket_natCast, map_smul, map_smul, map_smul,
        Units.val_mul]
      simp only [smul_eq_mul]
      ring
    obtain ⟨e', he'⟩ : ∃ e' : ℤ,
        ((qVar ^ D.d i)⁻¹ * (qVar ^ D.d i) ^ ((N : ℤ) - 2 * m) : (RatFunc ℚ)ˣ) = qVar ^ e' :=
      ⟨(D.d i : ℤ) * ((N : ℤ) - 2 * m - 1), by
        rw [zpow_mul, zpow_natCast, zpow_sub_one, mul_comm]⟩
    refine ⟨e' + e, ?_⟩
    rw [hrec, he', qFactorial_succ, show N - (m + 1) = a by omega, zpow_add, Units.val_mul]
    rw [ha, qFactorial_succ] at ih
    have := NegativeHalf.qNat_qVar_pow_ne_zero (D := D) i m
    field_simp
    linear_combination ((qVar ^ e' : (RatFunc ℚ)ˣ) : RatFunc ℚ) * ih

/-- The lowering generators act on `1 ⊗ y` through `y`. -/
theorem F_smul_oneFactor {m : Fin 1 → I → ℕ} (i : I)
    (y : HighestWeightModule D (m (Fin.last 0))) :
    (F i : QuantumGroup D.rootLattice qVar) • snoc D m (empty D (Fin.init m) 1 ⊗ₜ y) =
      snoc D m (empty D (Fin.init m) 1 ⊗ₜ ((F i : QuantumGroup D.rootLattice qVar) • y)) := by
  rw [F_smul_snoc, smul_empty, counitHom_F, zero_mul, map_zero, zero_tmul, map_zero]
  exact zero_add _

/-- The divided powers act on `1 ⊗ y` through `y`. -/
theorem dividedF_smul_oneFactor {m : Fin 1 → I → ℕ} (i : I) (N : ℕ)
    (y : HighestWeightModule D (m (Fin.last 0))) :
    (dividedF i N : QuantumGroup D.rootLattice qVar) • snoc D m (empty D (Fin.init m) 1 ⊗ₜ y) =
      snoc D m
        (empty D (Fin.init m) 1 ⊗ₜ ((dividedF i N : QuantumGroup D.rootLattice qVar) • y)) := by
  rw [dividedF, smul_assoc, smul_assoc, tmul_smul, map_smul]
  congr 1
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ', mul_smul, ih, F_smul_oneFactor, mul_smul]

/-- `1 ⊗ y` is killed by `E_i` and has the weight of `y` when `y` does. -/
theorem oneFactor_mem_weightLine {m : Fin 1 → I → ℕ} (i : I) {k : ℤ}
    {y : HighestWeightModule D (m (Fin.last 0))}
    (hy : y ∈ weightLine D (HighestWeightModule D (m (Fin.last 0))) i k)
    (he : (E i : QuantumGroup D.rootLattice qVar) • y = 0) :
    (E i : QuantumGroup D.rootLattice qVar) • snoc D m (empty D (Fin.init m) 1 ⊗ₜ y) = 0 ∧
      snoc D m (empty D (Fin.init m) 1 ⊗ₜ y) ∈ weightLine D (HighestWeightTensor D m) i k := by
  refine ⟨?_, (mem_weightLine i).2 ?_⟩
  · rw [E_smul_snoc, he, tmul_zero, map_zero, add_zero, smul_empty, counitHom_E, zero_mul,
      map_zero, zero_tmul, map_zero]
  · rw [Ki_eq, K_smul_snoc, ← Ki_eq, (mem_weightLine i).1 hy, smul_empty, Ki_eq, counitHom_K,
      one_mul, tmul_smul, map_smul]

end Canon.QuantumGroup.HighestWeightTensor

namespace Canon.TensorProductAlgebra

open Canon.QuantumGroup Canon.QuantumGroup.HighestWeightTensor
open _root_.QuantumGroup.IntegrableModule.RootForm
open TensorProduct

variable {I : Type u} [Fintype I] [DecidableEq I] {C : _root_.QuantumGroup.CartanDatum I}
  {k : Type v} [Field k] (P : KLRParameters C.toOther k) (lam : Fin 1 → I → ℕ)

/-- The class of the lowest weight vector: for a reduced word `l` the vector `extremalVector` is,
up to a scalar, the image of a class whose image has a power of `q` as its norm. -/
theorem exists_lowestClass (hC : C.IsFiniteType)
    {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor C.toOther lam}
    (hη : ∀ l, η (classOfList P lam l) = standardVector C.toOther lam l) {l : List I}
    (hl : C.IsReducedWord l) :
    ∃ (z : K0 P lam) (u : HighestWeightModule C.toOther (lam (Fin.last 0))),
      (∃ c : RatFunc ℚ, c ≠ 0 ∧
        ofOther C (lam (Fin.last 0)) u = c • extremalVector C (lam (Fin.last 0)) l) ∧
      η z = snoc C.toOther lam (empty C.toOther (Fin.init lam) 1 ⊗ₜ u) ∧
      ∃ e : ℤ, quasiRTwistedForm C.toOther lam (η z) (η z) =
        ((qVar ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  induction l with
  | nil =>
    refine ⟨classOfList P lam [none], highestWeightVector C.toOther _,
      ⟨1, one_ne_zero, by rw [one_smul, ofOther_vector]; rfl⟩, ?_, 0, ?_⟩
    · rw [hη, show ([none] : List (Option I)) = [] ++ [none] from rfl, standardVector_append_none,
        standardVector_nil]
    · rw [hη, show ([none] : List (Option I)) = [] ++ [none] from rfl, standardVector_append_none,
        standardVector_nil, quasiRTwistedForm_tmul_highestWeightVector, quasiRTwistedForm_empty]
      simp
  | cons i l ih =>
    have hl' := _root_.QuantumGroup.CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl
    obtain ⟨z, u, ⟨c, hc, hu⟩, hz, e, he⟩ := ih hl'
    obtain ⟨N, hE, hK, hx⟩ := exists_extremalVector_cons C (lam (Fin.last 0)) hC hl
    have hEu : (E i : QuantumGroup C.toOther.rootLattice qVar) • u = 0 := by
      apply (ofOther C (lam (Fin.last 0))).injective
      rw [ofOther_E_smul, hu, map_smul, map_zero, hE, smul_zero]
    have hKu : u ∈ weightLine C.toOther (HighestWeightModule C.toOther (lam (Fin.last 0))) i
        (N : ℤ) := by
      refine (mem_weightLine i).2 ((ofOther C (lam (Fin.last 0))).injective ?_)
      rw [ofOther_K_smul, map_smul, hu, map_smul, hK, smul_comm]
      rfl
    obtain ⟨hEy, hKy⟩ := oneFactor_mem_weightLine i hKu hEu
    obtain ⟨e', he'⟩ := exists_quasiRTwistedForm_dividedF_smul_self i hKy hEy
    refine ⟨appendClass P lam z (KLR.K0.of P (KLR.seqModule P [(i, N)])),
      (dividedF i N : QuantumGroup C.toOther.rootLattice qVar) • u, ?_, ?_, e' + e, ?_⟩
    · refine ⟨(Canon.qFactorial (qVar ^ C.toOther.d i) N)⁻¹ * c *
        _root_.QuantumGroup.qFactorial
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) N, ?_, ?_⟩
      · exact mul_ne_zero (mul_ne_zero
          (inv_ne_zero (NegativeHalf.qFactorial_qVar_pow_ne_zero (D := C.toOther) i N)) hc)
          (_root_.QuantumGroup.qFactorial_X_pow_ne_zero (C.d_pos i) N)
      · have hpow : ∀ (m : ℕ) (y : HighestWeightModule C.toOther (lam (Fin.last 0))),
            ofOther C (lam (Fin.last 0)) ((F i : QuantumGroup C.toOther.rootLattice qVar) ^ m • y) =
              (_root_.QuantumGroup.IntegrableModule.opF C (lam (Fin.last 0)) i ^ m)
                (ofOther C (lam (Fin.last 0)) y) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            intro y
            rw [pow_succ', mul_smul, ofOther_F_smul, ihm, pow_succ', Module.End.mul_apply]
        rw [Canon.QuantumGroup.dividedF, smul_assoc, map_smul, hpow, hu, map_smul, hx,
          _root_.QuantumGroup.dividedPower_eq_inv_smul, LinearMap.smul_apply, mul_smul, mul_smul]
        rw [smul_inv_smul₀ (_root_.QuantumGroup.qFactorial_X_pow_ne_zero (C.d_pos i) N)]
    · rw [map_appendClass_divided P lam hη, hz, dividedF_smul_oneFactor]
    · rw [map_appendClass_divided P lam hη, hz, he', ← hz, he, ← Units.val_mul, ← zpow_add]

end Canon.TensorProductAlgebra

end
