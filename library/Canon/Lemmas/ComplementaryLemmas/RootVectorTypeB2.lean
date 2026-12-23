/-
Lusztig's root vectors in type `B₂`.
-/
import Canon.Lemmas.QuantumGroup.B2SpinModule
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Generic
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Lusztig's root vectors in type `B₂`

In type `B₂`, with `α₀` short and `α₁` long, the word `[0, 1, 0, 1]` has the roots `α₀`,
`2α₀ + α₁`, `α₀ + α₁`, `α₁`. Lusztig's root vector of the third of them is a single q-commutator.
The one of `2α₀ + α₁` does not vanish in the spin representation, where `E₀² = 0`.

* `ComplementaryLemmas.posRootVector_typeB2_two`: for a parameter `q` that is transcendental over `ℚ`,
  `T₀T₁(E₀) = E₀E₁ - q⁻² E₁E₀`.
* `ComplementaryLemmas.map_posRootVector_ne_zero`: a root vector `E_γ` acts by a non-zero operator in
  every representation in which `K_γ` and `K_γ⁻¹` act by different operators.
* `ComplementaryLemmas.spinRepTypeB2`: the spin representation, for every choice of the symmetrizers.
-/

noncomputable section

namespace ComplementaryLemmas

open Finsupp QuantumGroup CartanDatum RankTwo
open LusztigFree (vParameter)

/-- In type `B₂`, for a parameter `q` that is transcendental over `ℚ`, the root vector of
`α₀ + α₁`, the third one of the word `[0, 1, 0, 1]`, is `T₀T₁(E₀) = E₀E₁ - q⁻² E₁E₀`. Since
`T₁T₀T₁(E₀) = E₀`, it is `T₁⁻¹(E₀)`. -/
theorem posRootVector_typeB2_two {K : Type*} [Field K] {q : Kˣ} (σ : RatFunc ℚ →+* K)
    (hσ : Units.map (σ : RatFunc ℚ →* K) vParameter = q) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Uq.posRootVector K q typeB2 [0, 1, 0, 1] (2 : Fin 4) =
      Uq.E K q (RootDatum.rootLattice typeB2) 0 * Uq.E K q (RootDatum.rootLattice typeB2) 1 -
        (((q ^ 2)⁻¹ : Kˣ) : K) •
          (Uq.E K q (RootDatum.rootLattice typeB2) 1 *
            Uq.E K q (RootDatum.rootLattice typeB2) 0) := by
  have hC : typeB2.IsFiniteType := IsLongestWord.isFiniteType _ isLongestWord_typeB2
  have hw : typeB2.IsReducedWord [1, 0, 1, 0] := isReducedWord_of_forall _ _ (by decide)
  have hroot : typeB2.wordRoot [1, 0, 1, 0] (3 : Fin 4) = single 0 1 := by
    have h := wordProd_single_zero typeB2 [1, 0, 1]
    have e : evalWord typeB2 [1, 0, 1] (1, 0) = (1, 0) := by decide
    rw [e] at h
    exact h.trans (by simp)
  have h3 := Uq.posRootVector_eq_E_of_ringHom σ hσ hC hw (3 : Fin 4) hroot
  rw [Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC hq] at h3 ⊢
  change Uq.braid _ _ hC hq 1 (Uq.braid _ _ hC hq 0 (Uq.braid _ _ hC hq 1 (Uq.E _ _ _ 0))) = _
    at h3
  change Uq.braid _ _ hC hq 0 (Uq.braid _ _ hC hq 1 (Uq.E _ _ _ 0)) = _
  rw [← AlgEquiv.eq_symm_apply] at h3
  have h10 : (-typeB2.cartan 1 0).toNat = 1 := by decide
  have hd : (q ^ typeB2.d 1) ^ typeB2.cartan 1 0 = (q ^ 2)⁻¹ := zpow_neg_one _
  rw [h3, Uq.braid_symm_apply, Uq.sigma_E, Uq.braid_E, Uq.braidE, if_neg (by decide), h10,
    qFactorial_one, inv_one, one_smul, Uq.stringE, qString_succ, qString_zero, pow_zero, mul_one,
    map_sub, map_smul, Uq.sigma_mul, Uq.sigma_mul, Uq.sigma_E, Uq.sigma_E, hd]

section Field

variable {k : Type*} [Field k] {q : kˣ}

/-- A root vector `E_γ` acts by a non-zero operator in every representation in which `K_γ` and
`K_γ⁻¹` act by different operators: the commutator of `E_γ` and `F_γ` is a multiple of their
difference. -/
theorem map_posRootVector_ne_zero {I B : Type*} [Fintype I] [DecidableEq I] [Ring B] [Algebra k B]
    {C : CartanDatum I} (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I)
    (r : Fin w.length) (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B)
    (h : ρ (Uq.K k q (RootDatum.rootLattice C) (C.wordRoot w r)) ≠
      ρ (Uq.K k q (RootDatum.rootLattice C) (-C.wordRoot w r))) :
    ρ (Uq.posRootVector k q C w r) ≠ 0 := by
  intro h0
  rw [Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC hq] at h0
  have h1 := congrArg (ρ ∘ Uq.braidWord k q hC hq (w.take r))
    (Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) (w.get r))
  have hroot : (RootDatum.rootLattice C).root (w.get r) = single (w.get r) 1 := rfl
  simp only [Function.comp_apply, map_sub, map_mul, map_smul, h0, zero_mul, mul_zero, sub_self,
    hroot, Uq.braidWord_K, map_neg] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · rw [inv_eq_zero, sub_eq_zero, Units.val_inj, ← mul_eq_one_iff_eq_inv, ← pow_add] at h2
    exact hq _ (add_pos (C.d_pos _) (C.d_pos _)).ne' h2
  · exact h (sub_eq_zero.1 h2)

variable (C : CartanDatum (Fin 2)) (hC : C.cartan = typeB2.cartan)

include hC in
/-- The symmetrizers of a datum of type `B₂` are a multiple of `(1, 2)`. -/
theorem pow_d_typeB2 (i : Fin 2) : q ^ C.d i = (q ^ C.d 0) ^ typeB2.d i := by
  have h : (C.d 0 : ℤ) * -2 = C.d 1 * -1 := by
    have := C.symm 0 1
    rwa [hC] at this
  fin_cases i
  · exact (pow_one _).symm
  · rw [← pow_mul]
    congr 1
    change C.d 1 = C.d 0 * 2
    omega

/-- The spin representation of the quantum group of type `B₂`, of dimension `4`, for every choice
of the symmetrizers and a parameter that is not a root of unity. -/
def spinRepTypeB2 (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Matrix (Fin 4) (Fin 4) k :=
  Uq.liftRootLattice B2Spin.E B2Spin.F
    (fun i => ⟨B2Spin.K (q ^ C.d 0) i, B2Spin.Kinv _ i, B2Spin.K_mul_Kinv _ i,
      B2Spin.Kinv_mul_K _ i⟩)
    (fun i j => Units.ext (B2Spin.K_mul_K_comm _ i j))
    (fun i j => by
      show B2Spin.K _ i * B2Spin.E j * B2Spin.Kinv _ i = _
      rw [B2Spin.K_mul_E, smul_mul_assoc, mul_assoc, B2Spin.K_mul_Kinv, mul_one,
        pow_d_typeB2 C hC i, hC])
    (fun i j => by
      show B2Spin.K _ i * B2Spin.F j * B2Spin.Kinv _ i = _
      rw [B2Spin.K_mul_F, smul_mul_assoc, mul_assoc, B2Spin.K_mul_Kinv, mul_one,
        pow_d_typeB2 C hC i, hC])
    (fun i => by
      show _ = _ • (B2Spin.K _ i - B2Spin.Kinv _ i)
      rw [← B2Spin.commutator, smul_smul, ← pow_d_typeB2 C hC i, inv_mul_cancel₀, one_smul]
      rw [sub_ne_zero, Ne, Units.val_inj, ← mul_eq_one_iff_eq_inv, ← pow_add]
      exact hq _ (add_pos (C.d_pos _) (C.d_pos _)).ne')
    (fun i j hij => B2Spin.E_mul_F_of_ne hij)
    (fun i j hij => by
      rw [CartanDatum.serreExp, hC]
      have hn : 2 ≤ typeB2.serreExp i j := by revert i j; decide
      refine qSerre_eq_zero_of_mul_self_eq_zero _ hn _ _ (B2Spin.E_mul_E_self i) ?_
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fun h => absurd h (by decide)
      · exact fun _ => B2Spin.E_one_mul_E_zero_mul_E_one
      · exact absurd rfl hij)
    (fun i j hij => by
      rw [CartanDatum.serreExp, hC]
      have hn : 2 ≤ typeB2.serreExp i j := by revert i j; decide
      refine qSerre_eq_zero_of_mul_self_eq_zero _ hn _ _ (B2Spin.F_mul_F_self i) ?_
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fun h => absurd h (by decide)
      · exact fun _ => B2Spin.F_one_mul_F_zero_mul_F_one
      · exact absurd rfl hij)

/-- The spin representation sends `E_i` to the matrix `B2Spin.E i`. -/
theorem spinRepTypeB2_E (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : Fin 2) :
    spinRepTypeB2 C hC hq (Uq.E k q (RootDatum.rootLattice C) i) = B2Spin.E i :=
  Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i

/-- In type `B₂` the root vectors of the root `2α₀ + α₁` do not vanish in the spin
representation. -/
theorem spinRepTypeB2_posRootVector_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hfin : C.IsFiniteType) (w : List (Fin 2)) (r : Fin w.length)
    (hr : C.wordRoot w r = single 0 2 + single 1 1) :
    spinRepTypeB2 C hC hq (Uq.posRootVector k q C w r) ≠ 0 := by
  refine map_posRootVector_ne_zero hfin hq w r _ fun h => ?_
  have h1 := congrArg (· * spinRepTypeB2 C hC hq (Uq.K k q _ (C.wordRoot w r))) h
  have h2 : (single 0 2 + single 1 1 + (single 0 2 + single 1 1) : Fin 2 →₀ ℤ) =
      4 • single 0 1 + 2 • single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hK (i : Fin 2) : spinRepTypeB2 C hC hq (Uq.K k q _ (single i 1)) = B2Spin.K (q ^ C.d 0) i :=
    Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i
  simp only [← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, map_one, hr, h2] at h1
  rw [← Uq.K_mul_K, Uq.K_nsmul, Uq.K_nsmul, map_mul, map_pow, map_pow, hK, hK] at h1
  have h3 := congrFun (congrFun h1 0) 0
  simp only [B2Spin.K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.pow_apply,
    one_pow, mul_one] at h3
  rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← pow_mul] at h3
  exact hq _ (mul_ne_zero (C.d_pos 0).ne' four_ne_zero) h3

end Field

end ComplementaryLemmas
