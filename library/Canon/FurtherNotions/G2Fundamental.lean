/-
The fourteen-dimensional fundamental module of `U_q(g_2)`.
-/
import Canon.QuantumGroup.RankTwoFundamental

/-!
# The long fundamental module of `U_q(g_2)`

In `CartanDatum.typeG2` the root of index `1` is long.  Its fundamental module is a deformation
of the adjoint module: its weights are the twelve roots and twice the weight zero.

## Main definitions

* `FurtherNotions.G2Fundamental.V₂`.
-/

namespace FurtherNotions.G2Fundamental

open Matrix QuantumGroup

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The weights, in fundamental weights: the positive roots, twice zero and the negative roots. -/
def weight : Fin 14 → Fin 2 → ℤ :=
  ![![0, 1], ![3, -1], ![1, 0], ![-1, 1], ![2, -1], ![-3, 2], ![0, 0],
    ![0, 0], ![-2, 1], ![3, -2], ![1, -1], ![-1, 0], ![-3, 1], ![0, -1]]

/-- The raising matrices. -/
def e : Fin 2 → Matrix (Fin 14) (Fin 14) K :=
  ![single 1 2 (qInt q 3) + single 2 3 (qInt q 2) + single 3 5 1 + single 4 6 (qInt q 2) +
      single 4 7 1 + single 6 8 1 + single 9 10 (qInt q 3) + single 10 11 (qInt q 2) +
      single 11 12 1,
    single 0 1 1 + single 3 4 1 + single 5 6 (qInt q 3) + single 5 7 (qInt (q ^ 3) 2) +
      single 7 9 1 + single 8 10 1 + single 12 13 1]

/-- The lowering matrices. -/
def f : Fin 2 → Matrix (Fin 14) (Fin 14) K :=
  ![single 2 1 1 + single 3 2 (qInt q 2) + single 5 3 (qInt q 3) + single 6 4 1 +
      single 8 6 (qInt q 2) + single 8 7 1 + single 10 9 1 + single 11 10 (qInt q 2) +
      single 12 11 (qInt q 3),
    single 1 0 1 + single 4 3 1 + single 7 5 1 + single 9 6 (qInt q 3) +
      single 9 7 (qInt (q ^ 3) 2) + single 10 8 1 + single 13 12 1]

/-- The raising matrices shift the weights by the simple roots. -/
theorem e_weight (i j : Fin 2) (a b : Fin 14) (h : e q j a b ≠ 0) :
    weight a i - weight b i = CartanDatum.typeG2.cartan i j := by
  have key : ∀ j a b, e q j a b ≠ 0 → ∀ i, weight a i - weight b i =
      CartanDatum.typeG2.cartan i j := by
    intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      first | (intro; decide) | (intro h; exact absurd (by simp [e]) h)
  exact key j a b h i

/-- The lowering matrices shift the weights by the negatives of the simple roots. -/
theorem f_weight (i j : Fin 2) (a b : Fin 14) (h : f q j a b ≠ 0) :
    weight a i - weight b i = -CartanDatum.typeG2.cartan i j := by
  have key : ∀ j a b, f q j a b ≠ 0 → ∀ i, weight a i - weight b i =
      -CartanDatum.typeG2.cartan i j := by
    intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      first | (intro; decide) | (intro h; exact absurd (by simp [f]) h)
  exact key j a b h i

/-- The quantum integer `[3]` is `v² + 1 + v⁻²`. -/
theorem qInt_three_eq (v : Kˣ) : qInt v 3 = (v : K) ^ 2 + 1 + ((v⁻¹ : Kˣ) : K) ^ 2 := by
  rw [qInt, Int.sign_eq_one_of_pos three_pos]
  simp [Finset.sum_range_succ, zpow_ofNat]

/-- The commutators of the matrices are the torus matrices. -/
theorem commutator (i : Fin 2) :
    (((q ^ CartanDatum.typeG2.d i : Kˣ) : K) - (((q ^ CartanDatum.typeG2.d i)⁻¹ : Kˣ) : K)) •
        (e q i * f q i - f q i * e q i) =
      weightTorus CartanDatum.typeG2 q weight i - weightTorus CartanDatum.typeG2 q (-weight) i := by
  have hd : CartanDatum.typeG2.d 0 = 1 ∧ CartanDatum.typeG2.d 1 = 3 := by decide
  rw [weightTorus, weightTorus, Matrix.diagonal_sub]
  fin_cases i <;> simp [e, f, hd, Matrix.add_mul, Matrix.mul_add] <;>
    simp only [← Matrix.diagonal_single] <;> ext a b <;> rcases eq_or_ne a b with rfl | hab <;>
    first
      | simp [hab]
      | (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq]
         fin_cases a <;> simp [weight, qInt_two_eq, qInt_three_eq] <;> field_simp <;> ring)

/-- Quotients of quantum binomial coefficients. -/
theorem qBinomial_eqs (v : Kˣ) : qBinomial v 4 1 * qInt v 3 = qBinomial v 4 2 * qInt v 2 ∧
    qBinomial v 4 3 * qInt v 3 = qBinomial v 4 2 * qInt v 2 ∧ qBinomial v 2 1 = qInt v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [qInt_three_eq, qInt_two_eq] <;> simp [qBinomial] <;>
    field_simp <;> ring

/-- The quantum Serre relations of two matrices. -/
theorem qSerre_eq_zero {x : Fin 2 → Matrix (Fin 14) (Fin 14) K}
    (h₀ : x 0 ^ 4 * x 1 - qBinomial q 4 1 • (x 0 ^ 3 * x 1 * x 0) +
      qBinomial q 4 2 • (x 0 ^ 2 * x 1 * x 0 ^ 2) - qBinomial q 4 3 • (x 0 * x 1 * x 0 ^ 3) +
        x 1 * x 0 ^ 4 = 0)
    (h₁ : x 1 ^ 2 * x 0 - qInt (q ^ 3) 2 • (x 1 * x 0 * x 1) + x 0 * x 1 ^ 2 = 0)
    (i j : Fin 2) (h : i ≠ j) :
    qSerre K (q ^ CartanDatum.typeG2.d i) (CartanDatum.typeG2.serreExp i j) (x i) (x j) = 0 := by
  have h4 : CartanDatum.typeG2.serreExp 0 1 = 4 := by decide
  have h2 : CartanDatum.typeG2.serreExp 1 0 = 2 := by decide
  have hd : CartanDatum.typeG2.d 0 = 1 ∧ CartanDatum.typeG2.d 1 = 3 := by decide
  rw [← (qBinomial_eqs _).2.2] at h₁
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | simp only [Fin.mk_zero, Fin.mk_one, h4, h2, hd.1, hd.2, pow_one, qSerre,
        Finset.sum_range_succ, Finset.sum_range_zero]
  · refine Eq.trans ?_ h₀
    norm_num [sub_eq_add_neg]
  · refine Eq.trans ?_ h₁
    norm_num [sub_eq_add_neg]

/-- The quantum Serre relations of the raising matrices. -/
theorem serre_e (i j : Fin 2) (h : i ≠ j) :
    qSerre K (q ^ CartanDatum.typeG2.d i) (CartanDatum.typeG2.serreExp i j) (e q i) (e q j) =
      0 := by
  obtain ⟨h41, h43, -⟩ := qBinomial_eqs q
  refine qSerre_eq_zero q ?_ ?_ i j h
  · simp [e, pow_succ, Matrix.add_mul, Matrix.mul_add]
    rw [show qBinomial q 4 1 * (qInt q 3 * qInt q 2 * qInt q 3) =
        qBinomial q 4 2 * (qInt q 3 * qInt q 2 * qInt q 2) by
      linear_combination (qInt q 3 * qInt q 2) * h41,
      show qBinomial q 4 3 * (qInt q 3 * qInt q 2) = qBinomial q 4 2 * (qInt q 2 * qInt q 2) by
      linear_combination (qInt q 2) * h43]
    abel
  · simp [e, pow_succ, Matrix.add_mul, Matrix.mul_add]

/-- The quantum Serre relations of the lowering matrices. -/
theorem serre_f (i j : Fin 2) (h : i ≠ j) :
    qSerre K (q ^ CartanDatum.typeG2.d i) (CartanDatum.typeG2.serreExp i j) (f q i) (f q j) =
      0 := by
  obtain ⟨h41, h43, -⟩ := qBinomial_eqs q
  refine qSerre_eq_zero q ?_ ?_ i j h
  · simp [f, pow_succ, Matrix.add_mul, Matrix.mul_add]
    rw [show qBinomial q 4 1 * (qInt q 3 * qInt q 2 * qInt q 3) =
        qBinomial q 4 2 * (qInt q 3 * qInt q 2 * qInt q 2) by
      linear_combination (qInt q 3 * qInt q 2) * h41,
      show qBinomial q 4 3 * (qInt q 3 * qInt q 2) = qBinomial q 4 2 * (qInt q 2 * qInt q 2) by
      linear_combination (qInt q 2) * h43]
    abel
  · simp [f, pow_succ, Matrix.add_mul, Matrix.mul_add]

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The action of `U_q(g_2)` on the fourteen-dimensional module. -/
def rep :
    Uq K q (RootDatum.rootLattice CartanDatum.typeG2) →ₐ[K] Matrix (Fin 14) (Fin 14) K :=
  Uq.liftRootLattice (e q) (f q) (weightTorusUnit CartanDatum.typeG2 q weight)
    (fun i j => Units.ext (by
      simp [weightTorusUnit, weightTorus, Matrix.diagonal_mul_diagonal, mul_comm]))
    (fun i j => weightTorus_conj _ q weight i _ _ (e_weight q i j))
    (fun i j => weightTorus_conj _ q weight i _ _ (f_weight q i j))
    (fun i => by
      change _ = _ • (weightTorus _ q weight i - weightTorus _ q (-weight) i)
      rw [← commutator, smul_smul,
        inv_mul_cancel₀ (pow_sub_inv_pow_ne_zero q (CartanDatum.typeG2.d_pos i).ne'), one_smul])
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | simp [e, f, Matrix.add_mul, Matrix.mul_add])
    (serre_e q) (serre_f q)

/-- The fourteen-dimensional fundamental module `V₂` of `U_q(g_2)`: the simple module whose highest
weight is the fundamental weight of the long root
(`FurtherNotions.G2Fundamental.nonempty_linearEquiv_simpleModule`), whatever the matrices that give it.

See more: kuperberg-spiders p.11
See more: kuperberg-spiders p.18 -/
def V₂ : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) where
  V := Fin 14 → K
  ρ := (Matrix.toLinAlgEquiv' (R := K) (n := Fin 14)).toAlgHom.comp (rep q)

end

end FurtherNotions.G2Fundamental
