/-
The braiding of the generic Verma module from the universal R-matrix over the power series.
-/
import Canon.Lemmas.BraidRep.GenericVerma.Action
import Canon.Hadic.Module
import Canon.Lemmas.Checks.QuantumGroup.RankOneRMatrix
import Canon.Lemmas.FormalHom.Coordinates
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.UhWeightVector

/-!
# The braiding of the generic Verma module

Jackson and Kerler define the braiding over the ring `ℚ[λ]⟦ħ⟧`: the generic Verma module `V_ħ` is
the module of formal series with coefficients in the free module on `v_0, v_1, …`, with
`H v_j = (λ - 2j) v_j`, `E v_j = v_{j-1}` and `F v_j = [j+1] [λ-j] v_{j+1}`, where
`[x] = sinh (ħ x) / sinh ħ`, and the braiding sends `v ⊗ w` to `e^{-ħ λ² / 2} T (R (v ⊗ w))` for the
universal R-matrix `R`. The library has units `q` and `s` of a field in the place of `e^ħ` and
`e^{ħ λ}`. This file shows that the two operators have the same coefficients, with any domain `k`
over `ℚ` and any element `c` of `k` in the place of `ℚ[λ]` and `λ`.

## Main definitions

* `Checks.GenericVerma.verma`: the module `V_ħ`.
* `Checks.GenericVerma.braiding`: the operator of the source.

## Main results

* `Checks.GenericVerma.braiding_repr`: the operator of the library over any field that contains
  `k⟦ħ⟧`.
-/

universe u

open PowerSeries QuantumGroup FormalHom
open scoped TensorProduct

noncomputable section

namespace Checks.GenericVerma

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The unit `e^{ħ a}`. -/
def expUnit (a : k) : k⟦X⟧ˣ :=
  UhB.q k (C a)

/-- The value of `e^{ħ a}`. -/
theorem expUnit_val (a : k) : (expUnit a : k⟦X⟧) = (exp k).subst (C a * X) := by
  rw [expUnit, UhB.q_val, mul_comm]

/-- `e^{ħ (a + b)} = e^{ħ a} e^{ħ b}`. -/
theorem expUnit_add (a b : k) : expUnit (a + b) = expUnit a * expUnit b :=
  Units.ext (by
    rw [Units.val_mul, expUnit_val, expUnit_val, expUnit_val, UhB.exp_subst_add_mul _ _ (by simp)])

/-- `e^{-ħ a}` is the inverse of `e^{ħ a}`. -/
theorem expUnit_neg (a : k) : expUnit (-a) = (expUnit a)⁻¹ := by
  rw [expUnit, map_neg, UhB.q_neg_eq, expUnit]

/-- `e^{n ħ a}` is the `n`-th power of `e^{ħ a}`. -/
theorem expUnit_natCast_mul (n : ℕ) (a : k) : expUnit (n * a) = expUnit a ^ n := by
  rw [expUnit, map_mul, map_natCast, ← nsmul_eq_mul, UhB.q_nsmul_eq, expUnit]

/-- The series `[a] = sinh (ħ a) / sinh ħ`. -/
def bracket (a : k) : k⟦X⟧ :=
  UhB.cartanEval k (C a : k⟦X⟧) (UhB.cartanSeries k 1)

/-- `(e^ħ - e^{-ħ}) [a] = e^{ħ a} - e^{-ħ a}`. -/
theorem sub_mul_bracket (a : k) :
    ((expUnit (1 : k) : k⟦X⟧) - ((expUnit (1 : k))⁻¹ : k⟦X⟧ˣ)) * bracket a =
      (expUnit a : k⟦X⟧) - ((expUnit a)⁻¹ : k⟦X⟧ˣ) := by
  have h := UhB.smul_cartanEval_cartanSeries (1 : k⟦X⟧) (C a : k⟦X⟧)
  have h1 := fun b : k => UhB.cartanEval_algebraMap_exp (B := k⟦X⟧) (1 : k⟦X⟧) b
  rw [← UhB.cartanEval_neg_exp, ← map_neg] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [h1, h1, smul_eq_mul, mul_one, ← bracket] at h
  rw [← expUnit_neg, ← expUnit_neg, expUnit_val, expUnit_val, expUnit_val, expUnit_val, ← h]
  simp

/-- `e^ħ - e^{-ħ}` is not zero. -/
theorem expUnit_one_sub_inv_ne_zero [Nontrivial k] :
    (expUnit (1 : k) : k⟦X⟧) - ((expUnit (1 : k))⁻¹ : k⟦X⟧ˣ) ≠ 0 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  intro h
  have h1 := congrArg (coeff 1) h
  rw [← expUnit_neg, map_sub, expUnit, expUnit, UhB.q_coeff_one, UhB.q_coeff_one] at h1
  norm_num at h1

/-- The scalar `[j+1] [c-j]` by which `F` sends `v_j` to `v_(j+1)`. -/
def lowerCoeff (c : k) (j : ℕ) : k⟦X⟧ :=
  bracket (j + 1 : k) * bracket (c - j)

section Domain

variable [IsDomain k]

/-- `[1] = 1`. -/
theorem bracket_one : bracket (1 : k) = 1 :=
  mul_left_cancel₀ expUnit_one_sub_inv_ne_zero (by rw [sub_mul_bracket, mul_one])

/-- `[j+2] [c-j-1] - [j+1] [c-j] = [c-2j-2]`. -/
theorem lowerCoeff_succ_sub (c : k) (j : ℕ) :
    lowerCoeff c (j + 1) - lowerCoeff c j = bracket (c - 2 * (j + 1)) := by
  have h1 := sub_mul_bracket ((j + 1 : ℕ) + 1 : k)
  have h2 := sub_mul_bracket (c - (j + 1 : ℕ))
  have h3 := sub_mul_bracket (j + 1 : k)
  have h4 := sub_mul_bracket (c - j)
  have h5 := sub_mul_bracket (c - 2 * (j + 1))
  have hj : expUnit (j : k) = expUnit 1 ^ j := by rw [← expUnit_natCast_mul, mul_one]
  have hd := expUnit_one_sub_inv_ne_zero (k := k)
  simp only [sub_eq_add_neg, expUnit_add, expUnit_neg, two_mul, Nat.cast_add, Nat.cast_one,
    hj, Units.val_mul, mul_inv, inv_inv, Units.val_pow_eq_pow_val] at h1 h2 h3 h4 h5 hd
  simp only [lowerCoeff, sub_eq_add_neg, two_mul, Nat.cast_add, Nat.cast_one]
  have h0 := (expUnit (1 : k)).mul_inv
  apply mul_left_cancel₀ hd
  apply mul_left_cancel₀ hd
  generalize (expUnit (1 : k) : k⟦X⟧) ^ j = x at *
  generalize (((expUnit (1 : k) ^ j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = x' at *
  generalize (expUnit (1 : k) : k⟦X⟧) = y at *
  generalize (((expUnit (1 : k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y' at *
  generalize (expUnit c : k⟦X⟧) = s at *
  generalize (((expUnit c)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = s' at *
  linear_combination ((y + -y') * bracket (c + -(j + 1))) * h1 +
    (x * y * y + -(x' * y' * y')) * h2 - ((y + -y') * bracket (c + -j)) * h3 -
    (x * y + -(x' * y')) * h4 - (y + -y') * h5 +
    (x * x' * s * y + x * x' * s' * y' - s * x' ^ 2 * y' - s' * x ^ 2 * y) * h0

end Domain

variable {V : Type u} [AddCommGroup V] [Module k V] (v : Module.Basis ℕ k V)

section Operators

omit [Algebra ℚ k]

/-- The constant series `v_j`. -/
def vec (j : ℕ) : Series V :=
  Series.mk (Pi.single 0 (v j))

/-- The endomorphism of `V_ħ` with `v_j ↦ f j • v_(σ j)`. -/
def weightedMap (σ : ℕ → ℕ) (f : ℕ → k⟦X⟧) : Hadic.FormalSeries (Module.End k V) :=
  Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.mk fun n =>
    v.constr k fun j => coeff n (f j) • v (σ j))

/-- The value of that endomorphism on `v_j`. -/
theorem weightedMap_vec (σ : ℕ → ℕ) (f : ℕ → k⟦X⟧) (j : ℕ) :
    Series.endAlgEquiv (weightedMap v σ f) (vec v j) = f j • vec v (σ j) := by
  refine Series.ext (funext fun n => ?_)
  rw [Series.endAlgEquiv_apply, weightedMap, RingEquiv.apply_symm_apply, Series.endEquiv_apply,
    Series.coeff_ofHom, vec, Series.coeff_mk, applySeries_single, ofSeries_mk,
    Module.Basis.constr_basis, Series.coeff_smul_apply, Finset.sum_eq_single (n, 0)]
  · simp [vec]
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := fun h => hne (by
      rw [Finset.mem_antidiagonal] at hab
      rw [h] at hab ⊢
      rw [← hab]
      rfl)
    simp [vec, hb]
  · simp

include v in
/-- Two endomorphisms of `V_ħ` that agree on the `v_j` are equal. -/
theorem end_ext {a b : Hadic.FormalSeries (Module.End k V)}
    (h : ∀ j, Series.endAlgEquiv a (vec v j) = Series.endAlgEquiv b (vec v j)) : a = b := by
  apply Hadic.FormalSeries.toPowerSeries.injective
  refine PowerSeries.ext fun n => v.ext fun j => ?_
  have h1 := fun x : Hadic.FormalSeries (Module.End k V) =>
    Series.coeff_endEquiv_symm_apply (Series.endAlgEquiv x) n (v j)
  simp only [Series.endAlgEquiv_apply, RingEquiv.symm_apply_apply] at h1 h
  rw [h1, h1]
  exact congrArg (fun w : Series V => w.coeff n) (h j)

/-- The operator `E` of `V_ħ`. -/
def opE : Hadic.FormalSeries (Module.End k V) :=
  weightedMap v (· - 1) fun j => if j = 0 then 0 else 1

/-- The operator `H` of `V_ħ`. -/
def opH (c : k) : Hadic.FormalSeries (Module.End k V) :=
  weightedMap v id fun j => C (c - 2 * j)

/-- `E v_0 = 0`. -/
theorem opE_vec_zero : Series.endAlgEquiv (opE v) (vec v 0) = 0 := by
  rw [opE, weightedMap_vec, if_pos rfl, zero_smul]

/-- `E v_(j+1) = v_j`. -/
theorem opE_vec_succ (j : ℕ) : Series.endAlgEquiv (opE v) (vec v (j + 1)) = vec v j := by
  rw [opE, weightedMap_vec, if_neg j.succ_ne_zero, one_smul, Nat.add_sub_cancel]

/-- `H v_j = (c - 2j) v_j`. -/
theorem opH_vec (c : k) (j : ℕ) :
    Series.endAlgEquiv (opH v c) (vec v j) = (C (c - 2 * j) : k⟦X⟧) • vec v j := by
  rw [opH, weightedMap_vec, id]

end Operators

/-- The operator `F` of `V_ħ`. -/
def opF (c : k) : Hadic.FormalSeries (Module.End k V) :=
  weightedMap v (· + 1) (lowerCoeff c)

/-- `F v_j = [j+1] [c-j] v_(j+1)`. -/
theorem opF_vec (c : k) (j : ℕ) :
    Series.endAlgEquiv (opF v c) (vec v j) = lowerCoeff c j • vec v (j + 1) := by
  rw [opF, weightedMap_vec]

variable [IsDomain k]

/-- The three operators satisfy the relations of the quantum group. -/
theorem relations (c : k) : ∀ r ∈ UhB.relators k 1 (.typeA 1), UhB.preEval k
    (fun _ : Fin 1 => opE v) (fun _ => opF v c) (fun _ => opH v c) r = 0 := by
  have h2 : ∀ i j : Fin 1, (CartanDatum.typeA 1).cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim i j, CartanDatum.cartan_diag]
  have hC : (C (2 : k) : k⟦X⟧) = 2 := map_ofNat _ _
  refine UhB.preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · refine end_ext v fun m => ?_
    rw [h2]
    simp only [map_sub, map_mul, map_zsmul, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply]
    rcases m with _ | m
    · simp [opE_vec_zero, opH_vec]
    · simp only [opE_vec_succ, opH_vec, map_smul, ← Int.cast_smul_eq_zsmul k⟦X⟧, ← sub_smul]
      congr 1
      simp [hC]
      ring
  · refine end_ext v fun m => ?_
    rw [h2]
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply, opF_vec, opH_vec, map_smul, ← Int.cast_smul_eq_zsmul k⟦X⟧,
      smul_smul, ← sub_smul, ← neg_smul]
    congr 1
    simp [hC]
    ring
  · refine end_ext v fun m => ?_
    have h3 := UhB.cartanEval_apply_eq_smul (Series.endAlgEquiv (k := k) (V := V)).toAlgHom
      (opH_vec v c m) (UhB.cartanSeries k ((CartanDatum.typeA 1).d i • 1))
    rw [show (CartanDatum.typeA 1).d i = 1 from rfl, one_smul] at h3 ⊢
    rw [← bracket] at h3
    refine Eq.trans ?_ h3.symm
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]
    rcases m with _ | m
    · rw [opE_vec_zero, map_zero, sub_zero, opF_vec, map_smul, opE_vec_succ, lowerCoeff,
        Nat.cast_zero, zero_add, bracket_one, one_mul, sub_zero, mul_zero, sub_zero]
    · simp only [opE_vec_succ, opF_vec, map_smul, ← sub_smul, lowerCoeff_succ_sub]
      simp

/-- The action of the quantum group on `V_ħ`. -/
def rep (c : k) : UhB k (.typeA 1) 1 →ₐ[k⟦X⟧] Hadic.FormalSeries (Module.End k V) :=
  UhB.lift k (.typeA 1) 1 _ _ _ (relations v c)

/-- The module `V_ħ`. -/
def verma (c : k) : Hadic.TopologicallyFreeModule k (UhB k (.typeA 1) 1) where
  V := V
  free := Module.Free.of_basis v
  ρ := rep v c

/-- The action of the completed tensor square of the quantum group on that of `V_ħ`. -/
def act (c : k) : Hadic.completedTensor k (UhB k (.typeA 1) 1) (UhB k (.typeA 1) 1) →ₐ[k⟦X⟧]
    Module.End k⟦X⟧ (Series (V ⊗[k] V)) :=
  (Series.endAlgEquiv (k := k) (V := V ⊗[k] V)).toAlgHom.comp
    ((verma v c).tensorAction (verma v c))

omit [IsDomain k] in
/-- `x ⊗ y` sends `m ⊗ n` to `x m ⊗ y n`. -/
theorem endAlgEquiv_tensorAction_tmul
    (M N : Hadic.TopologicallyFreeModule k (UhB k (.typeA 1) 1))
    (x y : UhB k (.typeA 1) 1) (m : Series M.V) (n : Series N.V) :
    Series.endAlgEquiv (M.tensorAction N (Hadic.tmul k x y)) (Series.tmul k m n) =
      Series.tmul k (Series.endAlgEquiv (M.ρ x) m) (Series.endAlgEquiv (N.ρ y) n) := by
  rw [Hadic.TopologicallyFreeModule.tensorAction_tmul]
  exact Series.endEquiv_rTensor_mul_lTensor_tmul _ _ m n

/-- `x ⊗ y` sends `m ⊗ n` to `x m ⊗ y n`. -/
theorem act_tmul (c : k) (x y : UhB k (.typeA 1) 1) (m n : Series V) :
    act v c (Hadic.tmul k x y) (Series.tmul k m n) =
      Series.tmul k (Series.endAlgEquiv (rep v c x) m) (Series.endAlgEquiv (rep v c y) n) :=
  endAlgEquiv_tensorAction_tmul (verma v c) (verma v c) x y m n

/-- `E^n v_a = v_(a-n)`, or zero for `a < n`. -/
theorem map_E_pow_vec (c : k) (n a : ℕ) :
    Series.endAlgEquiv (rep v c (UhB.E k (.typeA 1) 1 0 ^ n)) (vec v a) =
      if n ≤ a then vec v (a - n) else 0 := by
  have h : rep v c (UhB.E k (.typeA 1) 1 0) = opE v := UhB.lift_E _ _ _ (relations v c) 0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, ih, h]
    split_ifs with h1 h2 h2
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [show n + 1 + m - n = m + 1 by omega, opE_vec_succ, Nat.add_sub_cancel_left]
    · rw [show a - n = 0 by omega, opE_vec_zero]
    · omega
    · rw [map_zero]

/-- `F^n v_b` is a multiple of `v_(b+n)`. -/
theorem map_F_pow_vec (c : k) (n b : ℕ) :
    Series.endAlgEquiv (rep v c (UhB.F k (.typeA 1) 1 0 ^ n)) (vec v b) =
      (∏ i ∈ Finset.range n, lowerCoeff c (b + i)) • vec v (b + n) := by
  have h : rep v c (UhB.F k (.typeA 1) 1 0) = opF v c := UhB.lift_F _ _ _ (relations v c) 0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, ih, h, map_smul, opF_vec, smul_smul,
      Finset.prod_range_succ, add_assoc]

/-- `H v_a = (c - 2a) v_a`. -/
theorem map_H_vec (c : k) (a : ℕ) :
    Series.endAlgEquiv (rep v c (UhB.H k (.typeA 1) 1 0)) (vec v a) =
      (C (c - 2 * a) : k⟦X⟧) • vec v a := by
  rw [show rep v c (UhB.H k (.typeA 1) 1 0) = opH v c from UhB.lift_H _ _ _ (relations v c) 0,
    opH_vec]

/-- The scalar by which the `n`-th term of the series sends `v_a ⊗ v_b` to `v_(a-n) ⊗ v_(b+n)`. -/
def termCoeff (c : k) (n b : ℕ) : k⟦X⟧ :=
  (expUnit (1 : k) : k⟦X⟧) ^ (n * (n - 1) / 2) *
    ((expUnit (1 : k) : k⟦X⟧) - ((expUnit (1 : k))⁻¹ : k⟦X⟧ˣ)) ^ n *
      Ring.inverse (QuantumGroup.qFactorial (expUnit (1 : k)) n) *
        ∏ i ∈ Finset.range n, lowerCoeff c (b + i)

/-- The value of the `n`-th term of the series on `v_a ⊗ v_b`. -/
theorem act_term (c : k) (n a b : ℕ) :
    act v c (RankOneRMatrix.term k n) (Series.tmul k (vec v a) (vec v b)) =
      if n ≤ a then termCoeff c n b • Series.tmul k (vec v (a - n)) (vec v (b + n)) else 0 := by
  have h1 : UhB.q k 1 = expUnit (1 : k) := by rw [expUnit, map_one]
  rw [RankOneRMatrix.term, map_smul, LinearMap.smul_apply, act_tmul, map_E_pow_vec, map_F_pow_vec,
    h1, Series.tmul_smul, smul_smul, ← termCoeff]
  split_ifs
  · rfl
  · rw [Series.tmul_eq_ofHom_mk_flip, map_zero]
    exact smul_zero (A := Series (V ⊗[k] V)) (termCoeff c n b)

/-- The half of an element of `k`. -/
def half (a : k) : k :=
  algebraMap ℚ k 2⁻¹ * a

/-- The value of `e^{ħ (H ⊗ H) / 2}` on `v_a ⊗ v_b`. -/
theorem act_exp (c : k) (a b : ℕ) :
    act v c (Hadic.exp k ((X * C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
        Hadic.tmul k (UhB.H k (.typeA 1) 1 0) (UhB.H k (.typeA 1) 1 0)))
          (Series.tmul k (vec v a) (vec v b)) =
      (expUnit (half ((c - 2 * a) * (c - 2 * b))) : k⟦X⟧) •
        Series.tmul k (vec v a) (vec v b) := by
  have h : act v c ((X * C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
      Hadic.tmul k (UhB.H k (.typeA 1) 1 0) (UhB.H k (.typeA 1) 1 0))
        (Series.tmul k (vec v a) (vec v b)) =
      (C (half ((c - 2 * a) * (c - 2 * b))) * X : k⟦X⟧) •
        Series.tmul k (vec v a) (vec v b) := by
    rw [map_smul, LinearMap.smul_apply, act_tmul, map_H_vec, map_H_vec, Series.smul_tmul,
      Series.tmul_smul, smul_smul, smul_smul]
    congr 1
    rw [half, map_mul, map_mul]
    ring
  rw [expUnit_val]
  exact Hadic.exp_apply_eq_smul (act v c) ⟨_, mul_smul _ _ _⟩ (by simp) h

/-- The operator of the source, `v ⊗ w ↦ e^{-ħ λ² / 2} T (R (v ⊗ w))`. -/
def braiding (c : k) : Module.End k⟦X⟧ (Series (V ⊗[k] V)) :=
  (expUnit (-half (c ^ 2)) : k⟦X⟧) •
    (Series.ofHom (FormalHom.const (TensorProduct.comm k V V).toLinearMap) ∘ₗ
      act v c (Hadic.exp k ((X * C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
        Hadic.tmul k (UhB.H k (.typeA 1) 1 0) (UhB.H k (.typeA 1) 1 0)) *
          Hadic.tsum k (RankOneRMatrix.term k)))

omit [Algebra ℚ k] [IsDomain k] in
/-- The flip sends `m ⊗ n` to `n ⊗ m`. -/
theorem flip_tmul (m n : Series V) :
    Series.ofHom (FormalHom.const (TensorProduct.comm k V V).toLinearMap) (Series.tmul k m n) =
      Series.tmul k n m := by
  refine Series.ext (funext fun i => ?_)
  rw [Series.coeff_ofHom, applySeries_const]
  change TensorProduct.comm k V V ((Series.tmul k m n).coeff i) = _
  rw [Series.coeff_tmul, Series.coeff_tmul, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  rfl

/-- The value of the series on `v_a ⊗ v_b`, a finite sum. -/
theorem act_tsum (c : k) (a b : ℕ) :
    act v c (Hadic.tsum k (RankOneRMatrix.term k)) (Series.tmul k (vec v a) (vec v b)) =
      ∑ n ∈ Finset.range (a + 1),
        termCoeff c n b • Series.tmul k (vec v (a - n)) (vec v (b + n)) := by
  have h := (RankOneRMatrix.hasSum_series k).map_eq_sum_range k
    (LinearMap.applyₗ (Series.tmul k (vec v a) (vec v b)) ∘ₗ (act v c).toLinearMap) (a + 1)
    fun m hm => by
      change act v c (RankOneRMatrix.term k m) _ = 0
      rw [act_term, if_neg (by omega)]
  refine h.trans (Finset.sum_congr rfl fun n hn => ?_)
  change act v c (RankOneRMatrix.term k n) _ = _
  rw [act_term, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]

/-- The value of the operator of the source on `v_a ⊗ v_b`. -/
theorem braiding_tmul (c : k) (a b : ℕ) : braiding v c (Series.tmul k (vec v a) (vec v b)) =
    ∑ n ∈ Finset.range (a + 1),
      ((expUnit (-(c * (a + b)) + 2 * ((a - n : ℕ) * (b + n : ℕ))) : k⟦X⟧) * termCoeff c n b) •
        Series.tmul k (vec v (b + n)) (vec v (a - n)) := by
  rw [braiding, LinearMap.smul_apply, LinearMap.comp_apply, map_mul, Module.End.mul_apply,
    act_tsum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_smul, act_exp, map_smul, map_smul, flip_tmul, smul_smul, smul_smul, mul_comm,
    mul_left_comm, ← mul_assoc]
  congr 2
  rw [← Units.val_mul, ← expUnit_add]
  congr 2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h2 : algebraMap ℚ k 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [Nat.add_sub_cancel_left, half, half]
  push_cast
  linear_combination (2 * m * (b + n) - c * (m + b + n)) * h2

omit [Algebra ℚ k] [IsDomain k] in
/-- `v_i ⊗ v_j` is the constant series of the basis vector of index `(i, j)`. -/
theorem tmul_vec (i j : ℕ) :
    Series.tmul k (vec v i) (vec v j) = Series.mk (Pi.single 0 (v.tensorProduct v (i, j))) := by
  refine Series.ext (funext fun n => ?_)
  rw [Series.coeff_tmul, vec, vec, Series.coeff_mk, Series.coeff_mk, Series.coeff_mk,
    Module.Basis.tensorProduct_apply]
  rcases n with _ | n
  · simp
  · rw [Pi.single_eq_of_ne n.succ_ne_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [Pi.single_eq_of_ne (i := (0 : ℕ)) (i' := p.2) (by omega), TensorProduct.tmul_zero]
    · rw [Pi.single_eq_of_ne (i := (0 : ℕ)) (i' := p.1) (by omega), TensorProduct.zero_tmul]

section Field

variable {K : Type*} [Field K] {φ : k⟦X⟧ →+* K} (hφ : Function.Injective φ)

include hφ

/-- The image of `[n]` in `K`. -/
theorem map_bracket (n : ℕ) :
    φ (bracket (n : k)) =
      QuantumGroup.qInt (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k))) n := by
  have h := congrArg φ (sub_mul_bracket (n : k))
  have h1 : expUnit (n : k) = expUnit 1 ^ n := by rw [← expUnit_natCast_mul, mul_one]
  refine mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 expUnit_one_sub_inv_ne_zero) ?_
  have h2 := sub_inv_mul_qInt (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k))) n
  rw [zpow_neg, zpow_natCast, ← map_pow, ← map_inv, ← map_inv] at h2
  rw [← map_mul, h, h1, map_sub, map_sub]
  exact h2.symm

/-- The image in `K` of the scalar by which `F` acts on `v_j`. -/
theorem map_lowerCoeff (c : k) (j : ℕ) :
    φ (lowerCoeff c j) = QuantumGroup.GenericVerma.lowerCoeff
      (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k))) (Units.map (φ : k⟦X⟧ →* K) (expUnit c)) j := by
  have hu : ∀ u : k⟦X⟧ˣ, φ ((u : k⟦X⟧) - (u⁻¹ : k⟦X⟧ˣ)) =
      (Units.map (φ : k⟦X⟧ →* K) u : K) - ((Units.map (φ : k⟦X⟧ →* K) u)⁻¹ : Kˣ) :=
    fun u => map_sub φ _ _
  have hd := (map_ne_zero_iff φ hφ).2 (expUnit_one_sub_inv_ne_zero (k := k))
  have h := congrArg φ (sub_mul_bracket (c - j))
  have hj : expUnit (c - j) = expUnit c * expUnit 1 ^ (-(j : ℤ)) := by
    rw [sub_eq_add_neg, expUnit_add, expUnit_neg, ← mul_one (j : k), expUnit_natCast_mul, zpow_neg,
      zpow_natCast]
  rw [hu] at hd
  rw [map_mul, hu, hu, hj, map_mul, map_zpow, mul_inv, zpow_neg, inv_inv, ← zpow_neg, Units.val_mul,
    Units.val_mul] at h
  rw [lowerCoeff, map_mul, ← Nat.cast_succ, map_bracket hφ, QuantumGroup.GenericVerma.lowerCoeff,
    ← h, mul_div_assoc, mul_div_cancel_left₀ _ hd, Nat.cast_succ]

/-- The image in `K` of the scalar of the `n`-th term. -/
theorem map_termCoeff (c : k) (n b : ℕ) :
    φ (termCoeff c n b) =
      (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k)) : K) ^ (n * (n - 1) / 2) *
        ((Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k)) : K) -
          ((Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k)))⁻¹ : Kˣ)) ^ n /
            QuantumGroup.qFactorial (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k))) n *
              ∏ i ∈ Finset.range n, QuantumGroup.GenericVerma.lowerCoeff
                (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k)))
                  (Units.map (φ : k⟦X⟧ →* K) (expUnit c)) (b + i) := by
  have h1 : IsUnit (QuantumGroup.qFactorial (expUnit (1 : k)) n) := by
    have h := UhB.isUnit_qFactorial_q_pow k (C (1 : k)) 1 n
    rwa [pow_one] at h
  have h2 : φ (Ring.inverse (QuantumGroup.qFactorial (expUnit (1 : k)) n)) =
      (QuantumGroup.qFactorial (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k))) n)⁻¹ := by
    rw [← map_qFactorial]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Ring.inverse_mul_cancel _ h1, map_one])
  rw [termCoeff, map_mul, map_mul, map_mul, map_pow, map_pow, map_sub, h2, map_prod, div_eq_mul_inv]
  simp only [map_lowerCoeff hφ]
  rfl

/-- The matrix coefficients of the braiding of the library, for the images `q` and `s` of `e^ħ` and
`e^{ħ c}` in a field that contains `k⟦ħ⟧`, are those of the operator of the source. -/
theorem braiding_repr (c : k) (a b : ℕ) (p : ℕ × ℕ) :
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).repr
        (QuantumGroup.GenericVerma.braiding (Units.map (φ : k⟦X⟧ →* K) (expUnit (1 : k)))
          (Units.map (φ : k⟦X⟧ →* K) (expUnit c))
            (Finsupp.single a 1 ⊗ₜ[K] Finsupp.single b 1)) p =
      φ (Series.coord (v.tensorProduct v)
        (braiding v c (Series.tmul k (vec v a) (vec v b))) p) := by
  rw [braiding_tmul, map_sum, Finset.sum_apply, map_sum, QuantumGroup.GenericVerma.braiding,
    LinearMap.comp_apply, LinearMap.comp_apply, QuantumGroup.GenericVerma.quasiR_single, map_sum,
    map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have he : Finsupp.single (b + n) (1 : K) ⊗ₜ[K] Finsupp.single (a - n) (1 : K) =
      Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne (b + n, a - n) := by
    simp [Module.Basis.tensorProduct_apply]
  rw [QuantumGroup.GenericVerma.rep_E_pow_single hn', QuantumGroup.GenericVerma.rep_F_pow_single]
  simp only [map_smul, TensorProduct.tmul_smul, QuantumGroup.GenericVerma.cartanFactor_single,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, smul_smul, tmul_vec, Series.coord_single, he,
    Module.Basis.repr_self, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    map_termCoeff hφ]
  have h1 : expUnit (-(c * (a + b)) + 2 * ((a - n : ℕ) * (b + n : ℕ))) =
      (expUnit c)⁻¹ ^ (a - n + (b + n)) * expUnit 1 ^ (2 * (a - n) * (b + n)) := by
    rw [expUnit_add, expUnit_neg, show a - n + (b + n) = a + b by omega, inv_pow,
      ← expUnit_natCast_mul, ← expUnit_natCast_mul, ← Nat.cast_add, mul_comm c, mul_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have h2 : Finsupp.single (b + n, a - n) (1 : K) p =
      φ (Pi.single (M := fun _ => k⟦X⟧) (b + n, a - n) 1 p) := by
    by_cases h : p = (b + n, a - n)
    · rw [h, Finsupp.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Finsupp.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  rw [h1, h2, mul_comm (φ _) (_ * _), Units.val_mul, map_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_pow, map_pow]
  rfl

end Field

end Checks.GenericVerma

end
