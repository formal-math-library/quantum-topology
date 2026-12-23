/-
The R-matrix of the unrolled quantum group of `sl(2)` is determined by its shape.
-/
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.QuantumGroup.UnrolledBraiding

/-!
# Uniqueness of the R-matrix of `U_q^H sl(2)` at `q = exp (π i / r)`

The R-matrix of two weight modules is `q ^ (H ⊗ H / 2) ∑_{n < r} a_n E ^ n ⊗ F ^ n` with explicit
numbers `a_n`. These numbers are the only ones with `a_0 = 1` for which the operator, followed by
the flip, commutes with the action of the quantum group. A single generator, `F`, and a single
module, `V_α` with `α` not an integer, are enough to see this.

## Main results

* `Checks.UnrolledSl2.coeff_eq_of_comm_F`: the numbers `a_n` are forced by the action of `F` on
  `V_α ⊗ V_α`.
* `Checks.UnrolledSl2.eq_rMatrix_of_isRepHom`: a family of operators of the given shape that
  intertwines the tensor products `V ⊗ W` and `W ⊗ V` is the R-matrix.
* `Checks.UnrolledSl2.eq_braiding_hom`: morphisms `V ⊗ W ⟶ W ⊗ V` of the given shape are the
  braiding.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

namespace Checks.UnrolledSl2

variable {r : ℕ}

/-- In the module `V_α`, `α` not an integer, the power `E ^ n` sends the lowest weight vector to a
non-zero multiple of the vector `n` places above it. -/
theorem exists_E_pow_single_last {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) {n : ℕ} (hn : n < r) :
    ∃ c : ℂ, c ≠ 0 ∧ ((typicalModule r α).obj.ρ E ^ n)
      (Pi.single ⟨r - 1, by omega⟩ 1 : Fin r → ℂ) =
        c • (Pi.single ⟨r - 1 - n, by omega⟩ 1 : Fin r → ℂ) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih (by omega)
    have h1 : r - 1 - (n + 1) + 1 < r := by omega
    refine ⟨c * hwCoeff r (α + r - 1) (r - 1 - (n + 1) + 1),
      mul_ne_zero hc (hwCoeff_typical_ne_zero (Or.inl hα) (Nat.succ_pos _) h1), ?_⟩
    have h2 : (⟨r - 1 - n, by omega⟩ : Fin r) = ⟨r - 1 - (n + 1) + 1, h1⟩ :=
      Fin.ext (by simp only; omega)
    rw [pow_succ', Module.End.mul_apply, h, map_smul, mul_smul, h2,
      highestWeightRep_E_single_succ (hwCoeff_cast_self r _) h1]

/-- The difference of an operator `∑ a_n q ^ (H ⊗ H / 2) E ^ n ⊗ F ^ n` and the R-matrix, on
weight vectors. -/
theorem sub_rMatrix_apply_tmul {V W : WeightModuleB r} {a : ℕ → ℂ}
    {T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)} {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w)
    (hT : T (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (a n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w)) :
    (T - WeightModuleB.rMatrix V W) (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      ((a n - WeightModuleB.rCoeff r n) * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w) := by
  rw [LinearMap.sub_apply, hT, WeightModuleB.rMatrix_apply_tmul hv hw, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sub_smul, ← sub_mul]

/-- **The numbers in the R-matrix are forced.** On `V_α ⊗ V_α`, `α` not an integer, let an
operator send `v ⊗ w`, for weight vectors `v` and `w` of weights `μ` and `ν`, to
`∑_{n < r} a_n q ^ ((μ + 2 n) (ν - 2 n) / 2) E ^ n v ⊗ F ^ n w` with `a_0 = 1`. If the operator
followed by the flip commutes with the action of `F`, then
`a_n = ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2)` for all `n < r`. -/
theorem coeff_eq_of_comm_F {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) {a : ℕ → ℂ} (ha : a 0 = 1)
    {T : Module.End ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ))}
    (hT : ∀ (μ ν : ℂ) (v w : Fin r → ℂ), (typicalModule r α).obj.ρ H v = μ • v →
      (typicalModule r α).obj.ρ H w = ν • w →
        T (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r, (a n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
          (((typicalModule r α).obj.ρ E ^ n) v ⊗ₜ[ℂ] ((typicalModule r α).obj.ρ F ^ n) w))
    (hF : (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ T ∘ₗ
        Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r α).obj.ρ F =
      Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r α).obj.ρ F ∘ₗ
        (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ T) {n : ℕ} (hn : n < r) :
    a n = CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) := by
  change a n = WeightModuleB.rCoeff r n
  have hr : 0 < r := by omega
  have hlast : r - 1 < r := by omega
  -- the difference of the operator and the R-matrix
  let V : WeightModuleB r := typicalModule r α
  let D : Module.End ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) := T - WeightModuleB.rMatrix V V
  let b : ℕ → ℂ := fun n => a n - WeightModuleB.rCoeff r n
  have hD : ∀ (μ ν : ℂ) (v w : Fin r → ℂ), V.obj.ρ H v = μ • v → V.obj.ρ H w = ν • w →
      D (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r, (b n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (V.obj.ρ F ^ n) w) := by
    intro μ ν v w hv hw
    exact sub_rMatrix_apply_tmul (V := V) (W := V) hv hw (hT μ ν v w hv hw)
  have hDF : ∀ x, TensorProduct.comm ℂ _ _ (D (Hopf.tensorRep V.obj.ρ V.obj.ρ F x)) =
      Hopf.tensorRep V.obj.ρ V.obj.ρ F (TensorProduct.comm ℂ _ _ (D x)) := by
    intro x
    have h1 := LinearMap.congr_fun hF x
    have h2 := LinearMap.congr_fun (WeightModuleB.isRepHom_comm_comp_rMatrix V V F) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    simp only [D, LinearMap.sub_apply, map_sub]
    exact congrArg₂ (· - ·) h1 h2
  suffices h : ∀ n, n < r → b n = 0 from sub_eq_zero.mp (h n hn)
  intro n
  induction n with
  | zero => exact fun _ => by simp only [b, ha, WeightModuleB.rCoeff_zero, sub_self]
  | succ m ih =>
    intro hm
    have hbm := ih (by omega)
    -- compare the coefficients of `v_(m+1)` in the first factor, for the lowest weight vector `v`
    -- and the highest weight vector `w`
    let v : Fin r → ℂ := Pi.single ⟨r - 1, hlast⟩ 1
    let w : Fin r → ℂ := Pi.single ⟨0, hr⟩ 1
    let Φ : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
      (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.proj (⟨m + 1, hm⟩ : Fin r)) LinearMap.id
    have hΦ : ∀ x y : Fin r → ℂ, Φ (x ⊗ₜ[ℂ] y) = x ⟨m + 1, hm⟩ • y := fun x y => by simp [Φ]
    obtain ⟨μ, hμ⟩ : ∃ μ, V.obj.ρ H v = μ • v := ⟨_, highestWeightRep_H_single _ _⟩
    obtain ⟨ν, hν⟩ : ∃ ν, V.obj.ρ H w = ν • w := ⟨_, highestWeightRep_H_single _ _⟩
    have hFv : V.obj.ρ F v = 0 := highestWeightRep_F_single_last _ (by omega)
    have hFw : ∀ n, (V.obj.ρ F ^ n) w ⟨m + 1, hm⟩ = if n = m + 1 then 1 else 0 := by
      intro n
      rcases lt_or_ge n r with hn | hn
      · rw [show (V.obj.ρ F ^ n) w = Pi.single ⟨n, hn⟩ 1 from
          highestWeightRep_F_pow_single_zero _ hn, Pi.single_apply]
        simp only [Fin.mk.injEq, eq_comm]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [pow_add, V.F_pow, mul_zero, if_neg (by omega)]
        rfl
    have h1 : Φ (TensorProduct.comm ℂ _ _ (D (Hopf.tensorRep V.obj.ρ V.obj.ρ F (v ⊗ₜ[ℂ] w)))) =
        0 := by
      have h3 : Hopf.tensorRep V.obj.ρ V.obj.ρ F (v ⊗ₜ[ℂ] w) =
          CGP.qPow r (-μ) • (v ⊗ₜ[ℂ] V.obj.ρ F w) := by
        rw [tensorRep_F, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, hFv,
          TensorProduct.zero_tmul, add_zero, V.Kinv_apply hμ, TensorProduct.smul_tmul']
      rw [h3, map_smul, hD μ (ν - 2) v _ hμ (WeightModuleB.H_apply_F hν), map_smul, map_smul,
        map_sum, map_sum, Finset.sum_eq_zero, smul_zero]
      intro n _
      rw [map_smul, map_smul, TensorProduct.comm_tmul, hΦ, ← Module.End.mul_apply, ← pow_succ, hFw]
      by_cases hnm : n = m
      · rw [hnm, hbm, zero_mul, zero_smul]
      · rw [if_neg (by omega), zero_smul, smul_zero]
    have h2 : Φ (Hopf.tensorRep V.obj.ρ V.obj.ρ F (TensorProduct.comm ℂ _ _ (D (v ⊗ₜ[ℂ] w)))) =
        (b (m + 1) * CGP.qPow r ((μ + 2 * (m + 1)) * (ν - 2 * (m + 1)) / 2) *
          CGP.qPow r (-(ν - 2 * (m + 1)))) • V.obj.ρ F ((V.obj.ρ E ^ (m + 1)) v) := by
      have h3 : ∀ n x, Φ (Hopf.tensorRep V.obj.ρ V.obj.ρ F ((V.obj.ρ F ^ n) w ⊗ₜ[ℂ] x)) =
          (if n = m + 1 then CGP.qPow r (-(ν - 2 * n)) else 0) • V.obj.ρ F x +
            (if n = m then (1 : ℂ) else 0) • x := by
        intro n x
        rw [tensorRep_F, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
          V.Kinv_apply (WeightModuleB.H_apply_F_pow hν n), map_add, hΦ, hΦ, Pi.smul_apply, hFw,
          ← Module.End.mul_apply, ← pow_succ', hFw, LinearMap.id_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        simp only [Nat.add_right_cancel_iff]
      rw [hD μ ν v w hμ hν, map_sum, map_sum, map_sum,
        Finset.sum_eq_single_of_mem (m + 1) (Finset.mem_range.mpr hm)]
      · rw [map_smul, map_smul, map_smul, TensorProduct.comm_tmul, h3, if_pos rfl,
          if_neg (by omega), zero_smul, add_zero, smul_smul]
        push_cast
        rfl
      · intro n _ hnm
        rw [map_smul, map_smul, map_smul, TensorProduct.comm_tmul, h3, if_neg hnm, zero_smul,
          zero_add]
        by_cases hnm' : n = m
        · rw [hnm', hbm, zero_mul, zero_smul]
        · rw [if_neg hnm', zero_smul, smul_zero]
    obtain ⟨c, hc, hcv⟩ := exists_E_pow_single_last hα hm
    have h3 : V.obj.ρ F ((V.obj.ρ E ^ (m + 1)) v) ≠ 0 := by
      have h4 : r - 1 - (m + 1) + 1 < r := by omega
      rw [show (V.obj.ρ E ^ (m + 1)) v = _ from hcv, map_smul]
      refine smul_ne_zero hc ?_
      rw [show V.obj.ρ F _ = _ from highestWeightRep_F_single (hwCoeff_cast_self r _) h4]
      exact Pi.single_ne_zero_iff.mpr one_ne_zero
    rw [hDF, h2] at h1
    have h5 := (smul_eq_zero.mp h1).resolve_right h3
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right (CGP.QPow.ne_zero r _))).resolve_right
      (CGP.QPow.ne_zero r _)

/-- **The R-matrix is determined by its shape.** Let operators on the tensor products `V ⊗ W` of
weight modules have the form `q ^ (H ⊗ H / 2) ∑_{n < r} a_n E ^ n ⊗ F ^ n`, with numbers `a_n` that
do not depend on the modules and `a_0 = 1`. If each of them, followed by the flip, is a morphism
`V ⊗ W ⟶ W ⊗ V`, they are the R-matrices. -/
theorem eq_rMatrix_of_isRepHom {a : ℕ → ℂ} (ha : a 0 = 1)
    {T : ∀ V W : WeightModuleB r, Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)}
    (hT : ∀ (V W : WeightModuleB r) (μ ν : ℂ) (v : V.obj.V) (w : W.obj.V),
      V.obj.ρ H v = μ • v → W.obj.ρ H w = ν • w →
        T V W (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
          (a n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
            ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w))
    (hcomm : ∀ V W : WeightModuleB r,
      Hopf.IsRepHom (Hopf.tensorRep V.obj.ρ W.obj.ρ) (Hopf.tensorRep W.obj.ρ V.obj.ρ)
        ((TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ T V W)) :
    T = WeightModuleB.rMatrix := by
  have hα : ∀ m : ℤ, (1 / 2 : ℂ) ≠ m := by
    intro m hm
    have h1 : (1 : ℂ) = ((2 * m : ℤ) : ℂ) := by
      push_cast
      linear_combination 2 * hm
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  have key : ∀ n, n < r → a n = WeightModuleB.rCoeff r n := fun n hn =>
    coeff_eq_of_comm_F hα ha (hT (typicalModule r (1 / 2)) (typicalModule r (1 / 2)))
      (hcomm (typicalModule r (1 / 2)) (typicalModule r (1 / 2)) F) hn
  funext V W
  refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  rw [hT V W μ ν v w hv hw, WeightModuleB.rMatrix_apply_tmul hv hw]
  exact Finset.sum_congr rfl fun n hn => by rw [key n (Finset.mem_range.mp hn)]

/-- **The braiding is determined by its shape.** If morphisms `V ⊗ W ⟶ W ⊗ V` of weight modules
send `v ⊗ w`, for weight vectors `v` and `w` of weights `μ` and `ν`, to
`∑_{n < r} a_n q ^ ((μ + 2 n) (ν - 2 n) / 2) F ^ n w ⊗ E ^ n v`, with numbers `a_n` that do not
depend on the modules and `a_0 = 1`, they are the braiding of the category. -/
theorem eq_braiding_hom [NeZero r] {a : ℕ → ℂ} (ha : a 0 = 1)
    {c : ∀ V W : WeightModuleB r, V ⊗ W ⟶ W ⊗ V}
    (hc : ∀ (V W : WeightModuleB r) (μ ν : ℂ) (v : V.obj.V) (w : W.obj.V),
      V.obj.ρ H v = μ • v → W.obj.ρ H w = ν • w →
        (c V W).hom.1 (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
          (a n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
            ((W.obj.ρ F ^ n) w ⊗ₜ[ℂ] (V.obj.ρ E ^ n) v)) (V W : WeightModuleB r) :
    c V W = (β_ V W).hom := by
  have hflip : ∀ (V W : WeightModuleB r), (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ
      (TensorProduct.comm ℂ W.obj.V V.obj.V).toLinearMap ∘ₗ (c V W).hom.1 = (c V W).hom.1 :=
    fun V W => LinearMap.ext fun x =>
      (TensorProduct.comm ℂ V.obj.V W.obj.V).apply_symm_apply ((c V W).hom.1 x)
  have h1 := eq_rMatrix_of_isRepHom ha
    (T := fun V W => (TensorProduct.comm ℂ W.obj.V V.obj.V).toLinearMap ∘ₗ (c V W).hom.1)
    (fun V W μ ν v w hv hw => by
      rw [LinearMap.comp_apply, hc V W μ ν v w hv hw, map_sum]
      exact Finset.sum_congr rfl fun n _ => map_smul _ _ _)
    fun V W => by rw [hflip]; exact (c V W).hom.2
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  change (c V W).hom.1 = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ
    WeightModuleB.rMatrix V W
  rw [← h1, hflip]

end Checks.UnrolledSl2
