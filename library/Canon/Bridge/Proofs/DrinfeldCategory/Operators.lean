import Canon.Bridge.Proofs.DrinfeldCategory.Tensorator
import Canon.Bridge.Proofs.KZ.Phi
import Canon.Lemmas.DrinfeldCategory.Standard
import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.SeriesOperators

/-!
# The constraints of the Drinfeld category on extended modules

On formal representations a tensor in two copies of the Lie algebra acts by a constant series, so
the associator and the exponential act by series in these constant operators. Their extensions to
formal power series are the adic sums that define the Drinfeld category of weight representations.

## Main results

* `Bridge.FormalRep.isAdicSum_seriesTerm_kzAssociator`
* `Bridge.FormalRep.isAdicSum_expTerm_braid`
-/

noncomputable section

open LinearAlgebraicGroup TopologicallyFreeLieModule UniversalEnvelopingAlgebra

open scoped TensorProduct Matrix.Norms.L2Operator
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Bridge.FormalRep

open Canon (seriesEnd)
open Canon.WeightRepresentation (IsAdicSum seriesTerm expTerm)

attribute [local instance 100] LieRing.ofAssociativeRing

section Triple

variable (U V W : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The extension of a triple tensor product as the triple tensor product of extensions. -/
def tripleDistrib :
    PowerSeries ℂ ⊗[ℂ] (U ⊗[ℂ] (V ⊗[ℂ] W)) ≃ₗ[PowerSeries ℂ]
      ((PowerSeries ℂ ⊗[ℂ] U) ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] V)) ⊗[PowerSeries ℂ]
        (PowerSeries ℂ ⊗[ℂ] W) :=
  (distribBaseChange ℂ (PowerSeries ℂ) U (V ⊗[ℂ] W)).trans
    ((TensorProduct.congr (LinearEquiv.refl _ _) (distribBaseChange ℂ (PowerSeries ℂ) V W)).trans
      (TensorProduct.assoc (PowerSeries ℂ) _ _ _).symm)

variable {U V W}

/-- The value at an extended simple tensor. -/
theorem tripleDistrib_tmul (u : U) (v : V) (w : W) :
    tripleDistrib U V W ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))) =
      (((1 : PowerSeries ℂ) ⊗ₜ[ℂ] u) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v))
        ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] w) := by
  simp [tripleDistrib]

/-- The extension of a map on the first two factors. -/
theorem conj_tripleDistrib_rTensor (a : Module.End ℂ (U ⊗[ℂ] V)) :
    ((distribBaseChange ℂ (PowerSeries ℂ) U V).conj (a.baseChange (PowerSeries ℂ))).rTensor
        (PowerSeries ℂ ⊗[ℂ] W) =
      (tripleDistrib U V W).conj (((TensorProduct.assoc ℂ U V W).conj
        (a.rTensor W)).baseChange (PowerSeries ℂ)) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (tripleDistrib U V W).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | tmul r m =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
      map_smul]
    congr 1
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq, map_add, map_add]
    | tmul u vw =>
      induction vw using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, hp, hq, map_add,
          map_add]
      | tmul v w =>
        rw [tripleDistrib_tmul, LinearMap.rTensor_tmul, LinearMap.baseChange_tmul,
          LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
          TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          show (distribBaseChange ℂ (PowerSeries ℂ) U V).symm
            (((1 : PowerSeries ℂ) ⊗ₜ[ℂ] u) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v)) =
              (1 : PowerSeries ℂ) ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) by simp,
          LinearMap.baseChange_tmul]
        generalize a (u ⊗ₜ[ℂ] v) = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hp, hq]
        | tmul p q => simp [tripleDistrib_tmul]

/-- The extension of a map on the last two factors. -/
theorem conj_tripleDistrib_lTensor (a : Module.End ℂ (V ⊗[ℂ] W)) :
    (TensorProduct.assoc (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] U) (PowerSeries ℂ ⊗[ℂ] V)
        (PowerSeries ℂ ⊗[ℂ] W)).symm.conj
      (((distribBaseChange ℂ (PowerSeries ℂ) V W).conj (a.baseChange (PowerSeries ℂ))).lTensor
        (PowerSeries ℂ ⊗[ℂ] U)) =
      (tripleDistrib U V W).conj ((a.lTensor U).baseChange (PowerSeries ℂ)) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (tripleDistrib U V W).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul r m =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    simp only [map_smul]
    congr 1
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    | tmul u vw =>
      induction vw using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
      | tmul v w =>
        rw [tripleDistrib_tmul, LinearEquiv.symm_symm, TensorProduct.assoc_tmul,
          LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.conj_apply_apply,
          show (distribBaseChange ℂ (PowerSeries ℂ) V W).symm
            (((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] w)) =
              (1 : PowerSeries ℂ) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) by simp,
          LinearMap.baseChange_tmul]
        generalize a (v ⊗ₜ[ℂ] w) = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq =>
          simp only [TensorProduct.tmul_add, map_add, hp, hq]
        | tmul p q => simp [tripleDistrib_tmul]

end Triple

/-- A product of multiples of values. -/
theorem prod_ofFn_smul {S : Type*} [Ring S] [Algebra ℂ S] (c : ℂ) (a : Fin 2 → S) :
    ∀ {m : ℕ} (f : Fin m → Fin 2),
      (List.ofFn fun j => c • a (f j)).prod = c ^ m • ((List.ofFn f).map a).prod
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul c a (fun j => f j.succ), List.ofFn_succ,
      List.map_cons, List.prod_cons, smul_mul_smul_comm, ← pow_succ']

section Constant

/-- An algebra map takes constant series to constant series. -/
theorem mapAlgHom_C {A A' : Type*} [Ring A] [Ring A'] [Algebra ℂ A] [Algebra ℂ A']
    (f : A →ₐ[ℂ] A') (a : A) :
    PowerSeries.mapAlgHom f (PowerSeries.C a) = PowerSeries.C (f a) := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
  rfl

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {X Y Z : TopologicallyFreeLieModule ℂ (lieAlgebra G)}

/-- The constant term of the action of a tensor on two factors. -/
theorem constantCoeff_act₂_legPair (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    PowerSeries.constantCoeff (act₂ X Y (legPair ℂ (lieAlgebra G) 2 0 1 t)) =
      pairOp (classicalAction X) (classicalAction Y) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul a b =>
    rw [constantCoeff_act₂_legPair_tmul, pairOp_tmul]
    exact TensorProduct.ext' fun v w => rfl

/-- A tensor acts on the first two of three factors by a constant series. -/
theorem act₃_legPair_zero_one (hX : IsFormalRep G X) (hY : IsFormalRep G Y)
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    act₃ X Y Z (legPair ℂ (lieAlgebra G) 3 0 1 t) =
      PowerSeries.C ((TensorProduct.assoc ℂ X.V Y.V Z.V).conj
        ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, hs, hs', LinearMap.rTensor_add]
  | tmul a b =>
    rw [legPair_tmul, map_mul, act₃_legι_zero, act₃_legι_one, hX.2.1 a, hY.2.1 b,
      mapAlgHom_C, mapAlgHom_C, mapAlgHom_C, ← map_mul, pairOp_tmul]
    exact congrArg PowerSeries.C (TensorProduct.ext_threefold' fun u v w => rfl)

/-- A tensor acts on the last two of three factors by a constant series. -/
theorem act₃_legPair_one_two (hY : IsFormalRep G Y) (hZ : IsFormalRep G Z)
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    act₃ X Y Z (legPair ℂ (lieAlgebra G) 3 1 2 t) =
      PowerSeries.C ((pairOp (classicalAction Y) (classicalAction Z) t).lTensor X.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, hs, hs', LinearMap.lTensor_add]
  | tmul a b =>
    rw [legPair_tmul, map_mul, act₃_legι_one, act₃_legι_two, hY.2.1 a, hZ.2.1 b,
      mapAlgHom_C, mapAlgHom_C, mapAlgHom_C, mapAlgHom_C, ← map_mul, pairOp_tmul]
    exact congrArg PowerSeries.C (TensorProduct.ext_threefold' fun u v w => rfl)

/-- The coefficients of the action of the associator are the values of the associator's
coefficients at the two constant operators. -/
theorem coeff_actSeries₃_kzAssociator (hX : IsFormalRep G X) (hY : IsFormalRep G Y)
    (hZ : IsFormalRep G Z) (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (m : ℕ) :
    PowerSeries.coeff m (actSeries₃ X Y Z (LieAlgebra.kzAssociator (lieAlgebra G) t)) =
      ∑ f : Fin m → Fin 2,
        (Canon.FiniteType.KZ.coeff (List.ofFn f) / (2 * (Real.pi : ℂ) * Complex.I) ^ m) •
          ((List.ofFn f).map ![(TensorProduct.assoc ℂ X.V Y.V Z.V).conj
              ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V),
            (pairOp (classicalAction Y) (classicalAction Z) t).lTensor X.V]).prod := by
  set A := (TensorProduct.assoc ℂ X.V Y.V Z.V).conj
    ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V)
  set A' := (pairOp (classicalAction Y) (classicalAction Z) t).lTensor X.V
  set c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hC : ∀ (r : ℂ) (a : Module.End ℂ (X.V ⊗[ℂ] (Y.V ⊗[ℂ] Z.V))),
      r • PowerSeries.C a = PowerSeries.C (r • a) := fun r a => by
    ext1 j
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  have hterm : ∀ i, act₃ X Y Z (PowerSeries.coeff i
      (LieAlgebra.kzAssociator (lieAlgebra G) t)) =
      PowerSeries.C (∑ f : Fin i → Fin 2, (Canon.FiniteType.KZ.coeff (List.ofFn f) * c ^ i) •
        ((List.ofFn f).map ![A, A']).prod) := by
    intro i
    rw [LieAlgebra.kzAssociator, Bridge.KZ.coeff_eval_phi, map_sum, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hsm : (fun j => ![c • legPair ℂ (lieAlgebra G) 3 0 1 t,
        c • legPair ℂ (lieAlgebra G) 3 1 2 t] (f j)) = fun j => c •
          ![legPair ℂ (lieAlgebra G) 3 0 1 t, legPair ℂ (lieAlgebra G) 3 1 2 t] (f j) :=
      funext fun j => by generalize f j = a; fin_cases a <;> rfl
    have hfac : ⇑(act₃ X Y Z) ∘
        ![legPair ℂ (lieAlgebra G) 3 0 1 t, legPair ℂ (lieAlgebra G) 3 1 2 t] =
          PowerSeries.C ∘ ![A, A'] := by
      funext a
      fin_cases a
      exacts [act₃_legPair_zero_one hX hY t, act₃_legPair_one_two hY hZ t]
    rw [hsm, prod_ofFn_smul c ![legPair ℂ (lieAlgebra G) 3 0 1 t, legPair ℂ (lieAlgebra G) 3 1 2 t],
      smul_smul, map_smul, map_list_prod, List.map_map, hfac, ← List.map_map, ← map_list_prod, hC]
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.sum_eq_single (m, 0)]
  · refine (congrArg (PowerSeries.coeff 0) (hterm m)).trans ((PowerSeries.coeff_zero_C _).trans ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [inv_pow, ← div_eq_mul_inv]
  · rintro ⟨i, j⟩ hij hne
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext ((add_zero i).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hij)) rfl)
    exact (congrArg (PowerSeries.coeff j) (hterm i)).trans
      ((PowerSeries.coeff_C _ _).trans (if_neg hj))
  · exact fun hm => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero m)) hm

/-- The extension of a multiple is the multiple by a constant series. -/
theorem conj_baseChange_smul {M E : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup E]
    [Module (PowerSeries ℂ) E] (e : PowerSeries ℂ ⊗[ℂ] M ≃ₗ[PowerSeries ℂ] E) (r : ℂ)
    (x : Module.End ℂ M) :
    e.conj ((r • x).baseChange (PowerSeries ℂ)) =
      (PowerSeries.C r : PowerSeries ℂ) • e.conj (x.baseChange (PowerSeries ℂ)) := by
  rw [LinearMap.baseChange_smul, ← IsScalarTower.algebraMap_smul (PowerSeries ℂ) r, map_smul]
  rfl

/-- A part of the KZ series at two extended operators is the extension of a part of the series at
the operators. -/
theorem seriesTerm_kzSeries_conj {M E : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup E]
    [Module (PowerSeries ℂ) E] (e : PowerSeries ℂ ⊗[ℂ] M ≃ₗ[PowerSeries ℂ] E)
    (a a' : Module.End ℂ M) (m : ℕ) :
    seriesTerm Canon.FiniteType.kzSeries (e.conj (a.baseChange (PowerSeries ℂ)))
        (e.conj (a'.baseChange (PowerSeries ℂ))) m =
      e.conj ((∑ f : Fin m → Fin 2,
        (Canon.FiniteType.KZ.coeff (List.ofFn f) / (2 * (Real.pi : ℂ) * Complex.I) ^ m) •
          ((List.ofFn f).map ![a, a']).prod).baseChange (PowerSeries ℂ)) := by
  let π := e.conjRingEquiv.toRingHom.comp
    (Module.End.baseChangeHom ℂ (PowerSeries ℂ) M).toRingHom
  change _ = π _
  rw [seriesTerm, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show π _ = _ from conj_baseChange_smul e _ _]
  change _ = _ • π _
  rw [Canon.FiniteType.kzSeries, Canon.FreeSeries.coeff_ofCoeff, List.length_ofFn, map_list_prod,
    List.map_map]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  fin_cases j <;> rfl

/-- **The action of the associator.** Extended to formal power series, the action of the
Knizhnik–Zamolodchikov associator is the sum of the KZ series at the extended operators. -/
theorem isAdicSum_seriesTerm_kzAssociator (hX : IsFormalRep G X) (hY : IsFormalRep G Y)
    (hZ : IsFormalRep G Z) [Module.Finite ℂ X.V] [Module.Finite ℂ Y.V] [Module.Finite ℂ Z.V]
    {E : Type} [AddCommGroup E] [Module (PowerSeries ℂ) E]
    (e : PowerSeries ℂ ⊗[ℂ] (X.V ⊗[ℂ] (Y.V ⊗[ℂ] Z.V)) ≃ₗ[PowerSeries ℂ] E)
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    IsAdicSum (seriesTerm Canon.FiniteType.kzSeries
        (e.conj (((TensorProduct.assoc ℂ X.V Y.V Z.V).conj
          ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V)).baseChange
            (PowerSeries ℂ)))
        (e.conj (((pairOp (classicalAction Y) (classicalAction Z) t).lTensor X.V).baseChange
          (PowerSeries ℂ))))
      (e.conj (seriesEnd ℂ _
        (actSeries₃ X Y Z (LieAlgebra.kzAssociator (lieAlgebra G) t)))) := by
  convert isAdicSum_seriesEnd e
    (actSeries₃ X Y Z (LieAlgebra.kzAssociator (lieAlgebra G) t)) using 1
  funext m
  rw [coeff_actSeries₃_kzAssociator hX hY hZ, seriesTerm_kzSeries_conj]

/-- **The action of the exponential.** Extended to formal power series, the action of
`exp (ℏ t / 2)` is the sum of the exponential series at half the extended operator. -/
theorem isAdicSum_expTerm_braid (hX : IsFormalRep G X) (hY : IsFormalRep G Y)
    [Module.Finite ℂ X.V] [Module.Finite ℂ Y.V] {E : Type} [AddCommGroup E]
    [Module (PowerSeries ℂ) E] (e : PowerSeries ℂ ⊗[ℂ] (X.V ⊗[ℂ] Y.V) ≃ₗ[PowerSeries ℂ] E)
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    IsAdicSum (expTerm (PowerSeries.C (algebraMap ℚ ℂ (1 / 2)) •
        e.conj ((pairOp (classicalAction X) (classicalAction Y) t).baseChange (PowerSeries ℂ))))
      (e.conj (seriesEnd ℂ _ (actSeries₂ X Y (expHalf ℂ (lieAlgebra G) t)))) := by
  let π := e.conjRingEquiv.toRingHom.comp
    (Module.End.baseChangeHom ℂ (PowerSeries ℂ) (X.V ⊗[ℂ] Y.V)).toRingHom
  convert isAdicSum_seriesEnd e (actSeries₂ X Y (expHalf ℂ (lieAlgebra G) t)) using 1
  funext m
  rw [coeff_actSeries₂_expHalf X Y hX.2.1 hY.2.1, constantCoeff_act₂_legPair, expTerm,
    LinearMap.baseChange_smul, ← IsScalarTower.algebraMap_smul (PowerSeries ℂ) (_ : ℂ), map_smul,
    show (algebraMap ℂ (PowerSeries ℂ)) = PowerSeries.C from rfl, smul_pow, smul_smul, ← map_pow,
    ← map_mul, ← map_pow (algebraMap ℚ ℂ), ← map_mul]
  congr 1
  · congr 2
    rw [one_div, one_div, inv_pow, mul_inv, mul_comm]
  · exact (map_pow π (pairOp (classicalAction X) (classicalAction Y) t) m).symm

end Constant

end Bridge.FormalRep

end
