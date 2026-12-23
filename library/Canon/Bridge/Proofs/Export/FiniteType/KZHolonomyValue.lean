import Canon.Bridge.Proofs.KZ.Phi
import Canon.Export.FiniteType.KZHolonomy
import Canon.Lemmas.Export.FiniteType.KZHolonomyUnique

/-!
# The associator is the holonomy at elements of a nilpotent ideal

Series in two letters are evaluated at two elements of a nilpotent ideal through the operators on
short words; the normalised solutions of the formal equation give normalised solutions on the
interval, so the truncated value of the associator is the renormalised holonomy.

## Main results

* `Export.isKZHolonomy_sum_coeff_eval`
-/

noncomputable section

open Filter Set

open scoped Topology

namespace Export

open Canon.FiniteType.KZ (WordOperator ShortWord letterOperator wordValue lengthRaising)
open Bridge.KZ (polyValue seriesValue)

local instance shortWordFintypeKZ (N : ℕ) : Fintype (ShortWord N) :=
  (List.finite_length_lt (Fin 2) N).fintype

variable {A : Type*} [Ring A] [Algebra ℂ A] {N : ℕ} {a b : A}

/-- The linear map that reads an operator on short words as a value at two elements. -/
def shortValue (N : ℕ) (a b : A) : WordOperator N →ₗ[ℂ] A :=
  ∑ w : ShortWord N, (wordValue N w.1).toLinearMap.smulRight (w.1.map ![a, b]).prod

omit [Algebra ℂ A] in
/-- A product of elements of an ideal lies in the power given by its length. -/
theorem prod_map_mem_pow {I : Ideal A} [I.IsTwoSided] (ha : a ∈ I) (hb : b ∈ I)
    (l : List (Fin 2)) : (l.map ![a, b]).prod ∈ I ^ l.length := by
  induction l with
  | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (by fin_cases i <;> assumption) ih

variable (hz : ∀ l : List (Fin 2), N ≤ l.length → (l.map ![a, b]).prod = 0)
include hz

/-- The value at a polynomial of its operator is its value at the two elements. -/
theorem shortValue_polyValue (p : FreeAlgebra ℂ (Fin 2)) :
    shortValue N a b (polyValue N p) = FreeAlgebra.lift ℂ ![a, b] p := by
  classical
  refine DFunLike.congr_fun (F := FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] A)
    (f := shortValue N a b ∘ₗ (polyValue N).toLinearMap)
    (g := (FreeAlgebra.lift ℂ ![a, b]).toLinearMap)
    ((FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).ext fun v => ?_) p
  have hv : FreeAlgebra.lift ℂ ![a, b] (FreeAlgebra.basisFreeMonoid ℂ (Fin 2) v) =
      (v.toList.map ![a, b]).prod := by
    rw [FreeAlgebra.basisFreeMonoid_apply]
    induction v using FreeMonoid.recOn with
    | one => simp
    | of_mul x w hw => simp [FreeMonoid.toList_mul, ← hw]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hv, shortValue,
    LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe]
  rw [Finset.sum_congr rfl fun w _ => by rw [Bridge.KZ.wordValue_polyValue N w.2,
    Module.Basis.repr_self, Finsupp.single_apply]]
  by_cases h : v.toList.length < N
  · rw [Fintype.sum_eq_single ⟨v.toList, h⟩ fun w hw => by
      rw [if_neg fun (e : v = FreeMonoid.ofList w.1) =>
        hw (Subtype.ext (congrArg FreeMonoid.toList e).symm), zero_smul]]
    simp
  · rw [hz _ (not_lt.1 h)]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [if_neg fun (e : v = FreeMonoid.ofList w.1) => h (by
      rw [e, FreeMonoid.toList_ofList]; exact w.2), zero_smul]

/-- The value of a series is the sum of the values of its terms of degree below `N`. -/
theorem shortValue_seriesValue (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    shortValue N a b (seriesValue N x) =
      ∑ d ∈ Finset.range N, FreeAlgebra.lift ℂ ![a, b] (GradedCompletion.component _ d x) := by
  simp [Bridge.KZ.seriesValue_apply, shortValue_polyValue hz]

/-- The values are multiplicative. -/
theorem shortValue_seriesValue_mul (x y : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    shortValue N a b (seriesValue N (x * y)) =
      shortValue N a b (seriesValue N x) * shortValue N a b (seriesValue N y) := by
  rw [Bridge.KZ.seriesValue_mul, Bridge.KZ.seriesValue_apply, Bridge.KZ.seriesValue_apply,
    ← map_sum, ← map_sum, ← map_mul, shortValue_polyValue hz, shortValue_polyValue hz,
    shortValue_polyValue hz, map_mul]

/-- A letter is read as its element. -/
theorem shortValue_seriesValue_gen (i : Fin 2) (hN : 1 < N) :
    shortValue N a b (seriesValue N (_root_.KZ.gen i)) = ![a, b] i := by
  rw [shortValue_seriesValue hz, Finset.sum_eq_single 1 (fun d _ hd => by
      rw [_root_.KZ.gen, GradedCompletion.component_ofHomogeneous, if_neg hd, map_zero])
    (fun h => absurd (Finset.mem_range.2 hN) h)]
  rw [_root_.KZ.gen, GradedCompletion.component_ofHomogeneous, if_pos rfl]
  simp

/-- One is read as one. -/
theorem shortValue_one : shortValue N a b 1 = 1 := by
  rw [← map_one (polyValue N), shortValue_polyValue hz, map_one]

/-- The exponential of a multiple of a letter is read as the finite exponential. -/
theorem shortValue_seriesValue_exp (i : Fin 2) (c : ℂ) :
    shortValue N a b (seriesValue N (GradedCompletion.exp (c • _root_.KZ.gen i))) =
      ∑ k ∈ Finset.range N, (c ^ k / (k.factorial : ℂ)) • ![a, b] i ^ k := by
  rw [shortValue_seriesValue hz]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [_root_.KZ.gen, ← map_smul, GradedCompletion.component_exp_ofHomogeneous_one]
  simp only [Submodule.coe_smul, map_smul, map_pow, FreeAlgebra.lift_ι_apply]
  rw [smul_pow, smul_smul]
  congr 1
  simp [div_eq_inv_mul]

/-- A power `t ^ (-c)` is the value of the exponential of `-log t` times the letter. -/
theorem logPower_neg_eq (i : Fin 2) (t : ℝ) :
    logPower (-![a, b] i) t =
      shortValue N a b (seriesValue N
        (GradedCompletion.exp ((-(Real.log t : ℂ)) • _root_.KZ.gen i))) := by
  have h0 : ![a, b] i ^ N = 0 := by simpa using hz (List.replicate N i) (by simp)
  have hn : (-![a, b] i) ^ N = 0 := by rw [neg_pow, h0, mul_zero]
  rw [shortValue_seriesValue_exp hz, logPower]
  have hle : nilpotencyClass (-![a, b] i) ≤ N := Nat.sInf_le hn
  rw [Finset.sum_subset (Finset.range_subset_range.2 hle) fun k _ hk => by
    rw [pow_eq_zero_of_le (not_lt.1 fun h => hk (Finset.mem_range.2 h))
      (pow_nilpotencyClass ⟨N, hn⟩), smul_zero]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← neg_one_smul ℂ (![a, b] i), smul_pow, smul_smul]
  congr 1
  rw [neg_pow (Real.log t : ℂ)]
  ring

omit hz

/-- **The holonomy exists and is the truncated value of the associator.** -/
theorem isKZHolonomy_sum_coeff_eval {I : Ideal A} [I.IsTwoSided] {m : ℕ} (hI : I ^ (m + 1) = ⊥)
    (ha : a ∈ I) (hb : b ∈ I) :
    IsKZHolonomy a b
      (∑ n ∈ Finset.range (m + 1), PowerSeries.coeff n (Associator.eval _root_.KZ.phi a b)) := by
  classical
  set N := m + 2 with hN
  have hz : ∀ l : List (Fin 2), N ≤ l.length → (l.map ![a, b]).prod = 0 := fun l hl => by
    have h := Ideal.pow_le_pow_right (I := I) (m := m + 1) (by omega : m + 1 ≤ l.length)
      (prod_map_mem_pow ha hb l)
    rwa [hI, Submodule.mem_bot] at h
  have hN1 : 1 < N := by omega
  have hnil : ∀ i : Fin 2, IsNilpotent (![a, b] i) := fun i =>
    ⟨N, by simpa using hz (List.replicate N i) (by simp)⟩
  set S := shortValue N a b with hS
  have hmul : ∀ x y, S (seriesValue N x * seriesValue N y) =
      S (seriesValue N x) * S (seriesValue N y) := fun x y => by
    rw [← Bridge.KZ.seriesValue_mul, hS, shortValue_seriesValue_mul hz]
  set A₀ := letterOperator N 0 with hA₀
  set A₁ := letterOperator N 1 with hA₁
  have h := Canon.FiniteType.KZ.isNilpotentSpace_lengthRaising N
  have h₀ : A₀ ∈ lengthRaising N 1 := Canon.FiniteType.KZ.letterOperator_mem N 0
  have h₁ : A₁ ∈ lengthRaising N 1 := Canon.FiniteType.KZ.letterOperator_mem N 1
  obtain ⟨hG, -⟩ := _root_.KZ.exists_isSolutionAtZero.choose_spec
  obtain ⟨hG', -⟩ := _root_.KZ.exists_isSolutionAtOne.choose_spec
  set G := _root_.KZ.exists_isSolutionAtZero.choose
  set G' := _root_.KZ.exists_isSolutionAtOne.choose
  have e₀ : ∀ t ∈ Ioo (0 : ℝ) 1, Canon.NilpotentODE.kzBase A₀ A₁ t = seriesValue N (G t) :=
    fun t ht => (Bridge.KZ.eqOn_seriesValue_atZero N hG hN1 ht).symm
  have e₁ : ∀ t ∈ Ioo (0 : ℝ) 1,
      Canon.NilpotentODE.kzBase A₁ A₀ (1 - t) = seriesValue N (G' t) := fun t ht => by
    simpa using (Bridge.KZ.eqOn_seriesValue_atOne N hG' hN1
      (⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩ : 1 - t ∈ Ioo (0 : ℝ) 1)).symm
  have hgen : ∀ i, seriesValue N (_root_.KZ.gen i) = letterOperator N i := fun i =>
    Bridge.KZ.seriesValue_gen N i hN1
  have hsol : ∀ (K : ℝ → WordOperator N) (F : ℂ → _),
      (∀ t ∈ Ioo (0 : ℝ) 1, K t = seriesValue N (F t)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt K
        (Canon.NilpotentODE.poleCoeff A₀ (Canon.NilpotentODE.kzRegular A₁) t * K t) t) →
      IsKZSolutionOnUnitInterval a b fun t => S (K t) := by
    intro K F hK hd t ht ℓ
    refine (((LinearMap.toContinuousLinearMap (ℓ ∘ₗ S)).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt t (hd t ht)).congr_deriv ?_
    change ℓ (S _) = ℓ (_ * S _)
    rw [Canon.NilpotentODE.poleCoeff, Canon.NilpotentODE.kzRegular, hA₀, hA₁, ← hgen 0, ← hgen 1,
      ← map_smul, ← map_smul, ← map_add, hK t ht, hmul, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, hS, shortValue_seriesValue_gen hz 0 hN1,
      shortValue_seriesValue_gen hz 1 hN1]
    rfl
  have hlim : ∀ (i : Fin 2) (K : ℝ → WordOperator N) (F : ℝ → _),
      (∀ t ∈ Ioo (0 : ℝ) 1, K t = seriesValue N (F t)) →
      Tendsto (fun t => Canon.NilpotentODE.logExp (-letterOperator N i) t * K t) (𝓝[>] 0) (𝓝 1) →
      ∀ ℓ : Module.Dual ℂ A,
        Tendsto (fun t => ℓ (logPower (-![a, b] i) t * S (K t))) (𝓝[>] 0) (𝓝 (ℓ 1)) := by
    intro i K F hK hd ℓ
    have hc := ((LinearMap.toContinuousLinearMap (ℓ ∘ₗ S)).continuous.tendsto _).comp hd
    change Tendsto (fun t => ℓ (S (Canon.NilpotentODE.logExp (-letterOperator N i) t * K t)))
      (𝓝[>] 0) (𝓝 (ℓ (S 1))) at hc
    rw [hS, shortValue_one hz, ← hS] at hc
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [hK t ht, Canon.NilpotentODE.logExp_neg_eq, ← Bridge.KZ.seriesValue_exp, hmul,
      hS, ← logPower_neg_eq hz i t]
  refine ⟨hnil 0, hnil 1, fun t => S (Canon.NilpotentODE.kzBase A₀ A₁ t),
    fun t => S (Canon.NilpotentODE.kzBase A₁ A₀ (1 - t)),
    hsol _ G e₀ (Canon.NilpotentODE.isTangentialSolution_kzBase h h₀ h₁).1,
    hsol (fun t => Canon.NilpotentODE.kzBase A₁ A₀ (1 - t)) G' e₁
      (Canon.NilpotentODE.isSolutionOn_kzBase_reflect h h₀ h₁),
    hlim 0 _ (fun t => G t) e₀ (Canon.NilpotentODE.isTangentialSolution_kzBase h h₀ h₁).2,
    fun ℓ => ?_, fun t ht => ?_⟩
  · have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 1 0
        (sub_self 1)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => sub_pos.2 (mem_Iio.1 ht)⟩
    simpa [Function.comp_def] using (hlim 1 _ (fun t => G' (1 - (t : ℂ)))
      (fun t ht => (Bridge.KZ.eqOn_seriesValue_atOne N hG' hN1 ht).symm)
      (Canon.NilpotentODE.isTangentialSolution_kzBase h h₁ h₀).2 ℓ).comp hsub
  · simp only
    rw [Canon.NilpotentODE.kzBase_eq_reflect_mul_phi h h₀ h₁ ht,
      ← Bridge.KZ.seriesValue_phi N hN1, e₁ t ht, hmul]
    congr 1
    rw [hS, shortValue_seriesValue hz, hN, Finset.sum_range_succ]
    have hlast : FreeAlgebra.lift ℂ ![a, b]
        (GradedCompletion.component _ (m + 1) _root_.KZ.phi) =
        PowerSeries.coeff (m + 1) (Associator.eval _root_.KZ.phi a b) := by
      simp [Associator.eval, GradedCompletion.component_apply]
    have hzero : PowerSeries.coeff (m + 1) (Associator.eval _root_.KZ.phi a b) = 0 := by
      rw [Bridge.KZ.coeff_eval_phi]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hp := prod_map_mem_pow ha hb (List.ofFn f)
      rw [List.length_ofFn, hI, Submodule.mem_bot, List.map_ofFn] at hp
      exact smul_eq_zero_of_right _ hp
    rw [hlast, hzero, add_zero]
    exact Finset.sum_congr rfl fun d _ => by
      simp [Associator.eval, GradedCompletion.component_apply]

end Export
