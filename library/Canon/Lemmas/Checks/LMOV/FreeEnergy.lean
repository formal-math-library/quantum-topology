/-
The free energy of coloured invariants as a logarithm in the variables of the components.
-/
import Canon.Lemmas.Checks.LMOV
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Values
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson

/-!
# The free energy in the variables `x^α`

`LMOV.IsFreeEnergyFamily` is written with an exponential and with series in the power sums.  Liu
and Peng take the logarithm of the series `1 + ∑ W_A ∏ s_(A^α)(x^α)` in sequences of variables
`x^α`.  Both agree, as the power sums are independent in sufficiently many variables.

## Main results

* `Checks.FreeEnergy.eq_of_forall_inVariables`: the independence of the power sums.
* `Checks.FreeEnergy.isFreeEnergyFamily_iff`: the free energy in the variables of the components.
-/

noncomputable section

open Finset MvPolynomial Homfly SymmetricFunction LMOV SymmetricFunctionRing

namespace Checks.FreeEnergy

variable {k N : ℕ}

/-- The product `∏_α s_(A^α)((x^α)^d)` in `N` variables `x^α_1, …, x^α_N` for every component. -/
def schurInVariables (N d : ℕ) (A : Fin k → YoungDiagram) :
    MvPolynomial (Fin k × Fin N) AQField :=
  ∏ α, aeval (fun i => X (α, i) ^ d) (proj N (ofComplete ℚ (schur ℚ (A α))))

/-- The partition function `1 + ∑_(A ≠ 0) W_A ∏_α s_(A^α)(x^α)` in `N` variables for every
component. -/
def chernSimonsSeries (N : ℕ) (W : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries (Fin k × Fin N) AQField :=
  fun n => (if n = 0 then 1 else 0) + ∑ᶠ A : {A : Fin k → YoungDiagram // A ≠ fun _ => ⊥},
    W A * (schurInVariables N 1 A.1).coeff n

/-- The series `∑_(d ≥ 1) ∑_(A ≠ 0) (1/d) f_A(q^d, t^d) ∏_α s_(A^α)((x^α)^d)` in `N` variables for
every component. -/
def freeEnergySeries (N : ℕ) (f : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries (Fin k × Fin N) AQField :=
  fun n => ∑ᶠ (d : {d : ℕ // 1 ≤ d}) (A : {A : Fin k → YoungDiagram // A ≠ fun _ => ⊥}),
    (d : AQField)⁻¹ * AQField.adams d (f A) * (schurInVariables N d A.1).coeff n

/-! ### Power sums in the variables of the components -/

/-- The power sum `p_(m+1)(x^α)` in `N` variables. -/
def powerSumInVariables (N : ℕ) (p : Fin k × ℕ) : MvPolynomial (Fin k × Fin N) AQField :=
  ∑ i, X (p.1, i) ^ (p.2 + 1)

/-- A series in the power sums, written in `N` variables for every component. -/
def inVariables (N : ℕ) (G : MvPowerSeries (Fin k × ℕ) AQField) :
    MvPowerSeries (Fin k × Fin N) AQField :=
  G.subst fun p => (powerSumInVariables N p : MvPowerSeries (Fin k × Fin N) AQField)

/-- The degrees of a monomial in the variables of the components. -/
def componentDegree (n : Fin k × Fin N →₀ ℕ) (α : Fin k) : ℕ := ∑ i, n (α, i)

/-- A product of power sums has only monomials of its own degrees. -/
theorem componentDegree_eq {m : Fin k × ℕ →₀ ℕ} {n : Fin k × Fin N →₀ ℕ}
    (h : (m.prod fun p e => powerSumInVariables N p ^ e).coeff n ≠ 0) :
    componentDegree n = familyDegree m := by
  classical
  funext α
  have hp : ∀ p : Fin k × ℕ, IsWeightedHomogeneous
      (fun q : Fin k × Fin N => if q.1 = α then 1 else 0)
      (powerSumInVariables N p) (if p.1 = α then p.2 + 1 else 0) := fun p => by
    refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    have h := (isWeightedHomogeneous_X AQField
      (fun q : Fin k × Fin N => if q.1 = α then 1 else 0) (p.1, i)).pow (p.2 + 1)
    simpa using h
  have hm := isWeightedHomogeneous_aeval hp
    (isWeightedHomogeneous_monomial (R := AQField) _ m 1 rfl)
  rw [aeval_monomial, map_one, one_mul] at hm
  have e := hm h
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp), Finsupp.weight_apply,
    ← Finsupp.sum_curry_index m (fun β j c => c • if β = α then j + 1 else 0),
    Finsupp.sum_fintype _ _ (by simp), sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)] at e
  simpa [componentDegree, familyDegree, Finsupp.weight_apply, partWeight] using e

/-- The power sums of the components can be substituted in series. -/
theorem hasSubst_powerSumInVariables (N : ℕ) : MvPowerSeries.HasSubst
    fun p : Fin k × ℕ => (powerSumInVariables N p : MvPowerSeries (Fin k × Fin N) AQField) := by
  classical
  have hdeg : ∀ (p : Fin k × ℕ) (n : Fin k × Fin N →₀ ℕ), (powerSumInVariables N p).coeff n ≠ 0 →
      componentDegree n p.1 = p.2 + 1 := fun p n h => by
    rw [componentDegree_eq (m := Finsupp.single p 1) (by simpa using h), familyDegree,
      ← p.eta, Finsupp.curry_single, Finsupp.single_eq_same, Finsupp.weight_single]
    simp [partWeight]
  refine ⟨fun p => ?_, fun n => ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe,
      show (powerSumInVariables N p).coeff 0 = 0 from by_contra fun h => by
        simpa [componentDegree] using hdeg p 0 h]
    exact IsNilpotent.zero
  · refine (univ ×ˢ range (∑ α, componentDegree n α)).finite_toSet.subset fun p hp => ?_
    have h := hdeg p n (by simpa using hp)
    have h' := single_le_sum (fun α _ => Nat.zero_le (componentDegree n α)) (mem_univ p.1)
    simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, mem_range, true_and]
    omega

/-- The coefficients of a series in the power sums, in the variables of the components. -/
theorem coeff_inVariables (G : MvPowerSeries (Fin k × ℕ) AQField) (n : Fin k × Fin N →₀ ℕ) :
    MvPowerSeries.coeff n (inVariables N G) =
      ∑ m ∈ monomialsOfSize (componentDegree n),
        G m * (m.prod fun p e => powerSumInVariables N p ^ e).coeff n := by
  have hc : ∀ m : Fin k × ℕ →₀ ℕ, MvPowerSeries.coeff n (m.prod fun p e =>
      (powerSumInVariables N p : MvPowerSeries (Fin k × Fin N) AQField) ^ e) =
        (m.prod fun p e => powerSumInVariables N p ^ e).coeff n := fun m => by
    rw [← coeff_coe]
    exact congrArg _ ((map_finsuppProd coeToMvPowerSeries.ringHom m _).trans
      (Finsupp.prod_congr fun p _ => map_pow _ _ _)).symm
  rw [inVariables, MvPowerSeries.coeff_subst (hasSubst_powerSumInVariables N),
    finsum_eq_sum_of_support_subset _ (s := monomialsOfSize (componentDegree n))]
  · exact sum_congr rfl fun m _ => by rw [hc]; rfl
  · intro m hm
    rw [mem_coe, mem_monomialsOfSize]
    refine (componentDegree_eq fun h => hm ?_).symm
    simp only
    rw [hc, h, smul_zero]

/-- The substitution of the variables in a product of Schur functions. -/
theorem aeval_schurProduct {d : ℕ} (hd : 0 < d) (A : Fin k → YoungDiagram) :
    aeval (powerSumInVariables N) (schurProduct d A) = schurInVariables N d A := by
  rw [schurProduct, schurInVariables, map_prod]
  refine prod_congr rfl fun α _ => ?_
  have h : schur ℚ (A α) = aeval (fun m => powerSum ℚ (m + 1)) (powerSumExpansion (A α)) :=
    (powerSumEquiv.symm_apply_apply _).symm
  rw [specializePowerSum_eq_aeval]
  conv_rhs => rw [h]
  refine DFunLike.congr_fun (algHom_ext
    (f := ((aeval (powerSumInVariables N)).restrictScalars ℚ).comp
      (aeval fun m => (X (α, d * (m + 1) - 1) : MvPolynomial (Fin k × ℕ) AQField)))
    (g := (aeval fun i => (X (α, i) ^ d : MvPolynomial (Fin k × Fin N) AQField)).comp
      (((proj N).comp (ofComplete ℚ)).comp (aeval fun m => powerSum ℚ (m + 1)))) fun m => ?_)
    (powerSumExpansion (A α))
  have hm : d * (m + 1) - 1 + 1 = d * (m + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hd m.succ_pos)
  simp only [AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
  rw [FurtherTheory.SymmetricLimit.proj_ofComplete_powerSum, psum, map_sum, powerSumInVariables, hm]
  exact sum_congr rfl fun i _ => by simp [pow_mul]

/-- The coefficients of a product of Schur functions, in the variables of the components. -/
theorem sum_coeff_schurProduct {d : ℕ} (hd : 0 < d) (A : Fin k → YoungDiagram)
    (n : Fin k × Fin N →₀ ℕ) :
    ∑ m ∈ monomialsOfSize (componentDegree n),
        (schurProduct d A).coeff m * (m.prod fun p e => powerSumInVariables N p ^ e).coeff n =
      (schurInVariables N d A).coeff n := by
  have h : ((aeval (powerSumInVariables N) (schurProduct d A) : MvPolynomial _ AQField) :
      MvPowerSeries (Fin k × Fin N) AQField) =
        inVariables N (schurProduct d A : MvPowerSeries (Fin k × ℕ) AQField) := by
    rw [inVariables, MvPowerSeries.subst_coe]
    simpa using comp_aeval_apply (f := powerSumInVariables N)
      (coeToMvPowerSeries.algHom (σ := Fin k × Fin N) (R := AQField) AQField) (schurProduct d A)
  rw [← aeval_schurProduct hd, ← coeff_coe, h, coeff_inVariables]
  rfl

/-- The products of Schur functions in the powers `(x^α)^d` have only monomials of their degrees. -/
theorem componentDegree_eq_mul {d : ℕ} (hd : 0 < d) {A : Fin k → YoungDiagram}
    {n : Fin k × Fin N →₀ ℕ} (h : (schurInVariables N d A).coeff n ≠ 0) (α : Fin k) :
    componentDegree n α = d * (A α).card := by
  rw [← sum_coeff_schurProduct hd] at h
  obtain ⟨m, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← mem_monomialsOfSize.1 hm,
    eq_mul_card_of_coeff_schurProduct_ne_zero hd (left_ne_zero_of_mul hne)]

/-- The product for the empty tuple is `1`. -/
theorem schurInVariables_bot (N d : ℕ) :
    schurInVariables N d (fun _ : Fin k => (⊥ : YoungDiagram)) = 1 := by
  refine prod_eq_one fun α _ => ?_
  have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) :=
    ⟨fun i => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)⟩
  rw [show schur ℚ (⊥ : YoungDiagram) = 1 from Matrix.det_isEmpty, map_one, map_one, map_one]

/-- A sum over the tuples other than the empty one. -/
theorem finsum_ne_bot {d : ℕ} (hd : 0 < d) (c : (Fin k → YoungDiagram) → AQField)
    (n : Fin k × Fin N →₀ ℕ) :
    c (fun _ => ⊥) * (if n = 0 then 1 else 0) +
        ∑ᶠ A : {A : Fin k → YoungDiagram // A ≠ fun _ => ⊥},
          c A * (schurInVariables N d A.1).coeff n =
      ∑ A ∈ tuplesOfSize (fun α => componentDegree n α / d),
        c A * (schurInVariables N d A).coeff n := by
  classical
  have hs : Function.support (fun A => c A * (schurInVariables N d A).coeff n) ⊆
      tuplesOfSize fun α => componentDegree n α / d := fun A hA => by
    rw [mem_coe, mem_tuplesOfSize]
    intro α
    rw [componentDegree_eq_mul hd (right_ne_zero_of_mul hA), Nat.mul_div_cancel_left _ hd]
  rw [← finsum_eq_sum_of_support_subset _ hs,
    ← add_finsum_cond_ne (fun _ => ⊥) ((finite_toSet _).subset hs), schurInVariables_bot, coeff_one,
    finsum_subtype_eq_finsum_cond (f := fun A => c A * (schurInVariables N d A).coeff n)
      fun A => A ≠ fun _ => ⊥]
  simp only [eq_comm]

/-- **The partition function in the variables of the components.** -/
theorem inVariables_partitionFunction {W : (Fin k → YoungDiagram) → AQField}
    (hW : W (fun _ => ⊥) = 1) : inVariables N (partitionFunction W) = chernSimonsSeries N W := by
  ext n
  have h := finsum_ne_bot one_pos W n
  rw [hW, one_mul] at h
  simp only [Nat.div_one] at h
  rw [coeff_inVariables, MvPowerSeries.coeff_apply, chernSimonsSeries, h]
  rw [sum_congr rfl fun m hm => show _ = ∑ A ∈ tuplesOfSize (componentDegree n),
      W A * ((schurProduct 1 A).coeff m *
        (m.prod fun p e => powerSumInVariables N p ^ e).coeff n) by
    rw [partitionFunction_apply, mem_monomialsOfSize.1 hm, sum_mul]
    exact sum_congr rfl fun A _ => by rw [coeff_schurProduct_one, mul_assoc], sum_comm]
  exact sum_congr rfl fun A _ => by rw [← mul_sum, sum_coeff_schurProduct one_pos]

/-- The plethystic sum in the variables of the components. -/
theorem inVariables_plethysticSum {f : (Fin k → YoungDiagram) → AQField}
    (hf : f (fun _ => ⊥) = 0) : inVariables N (plethysticSum f) = freeEnergySeries N f := by
  classical
  ext n
  set D := componentDegree n with hD
  have hsum : ∀ m ∈ monomialsOfSize D, plethysticSum f m = ∑ d ∈ Icc 1 (∑ α, D α),
      ∑ A ∈ tuplesOfSize fun α => D α / d,
        (d : AQField)⁻¹ * AQField.adams d (f A) * (schurProduct d A).coeff m := fun m hm => by
    rw [plethysticSum_apply hf, plethysticRest, mem_monomialsOfSize.1 hm]
    rcases Nat.eq_zero_or_pos (∑ α, D α) with h0 | h0
    · have hD0 : D = fun _ => 0 := funext fun α => (sum_eq_zero_iff.1 h0) α (mem_univ α)
      rw [h0, hD0, tuplesOfSize_zero]
      simp [hf]
    · rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ ∑ α, D α from h0), sum_insert (by simp)]
      refine congrArg₂ _ ?_ rfl
      simp only [Nat.div_one, Nat.cast_one, inv_one, one_mul, QuiverSeries.adams_one,
        coeff_schurProduct_one]
  have hterm : ∀ d : ℕ, 1 ≤ d → ∑ᶠ A : {A : Fin k → YoungDiagram // A ≠ fun _ => ⊥},
      (d : AQField)⁻¹ * AQField.adams d (f A) * (schurInVariables N d A.1).coeff n =
        ∑ A ∈ tuplesOfSize fun α => D α / d,
          (d : AQField)⁻¹ * AQField.adams d (f A) * (schurInVariables N d A).coeff n :=
    fun d hd => by
      rw [← finsum_ne_bot hd (fun A => (d : AQField)⁻¹ * AQField.adams d (f A)) n, hf, map_zero,
        mul_zero, zero_mul, zero_add]
  rw [coeff_inVariables, MvPowerSeries.coeff_apply, freeEnergySeries, ← hD,
    finsum_congr fun d : {d : ℕ // 1 ≤ d} => hterm d d.2,
    finsum_subtype_eq_finsum_cond (f := fun d => ∑ A ∈ tuplesOfSize fun α => D α / d,
      (d : AQField)⁻¹ * AQField.adams d (f A) * (schurInVariables N d A).coeff n) fun d => 1 ≤ d,
    finsum_cond_eq_sum_of_cond_iff (t := Icc 1 (∑ α, D α)) _ fun {d} hd => ?_]
  · rw [sum_congr rfl fun m hm => by rw [hsum m hm, sum_mul], sum_comm]
    refine sum_congr rfl fun d hd => ?_
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp only [mul_assoc]
    rw [← mul_sum, ← mul_sum, sum_coeff_schurProduct (mem_Icc.1 hd).1]
  · refine ⟨fun h => mem_Icc.2 ⟨h, ?_⟩, fun h => (mem_Icc.1 h).1⟩
    obtain ⟨A, hA, hne⟩ := exists_ne_zero_of_sum_ne_zero hd
    obtain ⟨α, hα⟩ : ∃ α, A α ≠ ⊥ := by
      by_contra hall
      push Not at hall
      refine left_ne_zero_of_mul hne ?_
      rw [funext hall, hf, map_zero, mul_zero]
    have hc := componentDegree_eq_mul h (right_ne_zero_of_mul hne) α
    have hpos : 0 < (A α).card := Nat.pos_of_ne_zero fun h0 => hα (card_eq_zero_iff.1 h0)
    calc d ≤ d * (A α).card := Nat.le_mul_of_pos_right d hpos
      _ = D α := hc.symm
      _ ≤ ∑ α, D α := single_le_sum (fun α _ => Nat.zero_le (D α)) (mem_univ α)

/-- The coefficients of a product of polynomials in the variables of the components. -/
theorem coeff_prod_rename_fin {R : Type*} [CommRing R] (p : Fin k → MvPolynomial (Fin N) R)
    (n : Fin k × Fin N →₀ ℕ) :
    (∏ α, rename (Prod.mk α) (p α)).coeff n = ∏ α, (p α).coeff (n.curry α) := by
  have hφ : Function.Injective (Prod.map id Fin.val : Fin k × Fin N → Fin k × ℕ) :=
    Function.injective_id.prodMap Fin.val_injective
  have hr : ∀ α, rename (Prod.map id Fin.val) (rename (Prod.mk α) (p α)) =
      rename (Prod.mk α) (rename Fin.val (p α)) := fun α => by
    rw [rename_rename, rename_rename]
    rfl
  have hn : ∀ α, (n.mapDomain (Prod.map id Fin.val)).curry α = (n.curry α).mapDomain Fin.val :=
    fun α => by
      ext j
      rw [Finsupp.curry_apply]
      by_cases hj : j ∈ Set.range (Fin.val : Fin N → ℕ)
      · obtain ⟨j, rfl⟩ := hj
        rw [show (α, (j : ℕ)) = Prod.map id Fin.val (α, j) from rfl, Finsupp.mapDomain_apply hφ,
          Finsupp.mapDomain_apply Fin.val_injective, Finsupp.curry_apply]
      · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_of_notMem_range _ _ hj]
        rintro ⟨⟨β, i⟩, h⟩
        exact hj ⟨i, (Prod.ext_iff.1 h).2⟩
  rw [← coeff_rename_mapDomain _ hφ, map_prod, prod_congr rfl fun α _ => hr α, coeff_prod_rename]
  exact prod_congr rfl fun α _ => by rw [hn, coeff_rename_mapDomain _ Fin.val_injective]

/-- The products of Schur functions are independent in sufficiently many variables. -/
theorem eq_zero_of_sum_schurInVariables {D : Fin k → ℕ} {c : (Fin k → YoungDiagram) → AQField}
    (hN : ∀ A ∈ tuplesOfSize D, ∀ α, (A α).colLen 0 ≤ N)
    (h : ∑ A ∈ tuplesOfSize D, C (c A) * schurInVariables N 1 A = 0)
    {B : Fin k → YoungDiagram} (hB : B ∈ tuplesOfSize D) : c B = 0 := by
  classical
  let Φ : Fin k → MvPolynomial (Fin N) ℚ →+* MvPolynomial (Fin k × Fin N) AQField := fun α =>
    (rename (Prod.mk α)).toRingHom.comp (map (algebraMap ℚ AQField))
  let b : YoungDiagram → Fin N → ℕ := fun μ i => μ.rowLen i
  have hb : ∀ μ, Antitone (b μ) := fun μ i j hij => μ.rowLen_anti _ _ hij
  have hS : ∀ A ∈ tuplesOfSize D, schurInVariables N 1 A *
      ∏ α, Φ α (TopologicalVertex.alternantPoly ℚ fun _ => 0) =
        ∏ α, Φ α (TopologicalVertex.alternantPoly ℚ (b (A α))) := fun A hA => by
    rw [schurInVariables, ← prod_mul_distrib]
    refine prod_congr rfl fun α _ => ?_
    have h1 := FurtherTheory.SymmetricLimit.proj_ofComplete_schur_mul (R := ℚ) N (A α) (hN A hA α)
    have h2 := congrArg (Φ α) h1
    rw [map_mul] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · congr 1
      · refine DFunLike.congr_fun (ringHom_ext (f := (aeval fun i =>
          (X (α, i) ^ 1 : MvPolynomial (Fin k × Fin N) AQField)).toRingHom) (g := Φ α)
          (fun r => ?_) fun i => ?_) (proj N (ofComplete ℚ (schur ℚ (A α))))
        · simp [Φ]
        · simp [Φ]
      · simp [TopologicalVertex.alternantPoly, TopologicalVertex.betaSeq]
    · rfl
  have hcoeff : ∀ A ∈ tuplesOfSize D, (∏ α, Φ α (TopologicalVertex.alternantPoly ℚ (b (A α)))).coeff
      (Finsupp.equivFunOnFinite.symm fun α => Finsupp.equivFunOnFinite.symm
        (TopologicalVertex.betaSeq (b (B α)))).uncurry = if A = B then 1 else 0 := fun A hA => by
    refine (coeff_prod_rename_fin _ _).trans ?_
    simp only [Finsupp.curry_uncurry, Finsupp.coe_equivFunOnFinite_symm, coeff_map,
      TopologicalVertex.coeff_alternantPoly_betaSeq (hb _) (hb _)]
    split_ifs with hAB
    · exact prod_eq_one fun α _ => by rw [hAB, if_pos rfl, map_one]
    · obtain ⟨α, hα⟩ := Function.ne_iff.1 hAB
      exact prod_eq_zero (mem_univ α) (by
        rw [if_neg fun e => hα (TopologicalVertex.rowLen_injOn (hN A hA α) (hN B hB α)
          fun i => congrFun e i), map_zero])
  have h' := congrArg (fun P => (P * ∏ α, Φ α (TopologicalVertex.alternantPoly ℚ fun _ => 0)).coeff
    (Finsupp.equivFunOnFinite.symm fun α => Finsupp.equivFunOnFinite.symm
        (TopologicalVertex.betaSeq (b (B α)))).uncurry) h
  simp only [sum_mul, mul_assoc, coeff_sum, zero_mul, coeff_zero] at h'
  rw [sum_congr rfl fun A hA => by rw [hS A hA, coeff_C_mul, hcoeff A hA], sum_eq_single B
    (fun A _ hA => by rw [if_neg hA, mul_zero]) fun hn => absurd hB hn, if_pos rfl, mul_one] at h'
  exact h'

/-- **The power sums of the components are independent**: a series in them is determined by its
substitutions of all numbers of variables. -/
theorem eq_of_forall_inVariables {G G' : MvPowerSeries (Fin k × ℕ) AQField}
    (h : ∀ N, inVariables N G = inVariables N G') : G = G' := by
  classical
  ext m₀
  set D := familyDegree m₀ with hD
  obtain ⟨N, hN⟩ : ∃ N, ∀ A ∈ tuplesOfSize D, ∀ α, (A α).colLen 0 ≤ N :=
    ⟨(tuplesOfSize D).sup fun A => univ.sup fun α => (A α).colLen 0, fun A hA α =>
      (le_sup (f := fun α => (A α).colLen 0) (mem_univ α)).trans
        (le_sup (f := fun A => univ.sup fun α => (A α).colLen 0) hA)⟩
  let c : (Fin k → YoungDiagram) → AQField := fun A =>
    ∑ m ∈ monomialsOfSize D, algebraMap ℚ AQField (tupleExpansion m A) * (G m - G' m)
  have h0 : ∀ m ∈ monomialsOfSize D, ∑ A ∈ tuplesOfSize D,
      c A * algebraMap ℚ AQField (tupleCoeff A m) = G m - G' m := fun m hm => by
    simp only [c, sum_mul]
    rw [sum_comm, sum_congr rfl fun m' hm' => show _ = (G m' - G' m') * if m' = m then 1 else 0 by
      rw [← map_one (algebraMap ℚ AQField), ← map_zero (algebraMap ℚ AQField),
        ← apply_ite (algebraMap ℚ AQField), ← sum_expansion_mul_schurCoeff,
        mem_monomialsOfSize.1 hm', map_sum, mul_sum]
      exact sum_congr rfl fun A _ => by rw [map_mul]; ring]
    rw [sum_eq_single m (fun m' _ hne => by rw [if_neg hne, mul_zero]) fun hn => absurd hm hn,
      if_pos rfl, mul_one]
  have hc : ∑ A ∈ tuplesOfSize D, C (c A) * schurInVariables N 1 A = 0 := by
    ext n
    rw [coeff_sum, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hn : componentDegree n = D
    · have hG := congrArg (MvPowerSeries.coeff n) (h N)
      rw [coeff_inVariables, coeff_inVariables, hn, ← sub_eq_zero, ← sum_sub_distrib] at hG
      rw [← hG, sum_congr rfl fun A _ => by rw [← sum_coeff_schurProduct one_pos, hn, mul_sum],
        sum_comm]
      refine sum_congr rfl fun m hm => ?_
      rw [← sub_mul, ← h0 m hm, sum_mul]
      exact sum_congr rfl fun A _ => by rw [coeff_schurProduct_one, mul_assoc]
    · refine sum_eq_zero fun A hA => mul_eq_zero_of_right _ (by_contra fun hne => hn ?_)
      funext α
      rw [componentDegree_eq_mul one_pos hne, one_mul, mem_tuplesOfSize.1 hA]
  have h1 := h0 m₀ (mem_monomialsOfSize.2 hD.symm)
  rw [sum_eq_zero fun A hA => by rw [eq_zero_of_sum_schurInVariables hN hc hA, zero_mul], eq_comm,
    sub_eq_zero] at h1
  exact h1

/-- **The free energy in the variables of the components.**  The functions `f_A` of `W` are those
with `log (1 + ∑_(A ≠ 0) W_A ∏_α s_(A^α)(x^α)) =
∑_(d ≥ 1) ∑_(A ≠ 0) (1/d) f_A(q^d, t^d) ∏_α s_(A^α)((x^α)^d)` for any numbers of variables. -/
theorem isFreeEnergyFamily_iff {W f : (Fin k → YoungDiagram) → AQField} :
    IsFreeEnergyFamily W f ↔ f (fun _ => ⊥) = 0 ∧ W (fun _ => ⊥) = 1 ∧
      ∀ N, (PowerSeries.log AQField).subst (chernSimonsSeries N W - 1) = freeEnergySeries N f := by
  rw [← and_iff_right_of_imp fun h : IsFreeEnergyFamily W f => show W (fun _ => ⊥) = 1 by
      rw [← constantCoeff_partitionFunction W, h.2,
        QuiverSeries.constantCoeff_exp_subst (constantCoeff_plethysticSum h.1)],
    and_left_comm]
  refine and_congr_right fun hW => (Checks.LMOV.isFreeEnergyFamily_iff_log hW).trans
    (and_congr_right fun hf => ?_)
  have hZ : PowerSeries.HasSubst (partitionFunction W - 1) := .of_constantCoeff_zero (by
    rw [map_sub, constantCoeff_partitionFunction, hW, map_one, sub_self])
  have h : ∀ N, inVariables N ((PowerSeries.log AQField).subst (partitionFunction W - 1)) =
      (PowerSeries.log AQField).subst (chernSimonsSeries N W - 1) := fun N => by
    rw [← inVariables_partitionFunction hW, inVariables, inVariables, PowerSeries.subst,
      MvPowerSeries.subst_comp_subst_apply hZ.const (hasSubst_powerSumInVariables N),
      MvPowerSeries.subst_sub (hasSubst_powerSumInVariables N),
      ← MvPowerSeries.coe_substAlgHom (hasSubst_powerSumInVariables N), map_one]
    rfl
  refine ⟨fun e N => by rw [← h, e, inVariables_plethysticSum hf], fun e =>
    eq_of_forall_inVariables fun N => by rw [h, e, inVariables_plethysticSum hf]⟩

end Checks.FreeEnergy

end
