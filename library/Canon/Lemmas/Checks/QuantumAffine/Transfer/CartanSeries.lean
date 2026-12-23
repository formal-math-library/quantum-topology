import Canon.Lemmas.GarsideBaxter.Transfer.BaxterSeries
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FormalExchange

/-!
# The eigenvalues of Frenkel and Hernandez's series `T_i(z)`

The series `T_i(z) = exp (∑_{m > 0} z ^ m h̃_{i,-m} / ([d_i]_q [m]_{q_i}))`, where
`h̃_{i,-m} = ∑_j [d_j]_q C̃_{ji}(q ^ m) h_{j,-m}` for the inverse `C̃` of the quantum Cartan matrix,
acts on a highest weight vector of a tensor product of simple modules by a series `f_i(z)`, and has
one eigenvalue on each ℓ-weight space. The first is `baxterSeries` of the highest monomial.

## Main definitions

* `Checks.QuantumAffine.cartanSeries`: the coefficients of `T_i(z)`.

## Main results

* `Checks.QuantumAffine.cartanSeries_smul_highest`: the action on a highest weight vector.
* `Checks.QuantumAffine.lWeightSpace_sub_aProduct_le`: the eigenvalues on the ℓ-weight spaces.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer _root_.QuantumAffine
open StatementNotions.MeromorphicTensor (hMode phi_eq_k_mul_expCoeff)

namespace Checks.QuantumAffine

section Pairs

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A vector killed by powers of two commuting operators is killed by a power of the sum. -/
theorem exists_pow_add_apply {f g : End ℂ V} (h : Commute f g) {v : V}
    (hf : ∃ k, (f ^ k) v = 0) (hg : ∃ k, (g ^ k) v = 0) : ∃ k, ((f + g) ^ k) v = 0 := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l, ?_⟩
  rw [h.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [LinearMap.smul_apply]
  rcases le_or_gt l m.2 with h2 | h2
  · rw [← Nat.sub_add_cancel h2, pow_add, ← mul_assoc, End.mul_apply, hl, map_zero, smul_zero]
  · have h1 : k ≤ m.1 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hm
      omega
    rw [(h.pow_pow _ _).eq, ← Nat.sub_add_cancel h1, pow_add, ← mul_assoc, End.mul_apply, hk,
      map_zero, smul_zero]

/-- The pairs of an operator of a commutative algebra and its only eigenvalue on a vector. -/
def eigenPairs (S : Subalgebra ℂ (End ℂ V)) (hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g) (v : V) :
    Subalgebra ℂ (End ℂ V × ℂ) where
  carrier := {p | p.1 ∈ S ∧ v ∈ p.1.maxGenEigenspace p.2}
  mul_mem' := by
    rintro ⟨f, a⟩ ⟨g, b⟩ ⟨hf, ha⟩ ⟨hg, hb⟩
    have h := hS f hf g hg
    rw [End.mem_maxGenEigenspace] at ha hb
    refine ⟨mul_mem hf hg, (End.mem_maxGenEigenspace _ _ _).2 ?_⟩
    have e : f * g - (a * b) • (1 : End ℂ V) = f * (g - b • 1) + b • (f - a • 1) := by
      simp only [mul_sub, smul_sub, mul_smul_comm, mul_one, smul_smul, mul_comm b]
      abel
    dsimp only [Prod.mk_mul_mk]
    rw [e]
    have hfg : Commute f (g - b • 1) := h.sub_right ((Commute.one_right f).smul_right b)
    refine exists_pow_add_apply (Commute.smul_right (Commute.mul_left ?_ ?_) b) ?_ ?_
    · exact (Commute.refl f).sub_right ((Commute.one_right f).smul_right a)
    · exact (hfg.symm.sub_right ((Commute.one_right _).smul_right a))
    · obtain ⟨k, hk⟩ := hb
      exact ⟨k, by rw [hfg.mul_pow, End.mul_apply, hk, map_zero]⟩
    · obtain ⟨k, hk⟩ := ha
      exact ⟨k, by rw [smul_pow, LinearMap.smul_apply, hk, smul_zero]⟩
  add_mem' := by
    rintro ⟨f, a⟩ ⟨g, b⟩ ⟨hf, ha⟩ ⟨hg, hb⟩
    rw [End.mem_maxGenEigenspace] at ha hb
    refine ⟨add_mem hf hg, (End.mem_maxGenEigenspace _ _ _).2 ?_⟩
    dsimp only [Prod.mk_add_mk]
    rw [add_smul, add_sub_add_comm]
    refine exists_pow_add_apply (Commute.sub_right ?_ ((Commute.one_right _).smul_right b)) ha hb
    exact ((hS f hf g hg).symm.sub_right ((Commute.one_right _).smul_right a)).symm
  algebraMap_mem' c := by
    refine ⟨S.algebraMap_mem c, (End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩⟩
    simp [Algebra.algebraMap_eq_smul_one]

end Pairs

section Series

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

open Classical in
variable (C q) in
/-- The logarithm of the eigenvalue series of `φ^-_i` on a monomial. -/
noncomputable def nodeLog (i : I) : (I × ℂˣ →₀ ℤ) →+ ℕ → ℂ :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ fun m => if x.1 = i then
    (m : ℂ)⁻¹ * (((1 * (q ^ C.d i)⁻¹ * x.2⁻¹ : ℂˣ) : ℂ) ^ m -
      ((1 * q ^ C.d i * x.2⁻¹ : ℂˣ) : ℂ) ^ m) else 0

/-- The eigenvalue series of `φ^-_i` on a monomial, and the eigenvalue of `k_i`. -/
theorem exists_lWeightEigenvalue_eq (mon : I × ℂˣ →₀ ℤ) (i : I) :
    ∃ u : ℂˣ, lWeightEigenvalue C q mon 1 i 0 = u ∧ ∀ n,
      lWeightEigenvalue C q mon (-1) i n = ((u⁻¹ : ℂˣ) : ℂ) * expCoeff (nodeLog C q i mon) n := by
  let κ : (PowerSeries ℂ)ˣ →* ℂˣ := Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom
  have h : monomialSeriesInfty (qPow C q) i =
      (MonoidHom.toAdditive ((Units.map (PowerSeries.C (R := ℂ)).toMonoidHom).comp
        (invMonoidHom.comp κ))).comp (monomialSeries (qPow C q) i) +
      expUnit.comp (nodeLog C q i) := by
    classical
    refine Finsupp.addHom_ext' fun x => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, Finsupp.singleAddHom_apply,
      monomialSeriesInfty, invertPoints, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, monomialSeries_single, one_smul, nodeLog,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    by_cases hx : x.1 = i
    · subst hx
      have hκ : κ (variableSeries (qPow C q x.1) x.2) = qPow C q x.1 := Units.ext (by
        simp [κ, variableSeries])
      simp only [if_true]
      rw [← ofMul_linearUnit_div x.1 1 x.2⁻¹]
      refine congrArg Additive.ofMul ?_
      change _ = Units.map _ (κ _)⁻¹ * _
      rw [toMul_ofMul, toMul_ofMul, hκ, variableSeries, inv_inv, mul_assoc, div_eq_mul_inv,
        one_mul, one_mul, mul_comm x.2⁻¹, mul_comm x.2⁻¹]
      rfl
    · simp only [if_neg hx]
      exact (add_zero _).symm.trans (congrArg₂ _ (by simp) (map_zero expUnit).symm)
  refine ⟨κ (monomialSeries (qPow C q) i mon).toMul, ?_, fun n => ?_⟩
  · simp [lWeightEigenvalue, κ]
  · have h' := congrArg (fun f => PowerSeries.coeff n ((f mon).toMul : PowerSeries ℂ)) h
    refine h'.trans ?_
    change PowerSeries.coeff n (PowerSeries.C _ * PowerSeries.mk (expCoeff _)) = _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl

variable [Fintype I] [DecidableEq I]

variable (C q) in
/-- The logarithm `∑_{m > 0} z ^ m h̃_{i,-m} / ([d_i]_q [m]_{q_i})` of `T_i(z)`, where
`h̃_{i,-m} = ∑_j [d_j]_q C̃_{ji}(q ^ m) h_{j,-m}`. -/
noncomputable def cartanLog (i : I) (m : ℕ) : QuantumAffine C q :=
  (qInt q (C.d i) * qInt (qPow C q i) m)⁻¹ •
    ∑ j, (qInt q (C.d j) * (quantumCartanMatrix C (q ^ m))⁻¹ j i) • hMode C q (-1) j m

variable (C q) in
/-- The coefficient of `z ^ n` in the series `T_i(z)`. -/
noncomputable def cartanSeries (i : I) (n : ℕ) : QuantumAffine C q :=
  expCoeff (cartanLog C q i) n

/-- The coefficients of `T_i(z)` commute with the `k_j`. -/
theorem k_mul_cartanSeries (i j : I) (n : ℕ) :
    k C q 1 j * cartanSeries C q i n = cartanSeries C q i n * k C q 1 j := by
  refine (Subalgebra.mem_centralizer_iff ℂ).1 (expCoeff_mem (Subalgebra.centralizer ℂ {k C q 1 j})
    (fun m => Subalgebra.smul_mem _ (sum_mem fun l _ => Subalgebra.smul_mem _ ?_ _) _) n) _ rfl
  unfold hMode
  split_ifs
  · exact zero_mem _
  · exact (Subalgebra.mem_centralizer_iff ℂ).2 fun a ha => by
      rw [Set.mem_singleton_iff.1 ha, k_mul_h_comm]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hgcd : Finset.univ.gcd C.d = 1)
  (hq : ¬ IsOfFinOrder q)
include hC hind hgcd hq

/-- The inverse of the quantum Cartan matrix is symmetric up to the same factors. -/
theorem sub_inv_mul_inv_quantumCartanMatrix {m : ℕ} (hm : m ≠ 0) (i j : I) :
    (((q ^ m : ℂˣ) : ℂ) ^ C.d j - (((q ^ m : ℂˣ) : ℂ) ^ C.d j)⁻¹) *
        (quantumCartanMatrix C (q ^ m))⁻¹ j i =
      (((q ^ m : ℂˣ) : ℂ) ^ C.d i - (((q ^ m : ℂˣ) : ℂ) ^ C.d i)⁻¹) *
        (quantumCartanMatrix C (q ^ m))⁻¹ i j := by
  set M := quantumCartanMatrix C (q ^ m)
  set D := Matrix.diagonal fun j => ((q ^ m : ℂˣ) : ℂ) ^ C.d j - (((q ^ m : ℂˣ) : ℂ) ^ C.d j)⁻¹
  have hM : IsUnit M.det := isUnit_det_quantumCartanMatrix hC hind hgcd hq hm
  have h : D * M = M.transpose * D := Matrix.ext fun j l => by
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm (M l j)]
    exact sub_inv_mul_quantumCartanMatrix
      (fun _ _ => d_eq_one_of_cartan_lt_neg_one hC hind hgcd) _ j l
  have h' : D * M⁻¹ = M⁻¹.transpose * D := by
    rw [← one_mul (D * _), ← Matrix.transpose_one, ← Matrix.mul_nonsing_inv M hM,
      Matrix.transpose_mul, mul_assoc, ← mul_assoc _ D, ← h, mul_assoc D,
      Matrix.mul_nonsing_inv M hM, mul_one]
  have := congrFun (congrFun h' j) i
  rwa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    mul_comm (M⁻¹ i j)] at this

/-- The exponent of the series of a monomial in terms of the eigenvalues of the `φ^-_j`. -/
theorem baxterLog_eq_sum_nodeLog (mon : I × ℂˣ →₀ ℤ) (i : I) {m : ℕ} (hm : m ≠ 0) :
    baxterLog C q mon i m = ∑ j, -((qInt q (C.d i) * qInt (qPow C q i) m)⁻¹ * (qInt q (C.d j) *
      (quantumCartanMatrix C (q ^ m))⁻¹ j i) *
        ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) * nodeLog C q j mon m := by
  simp only [baxterLog, nodeLog, Finsupp.liftAddHom_apply, Finsupp.sum, Finset.sum_apply,
    zmultiplesHom_apply, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x.1 (fun j _ hj => by simp [hj.symm]) (by simp), if_pos rfl]
  have hfin : ¬ IsOfFinOrder (qPow C q i) := fun h => hq (h.of_pow (C.d_pos i).ne')
  have hd : ∀ j, (qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ) =
      ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * qInt q (C.d j) := fun j => by
    rw [sub_inv_mul_qInt, zpow_neg, zpow_natCast, qPow]
  have hm' : ((q ^ m : ℂˣ) : ℂ) ^ C.d i - (((q ^ m : ℂˣ) : ℂ) ^ C.d i)⁻¹ =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * qInt (qPow C q i) m := by
    rw [sub_inv_mul_qInt, zpow_neg, zpow_natCast, qPow, ← pow_mul, mul_comm (C.d i), pow_mul]
    push_cast
    rfl
  have hp : ((1 * (q ^ C.d x.1)⁻¹ * x.2⁻¹ : ℂˣ) : ℂ) ^ m -
      ((1 * q ^ C.d x.1 * x.2⁻¹ : ℂˣ) : ℂ) ^ m = ((x.2⁻¹ ^ m : ℂˣ) : ℂ) *
        -(((q ^ m : ℂˣ) : ℂ) ^ C.d x.1 - (((q ^ m : ℂˣ) : ℂ) ^ C.d x.1)⁻¹) := by
    rw [← zpow_natCast x.2⁻¹ m, ← point_pow_sub_point_pow, one_mul, one_mul, mul_comm _ x.2⁻¹,
      mul_comm _ x.2⁻¹]
    push_cast
    rfl
  have hs := sub_inv_mul_inv_quantumCartanMatrix hC hind hgcd hq hm i x.1
  rw [hm', hd] at hs
  rw [zsmul_eq_mul, hp, hd]
  have h0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h1 : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    simpa using sub_inv_ne_zero_of_not_isOfFinOrder hq
  have h2 : qInt (qPow C q i) m ≠ 0 := qInt_ne_zero hfin (Nat.cast_ne_zero.2 hm)
  have h3 : ∀ j, qInt q (C.d j) ≠ 0 := fun j => qInt_ne_zero hq (Nat.cast_ne_zero.2 (C.d_pos j).ne')
  have h4 := h3 i
  have h5 := h3 x.1
  generalize ((q ^ m : ℂˣ) : ℂ) ^ C.d x.1 - (((q ^ m : ℂˣ) : ℂ) ^ C.d x.1)⁻¹ = N at *
  field_simp
  linear_combination (-(mon x : ℂ)) * hs

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The series of a monomial is the eigenvalue of `T_i(z)` on its ℓ-weight space. -/
theorem lWeightSpace_le_cartanSeries (hV : ∀ v : V, cHalf C q 1 • v = v)
    (mon : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    lWeightSpace C q V mon ≤ (Algebra.lsmul ℂ ℂ V (cartanSeries C q i n)).maxGenEigenspace
      (PowerSeries.coeff n (baxterSeries C q mon i)) := by
  intro v hv
  set S := (Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
    Set.range fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)).map
      ((Algebra.lsmul ℂ ℂ V).comp (mk C q))
  have hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact commute_lsmul_of_mem_adjoin hV ha hb
  set E := eigenPairs S hS v
  have hphi : ∀ (s : ℤˣ) (j : I) (m : ℕ), ((Algebra.lsmul ℂ ℂ V (phi C q s j ((s : ℤ) * m)),
      lWeightEigenvalue C q mon s j m) : End ℂ V × ℂ) ∈ E := fun s j m => by
    exact ⟨⟨_, freePhi_mem_adjoin s j _, rfl⟩, lWeightSpace_le_maxGenEigenspace s j m hv⟩
  -- the logarithms of the `φ^-_j` and of their eigenvalues
  set a : I → ℕ → End ℂ V × ℂ := fun j m => (Algebra.lsmul ℂ ℂ V
    (((((-1 : ℤˣ) : ℤ) : ℂ) * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))) • hMode C q (-1) j m),
      nodeLog C q j mon m) with ha
  have haE : ∀ (j : I) (m : ℕ), m ≠ 0 → a j m ∈ E := fun j => by
    obtain ⟨u, hu, hexp⟩ := exists_lWeightEigenvalue_eq (C := C) (q := q) mon j
    refine mem_of_expCoeff_mem E fun m => ?_
    convert mul_mem (hphi 1 j 0) (hphi (-1) j m) using 1
    refine Prod.ext ?_ ?_
    · refine (map_expCoeff (AlgHom.fst ℂ (End ℂ V) ℂ) _ _).trans ?_
      dsimp only [Prod.fst_mul]
      rw [← map_mul, phi_eq_k_mul_expCoeff (-1) j m, Nat.cast_zero, mul_zero, phi_zero,
        ← mul_assoc, k_mul_k_neg, one_mul]
      exact (map_expCoeff (Algebra.lsmul ℂ ℂ V) _ _).symm
    · refine (map_expCoeff (AlgHom.snd ℂ (End ℂ V) ℂ) _ _).trans ?_
      dsimp only [Prod.snd_mul]
      rw [hu, hexp, ← mul_assoc, Units.mul_inv, one_mul]
      rfl
  -- the logarithm of `T_i(z)` and that of the series
  have hlog : ∀ m, ((Algebra.lsmul ℂ ℂ V (cartanLog C q i m), baxterLog C q mon i m) :
      End ℂ V × ℂ) ∈ E := fun m => by
    rcases eq_or_ne m 0 with rfl | hm
    · convert zero_mem E using 1
      simp [cartanLog, hMode, baxterLog]
    convert E.sum_mem (t := Finset.univ) fun j _ => E.smul_mem (haE j m hm)
      (-((qInt q (C.d i) * qInt (qPow C q i) m)⁻¹ * (qInt q (C.d j) *
        (quantumCartanMatrix C (q ^ m))⁻¹ j i) *
          ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹)) using 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, cartanLog, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hA : (qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ) ≠ 0 := by
        simpa using sub_inv_ne_zero_of_not_isOfFinOrder
          (fun h => hq (h.of_pow (C.d_pos j).ne') : ¬ IsOfFinOrder (qPow C q j))
      dsimp only [ha, Prod.smul_fst]
      rw [← map_smul, smul_smul, smul_smul, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_one_mul, neg_mul_neg, mul_assoc _ (_ - _)⁻¹, inv_mul_cancel₀ hA, mul_one]
    · rw [Prod.snd_sum, baxterLog_eq_sum_nodeLog hC hind hgcd hq mon i hm]
      rfl
  have h := (expCoeff_mem E hlog n).2
  rw [cartanSeries, map_expCoeff, baxterSeries_eq_expUnit, coe_expUnit, PowerSeries.coeff_mk]
  have h1 := map_expCoeff (AlgHom.fst ℂ (End ℂ V) ℂ)
    (fun m => (Algebra.lsmul ℂ ℂ V (cartanLog C q i m), baxterLog C q mon i m)) n
  have h2 := map_expCoeff (AlgHom.snd ℂ (End ℂ V) ℂ)
    (fun m => (Algebra.lsmul ℂ ℂ V (cartanLog C q i m), baxterLog C q mon i m)) n
  dsimp only [AlgHom.fst_apply, AlgHom.snd_apply] at h1 h2
  rwa [h1, h2] at h

/-- The eigenvalue of `T_i(z)` on the ℓ-weight space of `m A_{i₁,a₁}⁻¹ ⋯ A_{i_N,a_N}⁻¹` is `f_i(z)`
times the product of the `1 - z a_k⁻¹` with `i_k = i`. -/
theorem lWeightSpace_sub_aProduct_le (hV : ∀ v : V, cHalf C q 1 • v = v) (top : I × ℂˣ →₀ ℤ)
    (β : I × ℂˣ →₀ ℕ) (i : I) (n : ℕ) :
    lWeightSpace C q V (top - aProduct C q β) ≤
      (Algebra.lsmul ℂ ℂ V (cartanSeries C q i n)).maxGenEigenspace
        (PowerSeries.coeff n (baxterSeries C q top i * β.prod fun x k =>
          (if i = x.1 then 1 - PowerSeries.C ((x.2⁻¹ : ℂˣ) : ℂ) * PowerSeries.X else 1) ^ k)) := by
  rw [← baxterSeries_sub_aProduct hC hind hgcd hq]
  exact lWeightSpace_le_cartanSeries hC hind hgcd hq hV _ i n

/-- A highest weight vector of a tensor product of simple modules is an eigenvector of `T_i(z)`. Its
eigenvalue is the series `f_i(z)` of the highest monomial. -/
theorem cartanSeries_smul_highest {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W)
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) {w : W}
    (hw : w ∈ weightSpace C q W ω) (i : I) (n : ℕ) :
    cartanSeries C q i n • w = PowerSeries.coeff n (baxterSeries C q top i) • w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [smul_zero, smul_zero]
  have hline := (finrank_eq_one_iff_of_nonzero' (⟨w, hw⟩ : weightSpace C q W ω)
    fun h => hw0 (congrArg Subtype.val h)).1 (finrank_weightSpace_highest hC hind hq hW h)
  have hT : cartanSeries C q i n • w ∈ weightSpace C q W ω := fun j => by
    rw [← mul_smul, k_mul_cartanSeries, mul_smul, hw j, smul_comm]
  obtain ⟨c, hc⟩ := hline ⟨_, hT⟩
  have hc' : cartanSeries C q i n • w = c • w := (congrArg Subtype.val hc).symm
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.2.1
  have hvω : v ∈ weightSpace C q W ω := fun j => by
    have h0 := phiMode_zero_apply_of_mem_maxGenEigenspace W.typeOne
      (lWeightSpace_le_maxGenEigenspace 1 j 0 hv)
    have h1 := monomialEigen_zero_mode C.d q top j
    rw [monomialWeight_apply, h.2.2.2] at h1
    simpa [phiMode, phi_zero, lWeightEigenvalue] using! h0.trans (congrArg (· • v) h1)
  obtain ⟨a, ha⟩ := hline ⟨v, hvω⟩
  have ha' : a • w = v := congrArg Subtype.val ha
  have ha0 : a ≠ 0 := fun h0 => hv0 (by rw [← ha', h0, zero_smul])
  have hwtop : w ∈ lWeightSpace C q W top := by
    rw [← inv_smul_smul₀ ha0 w, ha']
    exact Submodule.smul_mem _ _ hv
  rw [hc']
  refine congrArg (· • w) (not_not.1 fun hne => hw0 (Submodule.disjoint_def.1
    (End.disjoint_genEigenspace (Algebra.lsmul ℂ ℂ W (cartanSeries C q i n)) hne 1 ⊤) w
      (End.mem_eigenspace_iff.2 hc')
        (lWeightSpace_le_cartanSeries hC hind hgcd hq W.typeOne.1 top i n hwtop)))

end Series

end Checks.QuantumAffine
