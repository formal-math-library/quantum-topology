import Canon.RingTheory.LambdaRing.Basic
import Canon.RingTheory.LambdaRing.Basic.Sanity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Pochhammer

noncomputable section

open PowerSeries

namespace HT.Witnesses.RingTheory.LambdaRing.Basic

/-- The binomial pre-λ-structure `λ^n r = (r choose n)` on a binomial ring. -/
@[instance_reducible] def binomialPreLambdaOf (R : Type*) [CommRing R] [BinomialRing R] :
    PreLambdaRing R where
  lambda n r := Ring.choose r n
  lambda_zero r := Ring.choose_zero_right r
  lambda_one r := Ring.choose_one_right r
  lambda_add n x y := Ring.add_choose_eq n (Commute.all x y)

/-- The cast `ℤ → ℚ` as a homomorphism from the binomial pre-λ-ring `ℤ` to the binomial
pre-λ-ring `ℚ`: `((m choose n : ℤ) : ℚ) = ((m : ℚ) choose n)` (binomial rings are λ-rings,
Hazewinkel (E.2.1)). -/
def intCastHom :
    @PreLambdaRingHom ℤ ℚ _ _ LambdaRingSanity.binomialPreLambda (binomialPreLambdaOf ℚ) :=
  @PreLambdaRingHom.mk ℤ ℚ _ _ LambdaRingSanity.binomialPreLambda (binomialPreLambdaOf ℚ)
    (Int.castRingHom ℚ) fun n m ↦ Ring.map_choose (Int.castRingHom ℚ) m n

attribute [local instance] LambdaRingSanity.binomialPreLambda

lemma lambda_int (n : ℕ) (x : ℤ) : PreLambdaRing.lambda n x = Ring.choose x n := rfl

/-- The power series of `L(x)`. -/
abbrev ser (x : ℤ) : ℤ⟦X⟧ := ((PreLambdaRing.lambdaSeries x : Lambda ℤ) : ℤ⟦X⟧ˣ)

lemma coeff_ser (x : ℤ) (n : ℕ) : coeff n (ser x) = (-1) ^ n * Ring.choose x n := by
  rw [ser, PreLambdaRing.lambdaSeries, coeff_lambdaMk]
  split_ifs with h
  · subst h; simp only [pow_zero, Ring.choose_zero_right, mul_one]
  · rfl

lemma ser_add (x y : ℤ) : ser (x + y) = ser x * ser y := by
  ext n
  rw [coeff_mul, coeff_ser, Ring.add_choose_eq n (Commute.all x y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [coeff_ser, coeff_ser, ← Finset.mem_antidiagonal.1 hij, pow_add]
  ring

lemma ser_zero : ser 0 = 1 := by
  ext n
  rw [coeff_ser, coeff_one]
  rcases n with _ | n
  · simp
  · rw [Ring.choose_zero_succ]; simp

lemma ser_nsmul (m : ℕ) (y : ℤ) : ser (m * y) = ser y ^ m := by
  induction m with
  | zero => simp [ser_zero]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, ser_add, ih, pow_succ]

lemma ser_one : ser 1 = 1 - X := by
  ext n
  rw [coeff_ser]
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp [coeff_X, coeff_one]

lemma lambda_ext {A : Type*} [CommRing A] {f g : Lambda A}
    (h : ((f : A⟦X⟧ˣ) : A⟦X⟧) = ((g : A⟦X⟧ˣ) : A⟦X⟧)) : f = g := by
  have : (Additive.toMul f : lambdaGroup A) = Additive.toMul g :=
    Subtype.ext (Units.ext h)
  exact this

lemma lambdaSeries_one_int :
    PreLambdaRing.lambdaSeries (1 : ℤ) = lambdaLinear ℤ 1 := by
  apply lambda_ext
  ext n
  change coeff n (ser 1) = _
  rw [ser_one, lambdaLinear, coeff_lambdaMk]
  rcases n with _ | _ | n <;> simp [coeff_X, coeff_one]

open MvPolynomial in
lemma isHomogeneous_esymm {σ : Type*} [Fintype σ] (j : ℕ) :
    (esymm σ ℤ j).IsHomogeneous j := by
  rw [esymm]
  refine IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
  have := IsHomogeneous.prod t (fun i ↦ (X i : MvPolynomial σ ℤ)) (fun _ ↦ 1)
    fun i _ ↦ isHomogeneous_X ℤ i
  simpa [(Finset.mem_powersetCard.1 ht).2] using this

/-- The weights `w i = i + 1` of `e_{i+1}`. -/
def wt (N : ℕ) : Fin N → ℕ := fun i ↦ (i : ℕ) + 1

/-- `q ↦ q(e_1, …, e_N)`. -/
abbrev esymmEval (N : ℕ) : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ :=
  MvPolynomial.aeval fun i : Fin N ↦ MvPolynomial.esymm (Fin N) ℤ (i + 1)

open MvPolynomial in
lemma homogeneousComponent_esymmEval {N : ℕ} (d : ℕ) (q : MvPolynomial (Fin N) ℤ) :
    homogeneousComponent d (esymmEval N q) =
      esymmEval N (weightedHomogeneousComponent (wt N) d q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    have hu : (esymmEval N (monomial u a)).IsHomogeneous (Finsupp.weight (wt N) u) := by
      rw [aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
      have := IsHomogeneous.prod u.support
        (fun i ↦ esymm (Fin N) ℤ (i + 1) ^ u i) (fun i ↦ (i + 1) * u i)
        fun i _ ↦ (isHomogeneous_esymm _).pow _
      simpa [wt, mul_comm] using (isHomogeneous_C _ (a : ℤ)).mul this
    rw [homogeneousComponent_of_mem hu, weightedHomogeneousComponent_of_mem
      (isWeightedHomogeneous_monomial (wt N) u a rfl)]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

lemma esymmEval_injective (N : ℕ) : Function.Injective (esymmEval N) := by
  have h := Subtype.val_injective.comp
    (MvPolynomial.esymmAlgHom_injective (σ := Fin N) ℤ (n := N) (by simp))
  convert h using 1
  ext q : 1
  simp [MvPolynomial.esymmAlgHom_apply]

/-- The preimage `q` of `p` used by `evalSymmAtRoots`. -/
def pre {N : ℕ} (p : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℤ :=
  Function.invFun
    (fun q ↦ (MvPolynomial.esymmAlgHom (Fin N) ℤ N q : MvPolynomial (Fin N) ℤ)) p

lemma esymmEval_pre {N : ℕ} {p : MvPolynomial (Fin N) ℤ} (hp : p.IsSymmetric) :
    esymmEval N (pre p) = p := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) ℤ (n := N) (by simp)
    ⟨p, hp⟩
  have : ∃ q, (MvPolynomial.esymmAlgHom (Fin N) ℤ N q : MvPolynomial (Fin N) ℤ) = p :=
    ⟨q, by rw [hq]⟩
  have h := Function.invFun_eq this
  rw [MvPolynomial.esymmAlgHom_apply] at h
  exact h

lemma weight_pre {N : ℕ} {p : MvPolynomial (Fin N) ℤ} (hp : p.IsSymmetric)
    (hh : p.IsHomogeneous N) {s : Fin N →₀ ℕ} (hs : s ∈ (pre p).support) :
    Finsupp.weight (wt N) s = N := by
  have h : MvPolynomial.weightedHomogeneousComponent (wt N) N (pre p) = pre p := by
    apply esymmEval_injective N
    rw [← homogeneousComponent_esymmEval, esymmEval_pre hp,
      MvPolynomial.homogeneousComponent_of_mem hh, if_pos rfl]
  rw [← h, MvPolynomial.support_weightedHomogeneousComponent] at hs
  exact (Finset.mem_filter.1 hs).2

/-- `(X choose j) = X (X - 1) ⋯ (X - j + 1) / j!` over `ℚ`. -/
def cp (j : ℕ) : Polynomial ℚ := Polynomial.C ((j.factorial : ℚ)⁻¹) * descPochhammer ℚ j

lemma eval_cp (j : ℕ) (x : ℤ) : (cp j).eval (x : ℚ) = ((Ring.choose x j : ℤ) : ℚ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x j
  rw [← Polynomial.eval_eq_smeval] at h
  have h2 := congrArg (fun z : ℤ ↦ (z : ℚ)) h
  simp only [descPochhammer_eval_cast, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] at h2
  rw [cp, Polynomial.eval_mul, Polynomial.eval_C, h2, ← mul_assoc, inv_mul_cancel₀ (by
    exact_mod_cast (Nat.factorial_ne_zero j)), one_mul]

lemma natDegree_cp (j : ℕ) : (cp j).natDegree ≤ j :=
  (Polynomial.natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ j).le

/-- `q(C(X,1), …, C(X,N))`. -/
def polyOf {N : ℕ} (q : MvPolynomial (Fin N) ℤ) : Polynomial ℚ :=
  MvPolynomial.aeval (fun i : Fin N ↦ cp (i + 1)) q

lemma eval_polyOf {N : ℕ} (q : MvPolynomial (Fin N) ℤ) (x : ℤ) :
    (polyOf q).eval (x : ℚ) =
      ((MvPolynomial.aeval (fun i : Fin N ↦ Ring.choose x (i + 1)) q : ℤ) : ℚ) := by
  rw [polyOf, ← Polynomial.coe_evalRingHom, MvPolynomial.map_aeval]
  have h := MvPolynomial.map_aeval (fun i : Fin N ↦ Ring.choose x (i + 1)) (Int.castRingHom ℚ) q
  rw [eq_intCast] at h
  rw [h]
  have hA : (Polynomial.evalRingHom (x : ℚ)).comp (algebraMap ℤ (Polynomial ℚ)) =
      (Int.castRingHom ℚ).comp (algebraMap ℤ ℤ) := RingHom.ext_int _ _
  simp only [MvPolynomial.coe_eval₂Hom, hA]
  congr 1
  funext i
  simp [eval_cp]

lemma natDegree_polyOf {N : ℕ} (q : MvPolynomial (Fin N) ℤ)
    (hq : ∀ s ∈ q.support, Finsupp.weight (wt N) s = N) : (polyOf q).natDegree ≤ N := by
  rw [polyOf, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine le_trans ?_ (hq s hs).le
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_left _ (natDegree_cp _)

/-- The roots `ξ = (1, …, 1, 0, …, 0)` (`m` ones). -/
def ind (N m : ℕ) : Fin N → ℤ := fun i ↦ if (i : ℕ) < m then 1 else 0

lemma card_subsets_ind {N m : ℕ} (hm : m ≤ N) (j : ℕ) :
    ((Finset.univ : Finset (Fin N)).powersetCard j |>.filter
      (fun t ↦ ∀ i ∈ t, Fin.val i < m)).card = m.choose j := by
  have : ((Finset.univ : Finset (Fin N)).powersetCard j |>.filter
      (fun t ↦ ∀ i ∈ t, Fin.val i < m)) =
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).powersetCard j := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, true_and,
      Finset.subset_iff, Finset.mem_filter, Finset.mem_univ]
    tauto
  rw [this, Finset.card_powersetCard, Fin.card_filter_val_lt, min_eq_right hm]

lemma prod_ind (N m : ℕ) (t : Finset (Fin N)) :
    ∏ i ∈ t, ind N m i = if ∀ i ∈ t, Fin.val i < m then 1 else 0 := by
  simp only [ind]
  convert Finset.prod_boole (M₀ := ℤ) (s := t) (p := fun i : Fin N ↦ Fin.val i < m)

lemma eval_esymm_ind {N m : ℕ} (hm : m ≤ N) (j : ℕ) :
    MvPolynomial.eval (ind N m) (MvPolynomial.esymm (Fin N) ℤ j) = m.choose j := by
  rw [MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.eval_X, prod_ind]
  rw [Finset.sum_boole, ← card_subsets_ind hm]

/-- Interpolation: `evalSymmAtRoots L(x) p` as a polynomial in `x` of degree `≤ N`. -/
theorem key {N : ℕ} (p : MvPolynomial (Fin N) ℤ) (hsym : p.IsSymmetric)
    (hhom : p.IsHomogeneous N) (R : Polynomial ℚ) (hR : R.natDegree ≤ N)
    (htest : ∀ m ≤ N, ((MvPolynomial.eval (ind N m) p : ℤ) : ℚ) = R.eval (m : ℚ)) (x : ℤ) :
    ((evalSymmAtRoots (ser x) p : ℤ) : ℚ) = R.eval (x : ℚ) := by
  have h1 : evalSymmAtRoots (ser x) p =
      MvPolynomial.aeval (fun i : Fin N ↦ Ring.choose x (i + 1)) (pre p) := by
    change MvPolynomial.aeval _ (pre p) = _
    congr 1
    ext i
    simp only [MvPolynomial.aeval_X, coeff_ser]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hQ : polyOf (pre p) = R := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _
      ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℚ)) ?_ ?_
    · intro z hz
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
      have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [← htest m hmN, ← Int.cast_natCast, eval_polyOf]
      congr 1
      conv_rhs => rw [← esymmEval_pre hsym]
      rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
      have hA : (MvPolynomial.eval (ind N m)).comp (algebraMap ℤ (MvPolynomial (Fin N) ℤ)) =
          algebraMap ℤ ℤ := RingHom.ext_int _ _
      simp only [MvPolynomial.coe_eval₂Hom, hA]
      congr 1
      funext i
      simp [eval_esymm_ind hmN, Ring.choose_natCast]
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
        max_lt_iff]
      exact ⟨Nat.lt_succ_of_le (natDegree_polyOf _ fun s hs ↦ weight_pre hsym hhom hs),
        Nat.lt_succ_of_le hR⟩
  rw [h1, ← eval_polyOf, hQ]

lemma map_map' {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B)
    (g : B →+* D) (φ : A⟦X⟧) : PowerSeries.map g (PowerSeries.map f φ) =
      PowerSeries.map (g.comp f) φ := by
  ext n; simp [coeff_map]

/-- The coefficient of `t^k` in `∏_{i < k} g(ξ_i t)`. -/
def pm (k : ℕ) (g : ℤ⟦X⟧) : MvPolynomial (Fin k) ℤ :=
  coeff k (∏ i : Fin k, rescale (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)
    (PowerSeries.map MvPolynomial.C g))

lemma pm_symm (k : ℕ) (g : ℤ⟦X⟧) : (pm k g).IsSymmetric := by
  intro e
  have hC : ((MvPolynomial.rename e : MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ) :
      MvPolynomial (Fin k) ℤ →+* MvPolynomial (Fin k) ℤ).comp MvPolynomial.C =
      (MvPolynomial.C : ℤ →+* MvPolynomial (Fin k) ℤ) := RingHom.ext_int _ _
  rw [pm, ← AlgHom.coe_toRingHom, ← coeff_map, map_prod]
  simp only [← rescale_map, map_map', AlgHom.coe_toRingHom, MvPolynomial.rename_X]
  rw [hC]
  exact congrArg (coeff k) (Fintype.prod_equiv e _ _ fun _ ↦ rfl)

lemma pm_hom (k : ℕ) (g : ℤ⟦X⟧) : (pm k g).IsHomogeneous k := by
  classical
  rw [pm, coeff_prod]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l hl ↦ ?_
  have := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i ↦ coeff (l i) (rescale (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)
      (PowerSeries.map MvPolynomial.C g))) (fun i ↦ l i) fun i _ ↦ by
    rw [coeff_rescale, coeff_map]
    simpa using (MvPolynomial.isHomogeneous_X_pow (R := ℤ) i (l i)).mul
      (MvPolynomial.isHomogeneous_C _ (coeff (l i) g))
  rwa [(Finset.mem_finsuppAntidiag.1 hl).1] at this

lemma rescale_ind_ser (N m : ℕ) (y : ℤ) (i : Fin N) :
    rescale (ind N m i) (ser y) = if (i : ℕ) < m then ser y else 1 := by
  unfold ind
  split_ifs
  · simp [rescale_one]
  · rw [rescale_zero_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_ser]
    simp

lemma pm_test (k : ℕ) (y : ℤ) {m : ℕ} (hm : m ≤ k) :
    MvPolynomial.eval (ind k m) (pm k (ser y)) = coeff k (ser (m * y)) := by
  have hC : (MvPolynomial.eval (ind k m)).comp MvPolynomial.C = RingHom.id ℤ :=
    RingHom.ext_int _ _
  rw [pm, ← coeff_map, map_prod]
  simp only [← rescale_map, map_map', hC, MvPolynomial.eval_X, map_id, id_eq]
  simp only [rescale_ind_ser]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Fin.card_filter_val_lt, min_eq_right hm, ser_nsmul]

/-- The coefficient of `t^k` in `∏_{|S| = n} (1 - ξ_S t)`, in `k n` roots. -/
def po (k n : ℕ) : MvPolynomial (Fin (k * n)) ℤ :=
  coeff k (∏ S ∈ (Finset.univ : Finset (Fin (k * n))).powersetCard n,
    (1 - PowerSeries.C (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin (k * n)) ℤ)) * X))

lemma po_symm (k n : ℕ) : (po k n).IsSymmetric := by
  intro e
  have hS : ∀ S : Finset (Fin (k * n)),
      PowerSeries.map (MvPolynomial.rename e : MvPolynomial (Fin (k * n)) ℤ →ₐ[ℤ] _)
        (1 - PowerSeries.C (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin (k * n)) ℤ)) * X) =
      1 - PowerSeries.C (∏ i ∈ S.map e.toEmbedding,
        (MvPolynomial.X i : MvPolynomial (Fin (k * n)) ℤ)) * X := by
    intro S
    rw [map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, map_prod,
      Finset.prod_map]
    simp only [AlgHom.coe_toRingHom, MvPolynomial.rename_X, Equiv.coe_toEmbedding]
  rw [po, ← AlgHom.coe_toRingHom, ← coeff_map, map_prod]
  simp only [hS]
  refine congrArg (coeff k) ?_
  refine Finset.prod_nbij' (fun S ↦ S.map e.toEmbedding) (fun S ↦ S.map e.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS; simpa [Finset.mem_powersetCard] using hS
  · intro S hS; simpa [Finset.mem_powersetCard] using hS
  · intro S _; ext; simp
  · intro S _; ext; simp
  · intro S _; simp [Finset.prod_map]

lemma po_hom (k n : ℕ) : (po k n).IsHomogeneous (k * n) := by
  classical
  rw [po, coeff_prod]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l hl ↦ ?_
  have := MvPolynomial.IsHomogeneous.prod
    ((Finset.univ : Finset (Fin (k * n))).powersetCard n)
    (fun S ↦ coeff (l S) (1 - PowerSeries.C (∏ i ∈ S,
      (MvPolynomial.X i : MvPolynomial (Fin (k * n)) ℤ)) * X)) (fun S ↦ n * l S)
    fun S hS ↦ by
      have hcard := (Finset.mem_powersetCard.1 hS).2
      rcases h : l S with _ | _ | j
      · simpa using MvPolynomial.isHomogeneous_one (σ := Fin (k * n)) (R := ℤ)
      · have := MvPolynomial.IsHomogeneous.prod S
          (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin (k * n)) ℤ)) (fun _ ↦ 1)
          fun i _ ↦ MvPolynomial.isHomogeneous_X ℤ i
        simpa [hcard, coeff_one, coeff_X] using this.neg
      · simp only [map_sub, coeff_succ_mul_X, coeff_C]
        simpa [coeff_one] using MvPolynomial.isHomogeneous_zero (σ := Fin (k * n))
          (R := ℤ) (n * (j + 2))
  rw [← Finset.mul_sum, (Finset.mem_finsuppAntidiag.1 hl).1] at this
  rwa [Nat.mul_comm n k] at this

lemma po_test (k n : ℕ) {m : ℕ} (hm : m ≤ k * n) :
    MvPolynomial.eval (ind (k * n) m) (po k n) = coeff k (ser ((m.choose n : ℕ) * 1)) := by
  have hS : ∀ S : Finset (Fin (k * n)), PowerSeries.map (MvPolynomial.eval (ind (k * n) m))
      (1 - PowerSeries.C (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin (k * n)) ℤ)) * X) =
      if ∀ i ∈ S, Fin.val i < m then 1 - X else 1 := by
    intro S
    rw [map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, map_prod]
    simp only [MvPolynomial.eval_X]
    rw [prod_ind]
    split_ifs <;> simp
  rw [po, ← coeff_map, map_prod]
  simp only [hS]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    card_subsets_ind hm, ser_nsmul, ser_one]

lemma natDegree_R {k : ℕ} (P : Polynomial ℚ) {d : ℕ} (hP : P.natDegree ≤ d) :
    (Polynomial.C ((-1 : ℚ) ^ k) * (cp k).comp P).natDegree ≤ k * d :=
  (Polynomial.natDegree_C_mul_le _ _).trans <| Polynomial.natDegree_comp_le.trans <|
    Nat.mul_le_mul (natDegree_cp k) hP

lemma eval_R (k : ℕ) (P : Polynomial ℚ) (z w : ℤ) (hP : P.eval (z : ℚ) = (w : ℚ)) :
    (Polynomial.C ((-1 : ℚ) ^ k) * (cp k).comp P).eval (z : ℚ) =
      (((-1) ^ k * Ring.choose w k : ℤ) : ℚ) := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hP, eval_cp]
  push_cast; ring

/-- `ℤ` with `λ^n m = (m choose n)`, `λ_t(m) = (1 + t)^m`, is a λ-ring (Hazewinkel (E.2.1)). -/
theorem isLambdaRing_int : IsLambdaRing ℤ where
  lambdaSeries_one := lambdaSeries_one_int
  lambdaSeries_mul x y := by
    apply lambda_ext
    ext k
    change coeff k (ser (x * y)) = _
    rw [lambdaMul, coeff_lambdaMk, coeff_ser]
    split_ifs with hk
    · subst hk; simp
    apply Int.cast_injective (α := ℚ)
    have hP : ∀ z : ℤ, (Polynomial.C (y : ℚ) * Polynomial.X).eval (z : ℚ) = ((z * y : ℤ) : ℚ) :=
      fun z ↦ by simp [mul_comm]
    change (((-1) ^ k * Ring.choose (x * y) k : ℤ) : ℚ) =
      ((evalSymmAtRoots (ser x) (pm k (ser y)) : ℤ) : ℚ)
    rw [key (pm k (ser y)) (pm_symm _ _) (pm_hom _ _) _ ?_ ?_ x, eval_R k _ x _ (hP x)]
    · simpa using natDegree_R (k := k) (Polynomial.C (y : ℚ) * Polynomial.X)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    · intro m hm
      rw [pm_test k y hm, coeff_ser, ← Int.cast_natCast (R := ℚ) m, eval_R k _ _ _ (hP m)]
  lambdaSeries_lambda n x := by
    apply lambda_ext
    ext k
    change coeff k (ser (Ring.choose x n)) = _
    rw [lambdaOp, coeff_lambdaMk, coeff_ser]
    split_ifs with hk
    · subst hk; simp
    apply Int.cast_injective (α := ℚ)
    change (((-1) ^ k * Ring.choose (Ring.choose x n) k : ℤ) : ℚ) =
      ((evalSymmAtRoots (ser x) (po k n) : ℤ) : ℚ)
    rw [key (po k n) (po_symm _ _) (po_hom _ _) _ (natDegree_R (cp n) (natDegree_cp n)) ?_ x,
      eval_R k _ x _ (eval_cp n x)]
    intro m hm
    rw [po_test k n hm, coeff_ser, ← Int.cast_natCast (R := ℚ) m,
      eval_R k _ _ _ (eval_cp n m), Ring.choose_natCast, mul_one]

end HT.Witnesses.RingTheory.LambdaRing.Basic
