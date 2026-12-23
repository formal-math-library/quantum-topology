/-
Fermionic sums as coefficients of products of solutions of the Q-system.
-/
import Canon.Lemmas.Fermionic.QSystem
import Canon.Lemmas.RootSystem.JacobianDenominator
import Canon.RootSystem.FermionicSum
import Mathlib.RingTheory.Binomial

/-!
# Fermionic sums of a Q-system in the group ring of weights

Let `Q i k` be elements `e^(k ϖ i) (1 + lower terms)` of `ℤ[I → ℤ]` solving the Q-system of a
Cartan datum of finite type, with coefficients bounded in `k` at each depth and with `Q i 1`
invariant under the Weyl group.  Then `fermionicSum ν y` is the coefficient of `e^(y + ρ)` in the
product of the `Q i k` with exponents `ν` times the Weyl denominator.

## Main statements

* `CartanDatum.IsFiniteType.qSystem_of_recursion`: the normalised Q-system.
* `CartanDatum.IsFiniteType.fermionicSum_eq_coeff`: the coefficient.
-/

open Finset

namespace QuantumGroup

namespace CartanDatum

open AddMonoidAlgebra

/-- The polynomial binomial is a binomial coefficient. -/
theorem polyBinomial_eq_choose (p : ℚ) (n : ℕ) :
    polyBinomial p n = Ring.choose (p + n) n := by
  rw [polyBinomial, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul, inv_mul_eq_div, add_sub_cancel_right]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ascPochhammer_succ_eval, ih]; ring

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- A polynomial is determined by its shifted image. -/
theorem IsFiniteType.rootPolynomial_ext (hC : C.IsFiniteType) {x : I → ℤ}
    {p p' : MvPolynomial I ℤ}
    (h : (single x 1 : AddMonoidAlgebra ℤ (I → ℤ)) * C.rootPolynomialHom p =
      single x 1 * C.rootPolynomialHom p') : p = p' := by
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [← (hC.coeff_single_mul_rootPolynomialHom x p).1 d, h,
    (hC.coeff_single_mul_rootPolynomialHom x p').1 d]

omit [Fintype I] [DecidableEq I] in
/-- A vanishing Cartan integer vanishes with its transpose. -/
theorem cartan_eq_zero_comm (C : CartanDatum I) {i j : I} (h : C.cartan i j = 0) :
    C.cartan j i = 0 := by
  have h1 := C.symm i j
  rw [h, mul_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast (C.d_pos j).ne')

/-- The weights of the product in the Q-system. -/
theorem sum_qSystem_weight (C : CartanDatum I) (i : I) (m : ℕ) :
    ∑ j ∈ univ.filter (fun j => C.cartan i j < 0), ∑ t ∈ range (-C.cartan i j).toNat,
      (Pi.single j ((((-C.cartan j i).toNat * m + t) / (-C.cartan i j).toNat : ℕ) : ℤ) : I → ℤ) =
    (2 * m : ℤ) • Pi.single i 1 - (m : ℤ) • C.simpleRoot i := by
  funext s
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simpleRoot]
  by_cases hsi : s = i
  · subst hsi
    rw [Pi.single_eq_same, C.cartan_diag, sum_eq_zero]
    · ring
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      have : s ≠ j := fun e => by rw [← e, C.cartan_diag] at hj; omega
      simp [this]
  rw [Pi.single_eq_of_ne hsi, mul_zero, zero_sub]
  rcases lt_or_eq_of_le (C.cartan_nonpos i s (Ne.symm hsi)) with hlt | heq
  · rw [sum_eq_single s]
    · simp only [Pi.single_eq_same]
      rw [← Nat.cast_sum,
        Fermionic.sum_range_add_div (-C.cartan i s).toNat _ (by omega), Nat.cast_mul,
        Int.toNat_of_nonneg (by linarith [C.cartan_nonpos s i hsi])]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp [hlt]
  · rw [C.cartan_eq_zero_comm heq, mul_zero, neg_zero, sum_eq_zero]
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have : s ≠ j := fun e => by rw [← e, heq] at hj; omega
    simp [this]

omit [Fintype I] [DecidableEq I] in
/-- The index in the Q-system as a quotient of natural numbers. -/
theorem floor_qSystem_index (C : CartanDatum I) {i j : I} (hij : C.cartan i j < 0) (m t : ℕ) :
    ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat =
      ((-C.cartan j i).toNat * m + t) / (-C.cartan i j).toNat := by
  have hji : C.cartan j i ≤ 0 := C.cartan_nonpos j i fun e => by
    rw [e, C.cartan_diag] at hij; omega
  have h1 : ((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ) =
      ((((-C.cartan j i).toNat * m + t : ℕ) : ℤ) : ℚ) / (((-C.cartan i j).toNat : ℕ) : ℚ) := by
    obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -C.cartan i j by omega)
    obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -C.cartan j i by omega)
    rw [hA, hB, show C.cartan i j = -(A : ℤ) by omega, show C.cartan j i = -(B : ℤ) by omega,
      Int.toNat_natCast, Int.toNat_natCast]
    push_cast
    rw [div_neg, neg_mul, ← neg_add', neg_div, neg_neg]
  rw [h1, Rat.floor_intCast_div_natCast, ← Int.natCast_ediv, Int.toNat_natCast]

/-- The normalised solution of a Q-system. -/
theorem IsFiniteType.qSystem_of_recursion (hC : C.IsFiniteType)
    {Q : I → ℕ → AddMonoidAlgebra ℤ (I → ℤ)} (h0 : ∀ i, Q i 0 = 1)
    (hrec : ∀ (i : I) (m : ℕ), 1 ≤ m → Q i m ^ 2 = Q i (m + 1) * Q i (m - 1) +
      ∏ j ∈ univ.filter (fun j => C.cartan i j < 0), ∏ t ∈ range (-C.cartan i j).toNat,
        Q j ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat)
    (p : I → ℕ → MvPolynomial I ℤ)
    (hp : ∀ i k, Q i k = single (Pi.single i (k : ℤ)) 1 * C.rootPolynomialHom (p i k))
    (hp0 : ∀ i k, MvPolynomial.coeff 0 (p i k) = 1)
    (hbdd : ∀ i d, ∃ B : ℤ, ∀ k, |MvPolynomial.coeff d (p i k)| ≤ B) :
    Fermionic.QSystem C.cartan fun i k => MvPolynomial.map (Int.castRingHom ℚ) (p i k) := by
  set f := MvPolynomial.map (σ := I) (Int.castRingHom ℚ) with hf
  refine ⟨fun i => ?_, fun i k => ?_, fun i k => ?_, fun i d => ?_⟩
  · rw [show p i 0 = 1 from hC.rootPolynomial_ext (x := 0) ?_, map_one]
    have h := hp i 0
    rw [h0, Nat.cast_zero, Pi.single_zero] at h
    rw [← h, map_one, mul_one, one_def]
  · simp [hf, MvPolynomial.coeff_map, hp0]
  · have key : p i (k + 1) ^ 2 = p i (k + 2) * p i k + MvPolynomial.X i ^ (k + 1) *
        ∏ j ∈ univ.filter (fun j => C.cartan i j < 0), ∏ t ∈ range (-C.cartan i j).toNat,
          p j (((-C.cartan j i).toNat * (k + 1) + t) / (-C.cartan i j).toNat) := by
      refine hC.rootPolynomial_ext (x := ((2 * (k + 1 : ℕ) : ℕ) : ℤ) • Pi.single i 1) ?_
      have h := hrec i (k + 1) (Nat.le_add_left 1 k)
      rw [prod_congr rfl fun j hj => prod_congr rfl fun t ht => by
        rw [C.floor_qSystem_index (mem_filter.1 hj).2 (k + 1) t]] at h
      simp only [hp, Nat.add_sub_cancel, mul_pow, single_pow, one_pow, prod_mul_distrib,
        prod_single, Finset.prod_const_one, ← map_pow, ← map_prod, C.sum_qSystem_weight] at h
      rw [map_add, mul_add (single _ (1 : ℤ)), map_mul _ (MvPolynomial.X i ^ (k + 1)),
        map_pow _ (MvPolynomial.X i)]
      rw [show C.rootPolynomialHom (MvPolynomial.X i) = single (-C.simpleRoot i) 1 from
        MvPolynomial.eval₂Hom_X' .., single_pow, one_pow, ← mul_assoc _ (single _ _),
        single_mul_single, one_mul]
      refine Eq.trans ?_ (h.trans (congrArg₂ (· + ·) ?_ ?_))
      · congr 2
        funext s
        by_cases hs : s = i
        · subst hs
          simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hs]
      · rw [mul_mul_mul_comm, single_mul_single, one_mul, ← map_mul]
        congr 2
        funext s
        by_cases hs : s = i
        · subst hs
          simp [Pi.single_eq_same]
          ring
        · simp [Pi.single_eq_of_ne hs]
      · congr 2
        funext s
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
          Pi.natCast_apply, smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
    simpa only [hf, map_add, map_mul, map_pow, map_prod, MvPolynomial.map_X] using
      congrArg f key
  · obtain ⟨B, hB⟩ := hbdd i d
    refine ⟨(B : ℚ), fun k => ?_⟩
    simp only [hf, MvPolynomial.coeff_map, Int.coe_castRingHom, ← Int.cast_abs]
    exact_mod_cast hB k

/-- The vacancy numbers as pairings of levels. -/
theorem vacancy_eq_sum_coupling (C : CartanDatum I) {n : ℕ} (ν : (I × ℕ+) →₀ ℕ)
    (e : I × Fin n ↪ I × ℕ+) (he : ∀ b, ((e b).1 = b.1) ∧ ((e b).2 : ℕ) = (b.2 : ℕ) + 1)
    (N : I × Fin n → ℕ) (b : I × Fin n) :
    C.vacancy ν (Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm N)) (e b).1 (e b).2 =
      (((ν.mapDomain (Prod.map id PNat.val)).sum
          (fun w m => (m : ℤ) * Fermionic.levelPairing w.1 w.2 b.1 ((b.2 : ℕ) + 1)) +
        ∑ c, (N c : ℤ) *
          Fermionic.coupling C.cartan c.1 ((c.2 : ℕ) + 1) b.1 ((b.2 : ℕ) + 1) : ℤ) : ℚ) := by
  rw [vacancy, Finsupp.sum_embDomain,
    Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm N) _ fun _ => by simp,
    Finsupp.sum_mapDomain_index_inj (Function.injective_id.prodMap PNat.coe_injective),
    sub_eq_add_neg, Int.cast_add]
  congr 1
  · rw [Finsupp.sum, Finsupp.sum, Int.cast_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [(he b).1, (he b).2, Prod.map_fst, Prod.map_snd, id, Fermionic.levelPairing]
    by_cases h : w.1 = b.1
    · rw [if_pos h, if_pos h.symm]
      push_cast
      rw [min_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp
  · rw [← sum_neg_distrib, Int.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    obtain ⟨i, k⟩ := b
    obtain ⟨j, l⟩ := c
    simp only [(he (i, k)).1, (he (i, k)).2, (he (j, l)).1, (he (j, l)).2,
      Finsupp.coe_equivFunOnFinite_symm, Fermionic.coupling]
    have hi : (0 : ℚ) < (C.d i : ℚ) := by exact_mod_cast C.d_pos i
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, C.cartan_diag, min_div_div_right hi.le]
      push_cast
      rw [min_comm]
      field_simp
    · rw [if_neg hij]
      have hneg : (0 : ℚ) ≤ -((C.d i : ℚ) * (C.cartan i j : ℚ)) := by
        have : (C.cartan i j : ℚ) ≤ 0 := by exact_mod_cast C.cartan_nonpos i j hij
        nlinarith
      have hj : (0 : ℚ) < (C.d j : ℚ) := by exact_mod_cast C.d_pos j
      have hs : (C.d i : ℚ) * C.cartan i j = C.d j * C.cartan j i := by
        exact_mod_cast C.symm i j
      push_cast
      rw [mul_assoc, ← mul_neg, ← neg_mul, mul_min_of_nonneg _ _ hneg, min_comm]
      congr 2
      · field_simp
      · rw [hs]
        field_simp

/-- **Fermionic sums are coefficients of products of solutions of the Q-system.** -/
theorem IsFiniteType.fermionicSum_eq_coeff (hC : C.IsFiniteType)
    {Q : I → ℕ → AddMonoidAlgebra ℤ (I → ℤ)} (h0 : ∀ i, Q i 0 = 1)
    (hrec : ∀ (i : I) (m : ℕ), 1 ≤ m → Q i m ^ 2 = Q i (m + 1) * Q i (m - 1) +
      ∏ j ∈ univ.filter (fun j => C.cartan i j < 0), ∏ t ∈ range (-C.cartan i j).toNat,
        Q j ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat)
    (hsupp : ∀ i k μ, (Q i k).coeff μ ≠ 0 → ∃ d, μ = Pi.single i (k : ℤ) - C.natWeight d)
    (htop : ∀ i (k : ℕ), (Q i k).coeff (Pi.single i (k : ℤ)) = 1)
    (hbdd : ∀ i d, ∃ B : ℤ, ∀ k : ℕ, |(Q i k).coeff (Pi.single i (k : ℤ) - C.natWeight d)| ≤ B)
    (hinv : ∀ i l μ, (Q i 1).coeff (C.simpleReflection l μ) = (Q i 1).coeff μ)
    (ν : (I × ℕ+) →₀ ℕ) (y : I → ℤ) :
    C.fermionicSum ν y =
      ((((ν.prod fun w m => Q w.1 w.2 ^ m) * C.weylAlternant C.rho).coeff (y + C.rho) : ℤ) :
        ℚ) := by
  classical
  choose p hp using fun i k => C.exists_rootPolynomial (hsupp i k)
  have hpc : ∀ i (k : ℕ) d, MvPolynomial.coeff d (p i k) =
      (Q i k).coeff (Pi.single i (k : ℤ) - C.natWeight d) := fun i k d => by
    rw [hp, (hC.coeff_single_mul_rootPolynomialHom _ _).1]
  have hp0 : ∀ i k, MvPolynomial.coeff 0 (p i k) = 1 := fun i k => by
    rw [hpc, natWeight_zero, sub_zero, htop]
  have hQ := hC.qSystem_of_recursion h0 hrec p hp hp0 fun i d => by
    obtain ⟨B, hB⟩ := hbdd i d
    exact ⟨B, fun k => by rw [hpc]; exact hB k⟩
  obtain ⟨P, hP, hA, -⟩ := hC.weylAlternant_rho_eq_det (fun i => p i 1) (fun i => hp0 i 1)
    fun i l μ => by
      have := hinv i l μ
      rwa [hp i 1, Nat.cast_one] at this
  -- the product as a shifted polynomial
  set T := (ν.prod fun w m => p w.1 w.2 ^ m) * P.det with hT
  have hprod : (ν.prod fun w m => Q w.1 w.2 ^ m) * C.weylAlternant C.rho =
      single (totalDegree ν + C.rho) 1 * C.rootPolynomialHom T := by
    rw [hA, hT, map_mul, map_finsuppProd]
    simp only [hp, mul_pow, single_pow, one_pow, map_pow, Finsupp.prod, prod_mul_distrib,
      prod_single, Finset.prod_const_one]
    rw [mul_mul_mul_comm, single_mul_single, one_mul]
    congr 3
    funext s
    rw [totalDegree, Finsupp.sum, Finset.sum_apply]
    refine sum_congr rfl fun w _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  obtain ⟨hc1, hc2⟩ := hC.coeff_single_mul_rootPolynomialHom (totalDegree ν + C.rho) T
  rw [hprod, fermionicSum]
  by_cases hex : ∃ β, totalDegree ν - y = C.natWeight β
  swap
  · rw [hc2 _ fun d hd => hex ⟨d, by linear_combination -hd⟩, Int.cast_zero,
      finsum_mem_eq_zero_of_forall_eq_zero]
    intro N hN
    refine absurd ⟨Finsupp.equivFunOnFinite.symm fun i => (totalDegree N i).toNat, ?_⟩ hex
    rw [← (show C.toWeight (totalDegree N) = _ from hN), natWeight]
    congr 1
    funext i
    refine (Int.toNat_of_nonneg ?_).symm
    refine sum_nonneg fun w _ => ?_
    dsimp only
    split_ifs <;> positivity
  obtain ⟨β, hβ⟩ := hex
  rw [show y + C.rho = totalDegree ν + C.rho - C.natWeight β by rw [← hβ]; abel, hc1]
  set n := Finsupp.degree β + 1 with hn
  let e : I × Fin n ↪ I × ℕ+ :=
    ⟨fun b => (b.1, Nat.succPNat b.2), fun b c h => by
      simp only [Prod.ext_iff, Nat.succPNat_inj, Fin.val_inj] at h
      exact Prod.ext h.1 h.2⟩
  have he : ∀ b, (e b).1 = b.1 ∧ ((e b).2 : ℕ) = (b.2 : ℕ) + 1 := fun b => ⟨rfl, rfl⟩
  let emb : (I × Fin n → ℕ) → ((I × ℕ+) →₀ ℕ) := fun N =>
    Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm N)
  have hdeg : ∀ N i, totalDegree (emb N) i =
      ((∑ l : Fin n, N (i, l) * ((l : ℕ) + 1) : ℕ) : ℤ) := by
    intro N i
    rw [totalDegree, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun _ => by simp,
      Fintype.sum_prod_type, sum_eq_single i]
    · rw [Nat.cast_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [if_pos (he (i, l)).1, Finsupp.coe_equivFunOnFinite_symm, (he (i, l)).2]
      push_cast
      ring
    · intro j _ hj
      exact sum_eq_zero fun l _ => by rw [if_neg (show (e (j, l)).1 ≠ i from hj)]
    · simp
  set S := (Fintype.piFinset fun _ : I × Fin n => range n).filter
    (fun N => ∀ i, ∑ l : Fin n, N (i, l) * ((l : ℕ) + 1) = β i) with hS
  have hset : {N : (I × ℕ+) →₀ ℕ | C.toWeight (totalDegree N) = totalDegree ν - y} =
      ↑(S.image emb) := by
    ext N
    rw [Set.mem_ofPred_eq, hβ, natWeight, coe_image, Set.mem_image]
    refine ⟨fun h => ?_, ?_⟩
    · have hdN := congrFun (hC.toWeight_injective h)
      have hsmall : ∀ w, N w ≠ 0 → (w.2 : ℕ) < n ∧ N w < n := by
        intro w hw
        have h1 : ((w.2 : ℕ) : ℤ) * N w ≤ totalDegree N w.1 := by
          refine le_trans ?_ (single_le_sum (fun v _ => ?_) (Finsupp.mem_support_iff.2 hw))
          · dsimp only
            rw [if_pos rfl]
          · dsimp only
            split_ifs <;> positivity
        rw [hdN] at h1
        have h2 : (w.2 : ℕ) * N w ≤ β w.1 := by exact_mod_cast h1
        have h3 : β w.1 ≤ Finsupp.degree β := Finsupp.le_degree _ _
        have h4 := Nat.le_mul_of_pos_right (w.2 : ℕ) (Nat.pos_of_ne_zero hw)
        have h5 := Nat.le_mul_of_pos_left (N w) w.2.pos
        omega
      have hN : emb (fun b => N (e b)) = N := by
        refine Finsupp.ext fun w => ?_
        by_cases hw : w ∈ Set.range e
        · obtain ⟨b, rfl⟩ := hw
          simp [emb]
        · rw [show emb (fun b => N (e b)) w = 0 from Finsupp.embDomain_of_notMem_range _ _ _ hw]
          by_contra hne
          refine hw ⟨(w.1, ⟨(w.2 : ℕ) - 1, by have := (hsmall w (Ne.symm hne)).1; omega⟩), ?_⟩
          refine Prod.ext rfl (PNat.eq ?_)
          have := w.2.pos
          change (w.2 : ℕ) - 1 + 1 = w.2
          omega
      refine ⟨fun b => N (e b), mem_coe.2 (mem_filter.2
        ⟨Fintype.mem_piFinset.2 fun b => mem_range.2 ?_, fun i => ?_⟩), hN⟩
      · rcases eq_or_ne (N (e b)) 0 with h0 | h0
        · omega
        · exact (hsmall _ h0).2
      · have := hdeg (fun b => N (e b)) i
        rw [hN, hdN] at this
        exact_mod_cast this.symm
    · rintro ⟨N, hN, rfl⟩
      congr 1
      funext i
      rw [hdeg, (mem_filter.1 hN).2 i]
  rw [hset, finsum_mem_coe_finset, sum_image fun N _ M _ h =>
    Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective e h)]
  have hterm : ∀ N : I × Fin n → ℕ,
      ∏ w ∈ (emb N).support, polyBinomial (C.vacancy ν (emb N) w.1 w.2) (emb N w) =
        ∏ b, Ring.choose (((((ν.mapDomain (Prod.map id PNat.val)).sum fun w m =>
            (m : ℤ) * Fermionic.levelPairing w.1 w.2 b.1 ((b.2 : ℕ) + 1)) +
          ∑ c, (N c : ℤ) * Fermionic.coupling C.cartan c.1 ((c.2 : ℕ) + 1) b.1 ((b.2 : ℕ) + 1) +
            N b : ℤ)) : ℚ) (N b) := by
    intro N
    simp only [emb, Finsupp.support_embDomain, prod_map]
    rw [← prod_subset (subset_univ (Finsupp.equivFunOnFinite.symm N).support) fun b _ hb => ?_]
    · refine prod_congr rfl fun b _ => ?_
      rw [Finsupp.embDomain_apply_self, C.vacancy_eq_sum_coupling ν e he N b,
        polyBinomial_eq_choose,
        Finsupp.coe_equivFunOnFinite_symm, ← Int.cast_natCast (R := ℚ), ← Int.cast_add]
    · rw [Finsupp.notMem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hb
      rw [hb, Ring.choose_zero_right]
  rw [sum_congr rfl fun N _ => hterm N, hS, hQ.sum_binomial_eq_coeff C.cartan_diag C.cartan_nonpos
    (fun i j h => C.cartan_eq_zero_comm h) C.d C.symm C.d_pos _ β (Nat.lt_succ_self _)]
  rw [show ((MvPolynomial.coeff β T : ℤ) : ℚ) =
    MvPolynomial.coeff β (MvPolynomial.map (Int.castRingHom ℚ) T) from
      ((MvPolynomial.coeff_map (Int.castRingHom ℚ) T β).symm)]
  congr 1
  rw [hT, map_mul, RingHom.map_det, map_finsuppProd,
    Finsupp.prod_mapDomain_index_inj (Function.injective_id.prodMap PNat.coe_injective)]
  congr 1
  · simp [map_pow]
  · congr 1
    refine Matrix.ext fun i j => MvPolynomial.ext _ _ fun d => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.coeff_add,
      Fermionic.coeff_weightDerivation, MvPolynomial.coeff_map, MvPolynomial.coeff_map, hP]
    split_ifs with h
    · subst h
      rw [MvPolynomial.coeff_map]
      simp
      ring
    · simp

end CartanDatum

end QuantumGroup
