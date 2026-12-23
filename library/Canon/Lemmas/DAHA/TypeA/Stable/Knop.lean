/-
Integral forms of the symmetric Macdonald polynomials, stable in the rank.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.RaisedPartition
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldOperator
import Canon.Lemmas.DAHA.TypeA.Stable.Symmetrizer
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldFamily

/-!
# Integral forms

For a partition `μ` the symmetrisation of its raised family is one symmetric stable family `J`
with coefficients in `ℤ[q⁻¹, t]` that is, in every rank, the Macdonald polynomial times the
product of `q^(-arm) - t^(leg + 1)` over the boxes.

Departure from Knop's recursion: the leading coefficient is not followed through the operators;
at `N` equal to the length of `μ` it is compared with that of the partition without its first
column, through the uniqueness of the eigenfunction and the values at `t^(-ρ)`.

## Main results

* `DAHA.TypeA.exists_integralForm`: the family `J`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n p : ℕ} {q v c : Kˣ} {A : Subring K}

/-- The product of all variables as a monomial. -/
theorem leadingProd_all_eq_mon (K : Type*) [Field K] (n : ℕ) :
    leadingProd K n (n + 1) = mon fun _ => 1 := by
  rw [leadingProd, ← Fin.prod_univ_eq_prod_range]
  simp only [laurentVar_val, mon, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  funext j
  simp [eps, Finset.sum_apply, Pi.single_apply]

/-- The symmetrisation passes a factor that is symmetric beyond `p`. -/
theorem symmetrizeFrom_mul (v : Kˣ) (hp : p ≤ n) {g : Laurent K n}
    (hg : ∀ i : Fin n, p ≤ i → simpleSwap i g = g) (f : Laurent K n) :
    symmetrizeFrom v p n (g * f) = g * symmetrizeFrom v p n f := by
  rw [symmetrizeFrom_apply, symmetrizeFrom_apply, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [downFrom_mul v (by omega) hg, mul_smul_comm]

/-- The properties kept by the symmetrisations, for the slots from `p` on. -/
def IsSymmetrizedFrom (q v c : Kˣ) (μ : YoungDiagram) (p : ℕ) (g : Laurent K n) : Prop :=
  (∀ j, p ≤ j → j < n → (heckeUnit (n := n) v j).val g = (v : K) • g) ∧
    g ∈ degreePart K n μ.card ∧
    ((v ^ (n * μ.card) : Kˣ) : K) * evalRho v g =
      rowValue q v μ (μ.colLen 0) n *
        ∏ i ∈ Finset.Ico p (μ.colLen 0), (1 - ((v : K) ^ 2) ^ (n + 1 - i)) ∧
    (∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
      scaledRep n q 1 v (yLaurent b) g = spectralEval q v μ.rowLen b • g) ∧
    minusTwist (q := q) (e := 1) (v := v) c g = (twistScalar c v n μ : K) • g

/-- One symmetrisation. -/
theorem IsSymmetrizedFrom.symmetrize (hv : (v : K) ^ 2 ≠ 1) {μ : YoungDiagram} {g : Laurent K n}
    (h : IsSymmetrizedFrom q v c μ (p + 1) g) (hp : p ≤ n) (hpL : p < μ.colLen 0) :
    IsSymmetrizedFrom q v c μ p (symmetrizeFrom v p n g) := by
  obtain ⟨hT, hd, hR, hY, hκ⟩ := h
  refine ⟨fun j h1 h2 => heckeUnit_symmetrizeFrom (fun i h3 h4 => hT i (by omega) h4) h1 h2,
    symmetrizeFrom_mem_degreePart v hd, ?_, fun b hb => ?_, ?_⟩
  · rw [evalRho_symmetrizeFrom hv hp, Finset.prod_eq_prod_Ico_succ_bot hpL,
      show n - p + 1 = n + 1 - p by omega, mul_left_comm, hR]
    ring
  · exact symmetrizeFrom_eigen _ (fun i _ hi x => polynomialRep_yLaurent_heckeUnit hb hi x)
      (hY b hb)
  · exact symmetrizeFrom_eigen _ (fun i _ _ x => (minusTwist_heckeUnit i x).1) hκ

/-- The raised eigenvector of a partition before symmetrisation. -/
theorem isSymmetrizedFrom_raised {μ : YoungDiagram} {φ : Family K}
    (h : IsRaised A q v c (rowSlots μ (μ.colLen 0)) μ.card (rowValue q v μ (μ.colLen 0))
      (fun n => twistScalar c v n μ) φ) (hn : μ.colLen 0 ≤ n + 1) :
    IsSymmetrizedFrom q v c μ (μ.colLen 0) (leadingProd K n (μ.colLen 0) * φ n) := by
  obtain ⟨-, h⟩ := h
  simp only [length_rowSlots] at h
  obtain ⟨he, hT, hd, hR, hκ⟩ := h n hn
  refine ⟨hT, hd, by rw [hR, Finset.Ico_self, Finset.prod_empty, mul_one], fun b hb => ?_, hκ⟩
  set L := μ.colLen 0 with hL
  let F : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨if (i : ℕ) < L then L - 1 - i else n + L - i, by
      have := i.2
      split_ifs <;> omega⟩
  have hF : Function.Involutive F := fun i => by
    have := i.2
    apply Fin.ext
    simp only [F]
    split_ifs <;> omega
  let χ : Laurent K n →ₐ[K] K := (spectralEval q v μ.rowLen).comp
    (AddMonoidAlgebra.domCongr K K
      ({ toEquiv := (Equiv.arrowCongr hF.toPerm (Equiv.refl ℤ)),
         map_add' := fun _ _ => rfl } : Exponent n ≃+ Exponent n)).toAlgHom
  have hχ : ∀ j, χ (mon (eps j)) = spectralEval q v μ.rowLen (mon (eps (F j))) := fun j => by
    simp only [χ, AlgHom.comp_apply, mon]
    refine congrArg (spectralEval q v μ.rowLen) ?_
    show AddMonoidAlgebra.domCongr K K _ (AddMonoidAlgebra.single (eps j) 1) = _
    rw [AddMonoidAlgebra.domCongr_single]
    congr 1
    funext k
    show eps j (F k) = eps (F j) k
    simp only [eps, Pi.single_apply]
    exact if_congr ⟨fun e => by rw [← e, hF k], fun e => by rw [e, hF j]⟩ rfl rfl
  have hb' : spectralEval q v μ.rowLen b = χ b :=
    algHom_apply_eq_of_symmetric hb hF.toPerm fun j => by
      rw [hχ]
      exact congrArg (fun i => spectralEval q v μ.rowLen (mon (eps i))) (hF j).symm
  rw [hb']
  refine polynomialRep_yLaurent_of_eigen
    (z := fun j => slotPoint q v n (rowSlots μ L) j) (fun j => he j (Nat.le_of_lt_succ j.2)) χ
    (fun j => ?_) b
  rw [hχ, spectralEval_mon_eps, hL, slotPoint_rowSlots μ (Nat.le_of_lt_succ j.2)]

variable (hgen : IndependentParameters q v) (hq : c * c = q) (hqA : ((q⁻¹ : Kˣ) : K) ∈ A)
  (ht : (v : K) ^ 2 ∈ A)

include hgen hq hqA ht in
/-- The symmetrised raised family. -/
theorem exists_symmetricForm (μ : YoungDiagram) :
    ∃ J ∈ stableFamilies A v 0, ∀ n, μ.colLen 0 ≤ n + 1 →
      IsSymmetrizedFrom q v c μ 0 (J n) := by
  obtain ⟨φ, hφ⟩ := exists_isRaised_rowSlots hgen.sq_ne_one hq hqA ht hgen μ
  suffices h : ∀ k ≤ μ.colLen 0, ∃ ψ ∈ stableFamilies A v (μ.colLen 0 - k), ∀ n,
      μ.colLen 0 ≤ n + 1 → IsSymmetrizedFrom q v c μ (μ.colLen 0 - k)
        (leadingProd K n (μ.colLen 0 - k) * ψ n) by
    obtain ⟨ψ, hψ, h⟩ := h _ le_rfl
    rw [Nat.sub_self] at hψ
    refine ⟨ψ, hψ, fun n hn => ?_⟩
    have := h n hn
    rwa [Nat.sub_self, leadingProd, Finset.prod_range_zero, one_mul] at this
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨φ, ?_, fun n hn => isSymmetrizedFrom_raised hφ hn⟩
    have := hφ.1
    rwa [length_rowSlots] at this
  | succ k ih =>
    intro hk
    obtain ⟨ψ, hψ, h⟩ := ih (by omega)
    set p := μ.colLen 0 - (k + 1) with hp
    have hp1 : μ.colLen 0 - k = p + 1 := by omega
    rw [hp1] at hψ h
    obtain ⟨ψ', hψ', he⟩ := exists_symmetrizeFrom ht hψ
    refine ⟨ψ', hψ', fun n hn => ?_⟩
    have h' := (h n hn).symmetrize hgen.sq_ne_one (show p ≤ n by omega) (by omega)
    rw [leadingProd, Finset.prod_range_succ, mul_assoc, ← leadingProd,
      symmetrizeFrom_mul v (show p ≤ n by omega)
        (fun i hi => simpleSwap_leadingProd (show p ≤ n + 1 by omega) (by omega)),
      ← he n (by omega)] at h'
    exact h'

/-- The product of the last boxes of the rows and the first-column factors completes a row. -/
theorem rowValue_mul_eq_eval_boxValue (μ : YoungDiagram) (hn : μ.colLen 0 ≤ n + 1) :
    rowValue q v μ (μ.colLen 0) n *
        ∏ i ∈ Finset.Ico 0 (μ.colLen 0), (1 - ((v : K) ^ 2) ^ (n + 1 - i)) =
      (boxValue q v μ).eval (((v : K) ^ 2) ^ (n + 1)) := by
  rw [eval_boxValue_eq μ le_rfl, rowValue, ← Finset.range_eq_Ico, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  obtain ⟨m, hm⟩ : ∃ m, μ.rowLen i = m + 1 :=
    ⟨μ.rowLen i - 1, by have := rowLen_pos_of_lt hi; omega⟩
  rw [hm, Nat.add_sub_cancel, Finset.prod_range_succ']
  have hpow : ((v : K) ^ 2) ^ i * ((v : K) ^ 2) ^ (n + 1 - i) = ((v : K) ^ 2) ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.prod_congr rfl fun j _ => show
      ((q ^ (-(((j + 1 : ℕ)) : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ i - ((v : K) ^ 2) ^ (n + 1) =
        ((q ^ (-((j : ℤ) + 1)) : Kˣ) : K) * ((v : K) ^ 2) ^ i - ((v : K) ^ 2) ^ (n + 1) by
      push_cast; rfl]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, one_mul, ← hpow]
  ring

include hgen hq hqA ht in
/-- **The integral form of the Macdonald polynomial of a partition, stable in the rank.** -/
theorem exists_integralForm (μ : YoungDiagram) :
    ∃ J : Family K, IsStable A v (μ.colLen 0) 0 J ∧ ∀ n, μ.colLen 0 ≤ n + 1 →
      (∀ i, simpleSwap i (J n) = J n) ∧ J n ∈ degreePart K n μ.card ∧
        (J n).coeff (partitionExponent n μ) = boxNorm q v μ ∧
        rowEval q v 0 (J n) = (boxValue q v μ).eval (((v : K) ^ 2) ^ (n + 1)) ∧
        (∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
          scaledRep n q 1 v (yLaurent b) (J n) = spectralEval q v μ.rowLen b • J n) ∧
        minusTwist (q := q) (e := 1) (v := v) c (J n) = (twistScalar c v n μ : K) • J n := by
  induction hd : μ.card using Nat.strong_induction_on generalizing μ with
  | _ d ih =>
  subst hd
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
  · obtain rfl := eq_bot_of_colLen_eq_zero h0
    refine ⟨1, ⟨1, one_mem _, fun _ _ => rfl⟩, fun n _ => ?_⟩
    have hφ : IsRaised A q v c (rowSlots ⊥ ((⊥ : YoungDiagram).colLen 0))
        (⊥ : YoungDiagram).card (rowValue q v ⊥ ((⊥ : YoungDiagram).colLen 0))
        (fun n => twistScalar c v n ⊥) 1 := by
      convert isRaised_nil A q v c using 1
      · simp [rowSlots, h0]
      · rfl
      · funext n; simp [rowValue, h0]
      · funext n; simp [twistScalar]
    obtain ⟨-, hd, -, hY, hκ⟩ := isSymmetrizedFrom_raised hφ (n := n) (by omega)
    simp only [h0, leadingProd, Finset.prod_range_zero, one_mul] at hd hY hκ
    refine ⟨fun i => map_one _, hd, ?_, ?_, hY, hκ⟩
    · rw [Pi.one_apply, show partitionExponent n (⊥ : YoungDiagram) = 0 from funext fun j => by
        simp [partitionExponent,
          YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (μ := ⊥) (j := j) (by omega)]]
      simp [boxNorm]
    · simp [boxValue]
  obtain ⟨J, hJ, hsym⟩ := exists_symmetricForm hgen hq hqA ht μ
  have hS : IsStable A v (μ.colLen 0) 0 J := ⟨J, hJ, fun _ _ => rfl⟩
  have main : ∀ n, μ.colLen 0 ≤ n + 1 → (∀ i, simpleSwap i (J n) = J n) ∧
      rowEval q v 0 (J n) = (boxValue q v μ).eval (((v : K) ^ 2) ^ (n + 1)) := fun n hn => by
    obtain ⟨hT, hdeg, hR, -, -⟩ := hsym n hn
    refine ⟨fun i => simpleSwap_eq_of_heckeUnit (hT i (Nat.zero_le _) i.2), ?_⟩
    have h := spectralEval_eq_mul_rowEval q v 0 hdeg
    rw [spectralEval_zero] at h
    rw [rowValue_mul_eq_eval_boxValue μ hn] at hR
    rw [← hR, h, ← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    push_cast
    simp
  refine ⟨J, hS, fun n hn => ⟨(main n hn).1, (hsym n hn).2.1, ?_, (main n hn).2,
    (hsym n hn).2.2.2.1, (hsym n hn).2.2.2.2⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, μ.colLen 0 = m + 1 := ⟨μ.colLen 0 - 1, by omega⟩
  rw [← padExponent_partitionExponent n (le_of_eq hm),
    hS.coeff_padExponent (le_of_eq hm) (by omega) (Nat.zero_le _)]
  set ν := removeColumn μ with hν
  have hcard : ν.card < μ.card := by
    have := card_eq_colLen_add μ
    rw [← hν] at this
    omega
  have hνl : ν.colLen 0 ≤ m + 1 := hm ▸ colLen_removeColumn_le μ
  obtain ⟨J', -, hJ'⟩ := ih ν.card hcard ν rfl
  obtain ⟨hsym', -, hcoeff', hval', hY', -⟩ := hJ' m hνl
  obtain ⟨hs, hval⟩ := main m (le_of_eq hm)
  set e := leadingProd K m (m + 1) with he
  set a := (J m).coeff (partitionExponent m μ) with ha
  have hrow : ∀ j : Fin (m + 1), μ.rowLen j = ν.rowLen j + 1 := fun j => by
    have := rowLen_pos_of_lt (μ := μ) (i := j) (by have := j.2; omega)
    rw [hν, rowLen_removeColumn]
    omega
  have hev : macdonaldEigenvalue m q v μ = (q : K) * macdonaldEigenvalue m q v ν := by
    rw [macdonaldEigenvalue, macdonaldEigenvalue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrow, ← Units.val_mul, ← mul_assoc, ← pow_succ']
  set F := boxNorm q v ν • J m - a • (e * J' m) with hFdef
  have hFs : ∀ i, simpleSwap i F = F := fun i => by
    rw [hFdef, map_sub, map_smul, map_smul, map_mul, hs, hsym',
      simpleSwap_leadingProd le_rfl (by have := i.2; omega)]
  have hFe : macdonaldOperator m q v F = macdonaldEigenvalue m q v μ • F := by
    rw [hFdef, map_sub, map_smul, map_smul, macdonaldOperator_leadingProd_mul,
      macdonaldOperator_of_eigen (hsym m (le_of_eq hm)).2.2.2.1,
      macdonaldOperator_of_eigen hY', hev, mul_smul_comm]
    module
  have hFc : F.coeff (partitionExponent m μ) = 0 := by
    have hpe : partitionExponent m μ = (fun _ => (1 : ℤ)) + partitionExponent m ν := by
      funext j
      simp [partitionExponent, hrow, add_comm]
    have hec : (e * J' m).coeff (partitionExponent m μ) = boxNorm q v ν := by
      rw [he, leadingProd_all_eq_mon, hpe, mon, AddMonoidAlgebra.coeff_single_mul_add, one_mul,
        hcoeff']
    simp only [hFdef, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul, hec, ← ha]
    ring
  have hF0 : F = 0 := by
    by_contra hne
    exact (triangular_of_eigen hgen hFs hne hFe).1 hFc
  have heval := congrArg (rowEval q v 0) hF0
  have hee : rowEval q v 0 e = ∏ i ∈ Finset.range (m + 1), ((v : K) ^ 2) ^ i := by
    rw [he, leadingProd, map_prod, ← Fin.prod_univ_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range (fun i => ((v : K) ^ 2) ^ i)]
    exact Finset.prod_congr rfl fun j _ => by
      rw [laurentVar_val, rowEval_mon_eps]
      simp
  rw [hFdef, map_sub, map_smul, map_smul, map_mul, hee, hval, hval', map_zero] at heval
  have hsplit : (boxValue q v μ).eval (((v : K) ^ 2) ^ (m + 1)) =
      (boxValue q v ν).eval (((v : K) ^ 2) ^ (m + 1)) *
        (∏ i ∈ Finset.range (m + 1), ((v : K) ^ 2) ^ i) *
        ∏ i ∈ Finset.range (m + 1),
          (((q ^ (-((μ.rowLen i : ℤ) - 1)) : Kˣ) : K) - ((v : K) ^ 2) ^ (m + 1 - i)) := by
    rw [eval_boxValue_eq μ (le_of_eq hm), eval_boxValue_eq ν hνl, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hrow ⟨i, hi⟩, Finset.prod_range_succ, mul_assoc]
    congr 1
    rw [mul_sub (((v : K) ^ 2) ^ i), ← pow_add, Nat.add_sub_cancel' hi.le, mul_comm]
    congr 3
    push_cast
    ring_nf
  rw [boxNorm_removeColumn, hm, ← hν]
  refine mul_left_cancel₀ (boxValue_eval_ne_zero hgen ν hνl) ?_
  refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun (i : ℕ) (_ : i ∈ Finset.range (m + 1)) =>
    pow_ne_zero i (pow_ne_zero 2 v.ne_zero)) ?_
  rw [smul_eq_mul, smul_eq_mul, hsplit] at heval
  linear_combination -heval

end DAHA.TypeA
