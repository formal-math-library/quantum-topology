/-
Macdonald polynomials at roots of unity for the partitions of the alcove.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Specialisation
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Pairing
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldOperator

/-!
# Macdonald polynomials at roots of unity

Let `q = c²` be a primitive `M`-th root of unity and `v² = q^β`.  A partition with at most
`N = n + 1` parts and `μ_1 - μ_N + β N ≤ M` has a symmetric monic triangular eigenvector of the
symmetric functions of the `Y`, with non-zero value at `t^(-ρ)`: the value of the integral form
divided by `boxNorm` when `μ_N = 0`, and otherwise a multiple of that of the partition without
its full columns.

## Main definitions

* `DAHA.TypeA.degreeTwist`: the map `X^a ↦ q^(-∑ a_j) X^a`.
* `DAHA.TypeA.partitionPoint`: the residues `β j - μ_(j+1)` of the spectral point of `μ`.

## Main results

* `DAHA.TypeA.exists_specialised_macdonald`: the eigenvector, as a value of the generic one.
* `DAHA.TypeA.exists_isPointEigenvector`: one at every admissible point.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K₀ K : Type*} [Field K₀] [Field K] {n M β : ℕ} {c₀ v₀ : K₀ˣ} {c v q : Kˣ}

/-! ### The products over the boxes -/

/-- A monomial `q^a` with `0 < |a| < M` is not `1`. -/
theorem zpow_ne_one_of_natAbs_lt (hq : IsPrimitiveRoot q M) {a : ℤ} (h0 : a ≠ 0)
    (h : a.natAbs < M) : q ^ a ≠ 1 := fun ha => by
  have hd := (hq.zpow_eq_one_iff_dvd a).1 ha
  have := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at this
  have := Nat.le_of_dvd (Int.natAbs_pos.2 h0) this
  omega

/-- Two powers of `q` and `t = q^β` with exponents closer than `M` are different. -/
theorem sub_pow_ne_zero_of_lt (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β) {a b : ℕ}
    (h0 : 0 < a + β * b) (h : a + β * b < M) :
    ((q ^ (-(a : ℤ)) : Kˣ) : K) - ((v : K) ^ 2) ^ b ≠ 0 := by
  intro he
  rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, ht,
    ← pow_mul, ← zpow_natCast q (β * b)] at he
  refine zpow_ne_one_of_natAbs_lt hq (a := ((a + β * b : ℕ) : ℤ)) (by omega)
    (by rwa [Int.natAbs_natCast]) ?_
  rw [Nat.cast_add, zpow_add, ← he, ← zpow_add, add_neg_cancel, zpow_zero]

/-- `boxNorm` is not zero below the order of `q`. -/
theorem boxNorm_ne_zero_of_isPrimitiveRoot (hβ : 0 < β) (hq : IsPrimitiveRoot q M)
    (ht : v ^ 2 = q ^ β) {μ : YoungDiagram} (h : μ.rowLen 0 + β * μ.colLen 0 ≤ M) :
    boxNorm q v μ ≠ 0 := by
  refine prod_ne_zero_iff.2 fun ⟨i, j⟩ hb => ?_
  rw [YoungDiagram.mem_cells] at hb
  have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.1 hb
  have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hb
  have hr := μ.rowLen_anti 0 i (Nat.zero_le i)
  have hc := μ.colLen_anti 0 j (Nat.zero_le j)
  have hm : β * (μ.colLen j - i) ≤ β * μ.colLen 0 := Nat.mul_le_mul_left β (by omega)
  have hp : 0 < β * (μ.colLen j - i) := Nat.mul_pos hβ (by omega)
  have hz : ((μ.rowLen i : ℤ) - j - 1) = ((μ.rowLen i - j - 1 : ℕ) : ℤ) := by omega
  simp only [hz]
  exact sub_pow_ne_zero_of_lt hq ht (by omega) (by omega)

/-- The product over the boxes at `a = t^N` is not zero below the order of `q`. -/
theorem boxValue_eval_ne_zero_of_isPrimitiveRoot (hβ : 0 < β) (hq : IsPrimitiveRoot q M)
    (ht : v ^ 2 = q ^ β) {μ : YoungDiagram} {L : ℕ} (hn : μ.colLen 0 ≤ L)
    (h : μ.rowLen 0 + β * L ≤ M) :
    (boxValue q v μ).eval (((v : K) ^ 2) ^ L) ≠ 0 := by
  rw [boxValue, Polynomial.eval_prod]
  refine prod_ne_zero_iff.2 fun ⟨i, j⟩ hb => ?_
  rw [YoungDiagram.mem_cells] at hb
  have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.1 hb
  have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hb
  have hr := μ.rowLen_anti 0 i (Nat.zero_le i)
  have hc := μ.colLen_anti 0 j (Nat.zero_le j)
  have hm : β * (L - i) ≤ β * L := Nat.mul_le_mul_left β (by omega)
  have hp : 0 < β * (L - i) := Nat.mul_pos hβ (by omega)
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [show ((v : K) ^ 2) ^ L = ((v : K) ^ 2) ^ i * ((v : K) ^ 2) ^ (L - i) by
      rw [← pow_add]; congr 1; omega,
    mul_comm (((q ^ (-(j : ℤ))) : Kˣ) : K), ← mul_sub]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ v.ne_zero))
    (sub_pow_ne_zero_of_lt hq ht (by omega) (by omega))

/-! ### The product of all variables -/

/-- The algebra map `X^a ↦ q^(-∑ a_j) X^a`. -/
def degreeTwist (q : Kˣ) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single a.toAdd ((q ^ (-∑ j, a.toAdd j) : Kˣ) : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp [AddMonoidAlgebra.single_mul_single, Finset.sum_add_distrib, zpow_add, mul_comm] }

/-- The value on a monomial. -/
theorem degreeTwist_mon (q : Kˣ) (a : Exponent n) :
    degreeTwist q (mon a : Laurent K n) = ((q ^ (-∑ j, a j) : Kˣ) : K) • mon a := by
  simp [degreeTwist, mon, AddMonoidAlgebra.smul_single]

/-- It keeps symmetric polynomials symmetric. -/
theorem simpleSwap_degreeTwist (q : Kˣ) (i : Fin n) (f : Laurent K n) :
    simpleSwap i (degreeTwist q f) = degreeTwist q (simpleSwap i f) := by
  refine AlgHom.congr_fun (φ₁ := (simpleSwap i).toAlgHom.comp (degreeTwist q))
    (φ₂ := (degreeTwist q).comp (simpleSwap i).toAlgHom) (laurent_algHom_ext fun j => ?_) f
  simp [degreeTwist_mon, simpleSwap_mon, swapExponent_eps]
  simp [eps]

/-- `f(Y)` passes the product of all variables with `f` twisted by the degree. -/
theorem polynomialRep_yLaurent_leadingProd_mul (b g : Laurent K n) :
    scaledRep n q 1 v (yLaurent b) (leadingProd K n (n + 1) * g) =
      leadingProd K n (n + 1) * scaledRep n q 1 v (yLaurent (degreeTwist q b)) g := by
  let H : AddSubgroup (Exponent n) :=
    { carrier := {a | ∀ g, scaledRep n q 1 v (yLaurent (mon a)) (leadingProd K n (n + 1) * g) =
        leadingProd K n (n + 1) *
          scaledRep n q 1 v (yLaurent (degreeTwist q (mon a))) g}
      zero_mem' := fun g => by simp [mon_zero]
      add_mem' := fun {a b} ha hb g => by
        simp only [← mon_mul, map_mul, Module.End.mul_apply]
        rw [hb, ha]
      neg_mem' := fun {a} ha g => by
        have h2 : ∀ g, scaledRep n q 1 v (yLaurent (mon (-a)))
            (scaledRep n q 1 v (yLaurent (mon a)) g) = g := fun g => by
          rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mon_mul, neg_add_cancel, mon_zero,
            map_one, map_one, Module.End.one_apply]
        have h1 := ha (scaledRep n q 1 v (yLaurent (degreeTwist q (mon (-a)))) g)
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul, mon_mul, add_neg_cancel,
          mon_zero, map_one, map_one, map_one, Module.End.one_apply] at h1
        conv_lhs => rw [← h1, h2] }
  have hgen : ∀ j : Fin (n + 1), eps j ∈ H := fun j g => by
    rw [degreeTwist_mon, yLaurent_mon_eps, polynomialRep_y_leadingProd_mul j.is_le, map_smul,
      map_smul, LinearMap.smul_apply, yLaurent_mon_eps, mul_smul_comm,
      show ∑ k, eps j k = (1 : ℤ) by simp [eps], zpow_neg_one]
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, map_add, map_add,
      LinearMap.add_apply, mul_add]
  | single a x =>
    have hmem : a ∈ H := by
      have ha : a = ∑ j, a j • eps j := by
        funext k
        simp [eps, Finset.sum_apply, Pi.single_apply]
      rw [ha]
      exact H.sum_mem fun j _ => H.zsmul_mem (hgen j) _
    rw [show (AddMonoidAlgebra.single a x : Laurent K n) = x • mon a by
      simp [mon, AddMonoidAlgebra.smul_single]]
    simp only [map_smul, LinearMap.smul_apply, hmem g, mul_smul_comm]

/-- The product of all variables is symmetric. -/
theorem simpleSwap_leadingProd_all (i : Fin n) :
    simpleSwap i (leadingProd K n (n + 1)) = leadingProd K n (n + 1) :=
  simpleSwap_leadingProd le_rfl (by have := i.2; omega)

/-- The value at the spectral point of the diagram without its first column. -/
theorem spectralEval_degreeTwist {μ : YoungDiagram} (h : 0 < μ.rowLen n) (b : Laurent K n) :
    spectralEval q v (removeColumn μ).rowLen (degreeTwist q b) =
      spectralEval q v μ.rowLen b := by
  refine AlgHom.congr_fun (φ₁ := (spectralEval q v (removeColumn μ).rowLen).comp (degreeTwist q))
    (laurent_algHom_ext fun j => ?_) b
  have := μ.rowLen_anti j n j.is_le
  rw [AlgHom.comp_apply, degreeTwist_mon, map_smul, spectralEval_mon_eps, spectralEval_mon_eps,
    rowLen_removeColumn, smul_eq_mul, ← Units.val_mul, show ∑ k, eps j k = (1 : ℤ) by simp [eps],
    ← mul_assoc, ← zpow_add]
  congr 3
  omega

/-- A partition with `N` parts has `μ_N > 0` and conversely. -/
theorem colLen_le_of_rowLen_eq_zero {μ : YoungDiagram} {m : ℕ} (h : μ.rowLen m = 0) :
    μ.colLen 0 ≤ m := by
  by_contra hlt
  have := rowLen_pos_of_lt (μ := μ) (i := m) (by omega)
  omega

/-- **The Macdonald polynomial of a partition of the alcove at a root of unity**, as the value of
the generic one. -/
theorem exists_specialised_macdonald (h : IndependentParameters c₀ v₀) (hβ : 0 < β)
    (hq : IsPrimitiveRoot (c ^ 2) M) (ht : v ^ 2 = (c ^ 2) ^ β) :
    ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n →
      ∃ (P₀ : Laurent K₀ n) (P : Laurent K n) (d₀ : K₀) (d : K),
        IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ P₀ ∧ (d₀, d) ∈ parameterPairs c₀ v₀ c v ∧ d ≠ 0 ∧
        LaurentLifts (parameterPairs c₀ v₀ c v) (d₀ • P₀) (d • P) ∧
        (∀ i, simpleSwap i P = P) ∧ P.coeff (partitionExponent n μ) = 1 ∧
        (∀ a, P.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ) ∧ evalRho v P ≠ 0 ∧
        ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
          scaledRep n (c ^ 2) 1 v (yLaurent b) P =
            spectralEval (c ^ 2) v μ.rowLen b • P := by
  intro μ hn hk
  induction hm : μ.rowLen n generalizing μ with
  | zero =>
    obtain ⟨J₀, J, hJ, hP₀, hs, hlead, htri, hval, hY, -⟩ :=
      exists_specialised_integralForm h c v μ hn
    have hne : boxNorm (c ^ 2) v μ ≠ 0 :=
      boxNorm_ne_zero_of_isPrimitiveRoot hβ hq ht (by
        have := Nat.mul_le_mul_left β hn
        omega)
    have hne₀ : boxNorm (c₀ ^ 2) v₀ μ ≠ 0 := fun h0 => by
      have := hP₀.monic
      simp [h0] at this
    refine ⟨(boxNorm (c₀ ^ 2) v₀ μ)⁻¹ • J₀, (boxNorm (c ^ 2) v μ)⁻¹ • J, boxNorm (c₀ ^ 2) v₀ μ,
      boxNorm (c ^ 2) v μ, hP₀, boxNorm_mem_parameterPairs c₀ v₀ c v μ, hne, ?_,
      fun i => by rw [map_smul, hs], ?_, fun a ha => htri a fun h0 => ha ?_, ?_, fun b hb => ?_⟩
    · rwa [smul_inv_smul₀ hne₀, smul_inv_smul₀ hne]
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hlead, smul_eq_mul,
        inv_mul_cancel₀ hne]
    · simp [h0]
    · rw [map_smul, hval, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hne) (mul_ne_zero (Units.ne_zero _)
        (boxValue_eval_ne_zero_of_isPrimitiveRoot hβ hq ht hn (by omega)))
    · rw [map_smul, hY b hb, smul_comm]
  | succ m ih =>
    have hrow : ∀ j : Fin (n + 1), μ.rowLen j = (removeColumn μ).rowLen j + 1 := fun j => by
      have := μ.rowLen_anti j n j.is_le
      rw [rowLen_removeColumn]
      omega
    obtain ⟨P₀, P, d₀, d, hP₀, hd, hd0, hlift, hs, hlead, htri, hval, hY⟩ :=
      ih (removeColumn μ) ((colLen_removeColumn_le μ).trans hn) (by
          have := μ.rowLen_anti 0 n (Nat.zero_le n)
          rw [rowLen_removeColumn, rowLen_removeColumn]
          omega) (by rw [rowLen_removeColumn, hm, Nat.add_sub_cancel])
    have hpe : partitionExponent n μ =
        (fun _ => (1 : ℤ)) + partitionExponent n (removeColumn μ) := by
      funext j
      simp [partitionExponent, hrow, add_comm]
    refine ⟨leadingProd K₀ n (n + 1) * P₀, leadingProd K n (n + 1) * P, d₀, d,
      isMacdonaldPolynomial_of_eigen h.sq hn
        (fun i => by rw [map_mul, hP₀.symmetric, simpleSwap_leadingProd_all]) ?_ ?_,
      hd, hd0, ?_, fun i => by rw [map_mul, hs, simpleSwap_leadingProd_all], ?_, fun a ha => ?_,
      ?_, fun b hb => ?_⟩
    · rw [leadingProd_all_eq_mon, hpe, mon, AddMonoidAlgebra.coeff_single_mul_add, one_mul,
        hP₀.monic]
    · rw [macdonaldOperator_leadingProd_mul, hP₀.eigen, mul_smul_comm, smul_smul,
        macdonaldEigenvalue, macdonaldEigenvalue, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrow, ← Units.val_mul, ← mul_assoc, ← pow_succ']
    · rw [← mul_smul_comm d₀, ← mul_smul_comm d, leadingProd_all_eq_mon, leadingProd_all_eq_mon]
      exact (laurentLifts_mon _).mul hlift
    · rw [leadingProd_all_eq_mon, hpe, mon, AddMonoidAlgebra.coeff_single_mul_add, one_mul, hlead]
    · rw [leadingProd_all_eq_mon, mon, ← add_sub_cancel (fun _ => (1 : ℤ)) a,
        AddMonoidAlgebra.coeff_single_mul_add, one_mul] at ha
      obtain ⟨hnn, hd1, hd2⟩ := htri _ ha
      have hsum : ∀ k, k ≤ n + 1 → partialSum μ k = k + partialSum (removeColumn μ) k := by
        intro k hk
        have h1 : ∀ j ∈ Finset.range k, (μ.rowLen j : ℤ) = 1 + (removeColumn μ).rowLen j :=
          fun j hj => by
            rw [hrow ⟨j, by simp at hj; omega⟩]
            push_cast
            ring
        rw [partialSum, partialSum, Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp
      refine ⟨fun j => by have := hnn j; simp only [Pi.sub_apply] at this; omega, fun s => ?_, ?_⟩
      · have := hd1 s
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at this
        rw [hsum _ (by simpa using Finset.card_le_univ s)]
        omega
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one,
          Finset.card_univ, Fintype.card_fin] at hd2
        rw [hsum _ le_rfl]
        omega
    · rw [map_mul, leadingProd_all_eq_mon]
      refine mul_ne_zero ?_ hval
      simp [evalRho, mon]
    · rw [polynomialRep_yLaurent_leadingProd_mul, hY _ fun i => by rw [simpleSwap_degreeTwist, hb],
        mul_smul_comm, spectralEval_degreeTwist (by omega)]

/-! ### The points of the partitions -/

/-- The residues `β j - μ_(j+1)` of the spectral point of a partition. -/
def partitionPoint (n M β : ℕ) (μ : YoungDiagram) : Fin (n + 1) → ZMod M :=
  fun j => (((β : ℤ) * (j : ℕ) - μ.rowLen j : ℤ) : ZMod M)

/-- The evaluation at the point of `μ` is that at its spectral point. -/
theorem evalPoint_partitionPoint [NeZero M] (hq : q ^ M = 1) (ht : v ^ 2 = q ^ β)
    (μ : YoungDiagram) :
    evalPoint (pointCoord q v (partitionPoint n M β μ)) = spectralEval q v μ.rowLen := by
  refine laurent_algHom_ext fun j => ?_
  rw [evalPoint_mon_eps, spectralEval_mon_eps, pointCoord, partitionPoint, pow_val_eq_zpow hq,
    sub_eq_add_neg (2 * ((j : ℕ) : ℤ)), zpow_add v, zpow_mul v,
    show v ^ (2 : ℤ) = q ^ β from mod_cast ht,
    ← zpow_natCast q β, ← zpow_mul, sub_eq_add_neg, zpow_add]
  simp only [Units.val_mul]
  ring

/-- **Every admissible point is, up to order, the point of a partition of the alcove.** -/
theorem exists_partitionPoint [NeZero M] (hβ : 0 < β) (hM : β * (n + 1) < M)
    {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    ∃ (μ : YoungDiagram) (σ : Equiv.Perm (Fin (n + 1))), μ.colLen 0 ≤ n + 1 ∧
      μ.rowLen 0 + β * (n + 1) < M + μ.rowLen n ∧ p = partitionPoint n M β μ ∘ σ := by
  set r : Fin (n + 1) → ℕ := fun a => (p a - p 0).val
  set τ := Tuple.sort r
  set s := r ∘ τ
  have hs : Monotone s := Tuple.monotone_sort r
  have hgap : ∀ a b, a ≠ b → r a ≤ r b → β ≤ r b - r a := by
    intro a b hab hle
    have hd : (((r b - r a : ℕ)) : ZMod M) = p b - p a := by
      rw [Nat.cast_sub hle]
      simp [r]
    have hlt : r b - r a < M := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
    rcases lt_or_gt_of_ne hab with h | h
    · have := (hp a b h).1
      rwa [← hd, ZMod.val_natCast_of_lt hlt] at this
    · have hne : p b - p a ≠ 0 := sub_ne_zero.2 (hp.coord_ne hβ h)
      have h2 := (hp b a h).2
      rw [show p a - p b = -(p b - p a) by ring, ZMod.neg_val, if_neg hne, ← hd,
        ZMod.val_natCast_of_lt hlt] at h2
      omega
  have hstep : ∀ i : Fin n, s i.castSucc + β ≤ s i.succ := fun i => by
    have hle : s i.castSucc ≤ s i.succ := hs Fin.castSucc_lt_succ.le
    have := hgap (τ i.castSucc) (τ i.succ)
      (fun h => Fin.castSucc_lt_succ.ne (τ.injective h)) hle
    simp only [s, Function.comp_apply] at hle ⊢
    omega
  have hs0 : s 0 = 0 := by
    have h := hs (Fin.zero_le (τ.symm 0))
    simpa [s, r] using h
  have htop : ∀ j, s j + β < M := fun j => by
    by_cases h : τ j = 0
    · have : β * 1 ≤ β * (n + 1) := Nat.mul_le_mul_left β (by omega)
      simp only [s, r, Function.comp_apply, h, sub_self, ZMod.val_zero]
      omega
    · have := (hp 0 (τ j) (Fin.pos_iff_ne_zero.2 h)).2
      exact this
  set w := (-p 0).val with hw
  set f : ℕ → ℕ := fun j => w + M + β * min j n - s ⟨min j n, by omega⟩ with hf
  have hanti : Antitone f := antitone_nat_of_succ_le fun j => by
    rcases Nat.lt_or_ge j n with h | h
    · have h1 := hstep ⟨j, h⟩
      have h2 := htop ⟨j + 1, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h1
      simp only [hf, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), Nat.mul_succ,
        Nat.succ_eq_add_one] at h1 h2 ⊢
      omega
    · simp only [hf, min_eq_right h, min_eq_right (h.trans (Nat.le_succ j))]
      exact le_rfl
  set μ := YoungDiagram.ofRows (n + 1) f hanti
  have hrow : ∀ j : Fin (n + 1), μ.rowLen j = w + M + β * j - s j := fun j => by
    rw [YoungDiagram.rowLen_ofRows, if_pos j.2]
    simp only [hf, min_eq_left j.is_le, Fin.eta]
  refine ⟨μ, τ.symm, colLen_le_of_rowLen_eq_zero
    (by rw [YoungDiagram.rowLen_ofRows, if_neg (lt_irrefl _)]), ?_, funext fun a => ?_⟩
  · have h0 := hrow 0
    have hl := hrow (Fin.last n)
    have h1 := htop (Fin.last n)
    rw [Fin.val_zero, hs0, mul_zero] at h0
    rw [Fin.val_last] at hl
    rw [h0, hl, Nat.mul_succ]
    omega
  · have h1 := htop (τ.symm a)
    rw [Function.comp_apply, partitionPoint, hrow, Nat.cast_sub (by omega)]
    simp [s, r, w]
    ring

/-- **Every admissible point has an eigenvector.** -/
theorem exists_isPointEigenvector [NeZero M] (h : IndependentParameters c₀ v₀) (hβ : 0 < β)
    (hq : IsPrimitiveRoot (c ^ 2) M) (ht : v ^ 2 = (c ^ 2) ^ β) (hM : β * (n + 1) < M)
    {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    ∃ P : Laurent K n, IsPointEigenvector (c ^ 2) v p P := by
  obtain ⟨μ, σ, hn, hk, hσ⟩ := exists_partitionPoint hβ hM hp
  obtain ⟨-, P, -, -, -, -, -, -, hs, -, -, hval, hY⟩ :=
    exists_specialised_macdonald h hβ hq ht μ hn hk.le
  refine ⟨P, hs, hval, fun b hb => ?_⟩
  rw [hY b hb, ← evalPoint_partitionPoint hq.pow_eq_one ht μ]
  refine congrArg (· • P) (algHom_apply_eq_of_symmetric hb σ fun j => ?_).symm
  rw [evalPoint_mon_eps, evalPoint_mon_eps, hσ]
  rfl

end DAHA.TypeA
