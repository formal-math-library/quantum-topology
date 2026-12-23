/-
The operators of the exponential module on a polynomial ring.
-/
import Canon.RingTheory.WeylAlgebra.Holonomic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Twisted partial derivatives of polynomials

On `k[X_i]` let `∂_i` act by `p ↦ ∂p/∂X_i + c i • p`, as it does on the pullback of the
exponential module along the linear form with coefficients `c`.

## Main results

* `ExponentialOperator.bijective_derivation_add_one`: for a derivation `δ` that lowers degrees,
  `δ + 1` is bijective.
* `ExponentialOperator.injective_pderiv_add_smul`: a twisted derivative with `c ≠ 0` is
  injective, so the exponential module has no horizontal section.
* `ExponentialOperator.eq_bot_or_eq_top`: in characteristic zero the twisted operators have no
  common invariant subspace, so the module is simple.
* `ExponentialOperator.isHolonomic_of_degree`: a module structure on `k[X_i]` in which the
  generators raise degrees by at most one is holonomic.
-/

open MvPolynomial

noncomputable section

namespace ExponentialOperator

variable {k : Type*} [Field k] {ι : Type*}

theorem totalDegree_pderiv_lt {i : ι} {p : MvPolynomial ι k} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨s, hs, hdeg⟩ := (pderiv i p).support.exists_mem_eq_sup
    (support_nonempty.2 h) fun t => t.sum fun _ e => e
  change (pderiv i p).totalDegree = _ at hdeg
  rw [mem_support_iff, coeff_pderiv] at hs
  have hmem : s + Finsupp.single i 1 ∈ p.support := mem_support_iff.2 (left_ne_zero_of_mul hs)
  have hle := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

/-- A finite combination of partial derivatives lowers the degree of a nonzero value. -/
theorem totalDegree_sum_smul_pderiv_lt [Fintype ι] (c : ι → k) {p : MvPolynomial ι k}
    (h : ∑ i, c i • pderiv i p ≠ 0) : (∑ i, c i • pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, pderiv i p ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Finset.sum_eq_zero fun i _ => by rw [hc i, smul_zero])
  have hp : 0 < p.totalDegree := (Nat.zero_le _).trans_lt (totalDegree_pderiv_lt hi)
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hp).2 fun j _ => ?_
  by_cases hj : pderiv j p = 0
  · simp [hj, hp]
  · exact (totalDegree_smul_le _ _).trans_lt (totalDegree_pderiv_lt hj)

/-- If `δ` lowers the degree of every polynomial that it does not kill, `δ + 1` is bijective. -/
theorem bijective_add_one (δ : Module.End k (MvPolynomial ι k))
    (hδ : ∀ p, δ p ≠ 0 → (δ p).totalDegree < p.totalDegree) :
    Function.Bijective (δ + 1 : Module.End k (MvPolynomial ι k)) := by
  have hnil : ∀ (n : ℕ) (p : MvPolynomial ι k), p.totalDegree < n → (δ ^ n) p = 0 := by
    intro n
    induction n with
    | zero => exact fun p hp => absurd hp (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp
      rw [pow_succ, Module.End.mul_apply]
      by_cases h : δ p = 0
      · rw [h, map_zero]
      · exact ih _ ((hδ p h).trans_le (Nat.lt_succ_iff.1 hp))
  have hpow : ∀ (p : MvPolynomial ι k) (n : ℕ), δ p = -p → (δ ^ n) p = (-1 : k) ^ n • p := by
    intro p n h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, h, map_neg, ih, pow_succ, mul_neg, mul_one, neg_smul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun p => ?_⟩
  · have h := hpow p (p.totalDegree + 1) (eq_neg_of_add_eq_zero_left (by simpa using hp))
    rw [hnil _ p (Nat.lt_succ_self _)] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  · suffices h : ∀ (n : ℕ) (p : MvPolynomial ι k), (δ ^ n) p = 0 →
        ∃ q, (δ + 1 : Module.End k (MvPolynomial ι k)) q = p from
      h _ p (hnil _ p (Nat.lt_succ_self _))
    intro n
    induction n with
    | zero => exact fun p hp => ⟨0, by simpa using hp.symm⟩
    | succ n ih =>
      intro p hp
      obtain ⟨q, hq⟩ := ih (δ p) (by rwa [pow_succ, Module.End.mul_apply] at hp)
      refine ⟨p - q, ?_⟩
      rw [map_sub, hq]
      simp

/-- For a vector with coordinates `v`, the derivative along `v` plus one is bijective. -/
theorem bijective_derivation_add_one [Fintype ι] (v : ι → k) :
    Function.Bijective
      (∑ i, v i • (pderiv i).toLinearMap + 1 : Module.End k (MvPolynomial ι k)) :=
  bijective_add_one _ fun p hp => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Derivation.coeFn_coe] at hp ⊢
    exact totalDegree_sum_smul_pderiv_lt v hp

/-- A twisted derivative with a nonzero twist is injective. -/
theorem injective_pderiv_add_smul {c : k} (hc : c ≠ 0) (i : ι) :
    Function.Injective
      ((pderiv i).toLinearMap + c • 1 : Module.End k (MvPolynomial ι k)) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  simp only [LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.smul_apply,
    Module.End.one_apply] at hp
  by_contra hp0
  by_cases h : pderiv i p = 0
  · rw [h, zero_add] at hp
    exact hp0 ((smul_eq_zero.1 hp).resolve_left hc)
  · refine (totalDegree_pderiv_lt h).ne ?_
    rw [eq_neg_of_add_eq_zero_left hp, totalDegree_neg]
    refine le_antisymm (totalDegree_smul_le _ _) ?_
    calc p.totalDegree = (c⁻¹ • c • p).totalDegree := by rw [inv_smul_smul₀ hc]
      _ ≤ (c • p).totalDegree := totalDegree_smul_le _ _

/-- In characteristic zero a nonzero subspace of polynomials that is stable under every
variable and every twisted derivative is everything. -/
theorem eq_bot_or_eq_top [CharZero k] (c : ι → k) (N : Submodule k (MvPolynomial ι k))
    (hX : ∀ i, ∀ p ∈ N, X i * p ∈ N) (hD : ∀ i, ∀ p ∈ N, pderiv i p + c i • p ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun hN => ?_
  have hd : ∀ i, ∀ p ∈ N, pderiv i p ∈ N := fun i p hp => by
    have h := N.sub_mem (hD i p hp) (N.smul_mem (c i) hp)
    rwa [add_sub_cancel_right] at h
  have hone : ∀ (n : ℕ) (p : MvPolynomial ι k), p ∈ N → p ≠ 0 → p.totalDegree ≤ n →
      (1 : MvPolynomial ι k) ∈ N := by
    intro n
    induction n with
    | zero =>
      intro p hp hp0 hdeg
      rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hdeg)] at hp hp0
      have h := N.smul_mem (coeff 0 p)⁻¹ hp
      rwa [smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ (fun h => hp0 (by rw [h, map_zero])),
        map_one] at h
    | succ n ih =>
      intro p hp hp0 hdeg
      by_cases hz : p.totalDegree = 0
      · exact ih p hp hp0 (by omega)
      obtain ⟨s, hs, hsum⟩ := p.support.exists_mem_eq_sup
        (support_nonempty.2 hp0) fun t => t.sum fun _ e => e
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hz ?_
        change p.support.sup (fun t => t.sum fun _ e => e) = 0
        rw [hsum, show s = 0 from Finsupp.ext hc]
        simp
      have hne : pderiv i p ≠ 0 := fun h => by
        have h' := congrArg (coeff (s - Finsupp.single i 1)) h
        rw [coeff_pderiv, tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)), coeff_zero] at h'
        rcases mul_eq_zero.1 h' with h' | h'
        · exact (mem_support_iff.1 hs) h'
        · exact Nat.cast_add_one_ne_zero _ h'
      exact ih _ (hd i p hp) hne (by have := totalDegree_pderiv_lt hne; omega)
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  refine eq_top_iff.2 fun q _ => ?_
  induction q using MvPolynomial.induction_on with
  | C a => simpa [smul_eq_C_mul] using N.smul_mem a (hone _ p hp hp0 le_rfl)
  | add q q' hq hq' => exact N.add_mem (hq trivial) (hq' trivial)
  | mul_X q i hq => rw [mul_comm]; exact hX i q (hq trivial)

/-- A module over the Weyl algebra on polynomials, generated by one element, whose generators
raise the degree by at most one, is holonomic. -/
theorem isHolonomic_of_degree [Fintype ι] [Module (WeylAlgebra k ι) (MvPolynomial ι k)]
    [IsScalarTower k (WeylAlgebra k ι) (MvPolynomial ι k)]
    (hfin : Module.Finite (WeylAlgebra k ι) (MvPolynomial ι k))
    (hX : ∀ i (p : MvPolynomial ι k), ((WeylAlgebra.X i : WeylAlgebra k ι) • p).totalDegree ≤ p.totalDegree + 1)
    (hD : ∀ i (p : MvPolynomial ι k), ((WeylAlgebra.D i : WeylAlgebra k ι) • p).totalDegree ≤ p.totalDegree + 1) :
    WeylAlgebra.IsHolonomic k ι (MvPolynomial ι k) := by
  classical
  refine ⟨hfin, fun S => ?_⟩
  let D := S.sup totalDegree
  refine ⟨(D + 1) ^ Fintype.card ι, fun p => ?_⟩
  have hstep : ∀ (q : ℕ), ∀ a ∈ WeylAlgebra.bernsteinFiltration k ι q, ∀ f : MvPolynomial ι k,
      f.totalDegree ≤ D → (a • f).totalDegree ≤ D + q := by
    have hgen : ∀ a ∈ Submodule.span k
        (insert (1 : WeylAlgebra k ι) (Set.range WeylAlgebra.X ∪ Set.range WeylAlgebra.D)),
        ∀ f : MvPolynomial ι k, (a • f).totalDegree ≤ f.totalDegree + 1 := by
      intro a ha f
      induction ha using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [one_smul]; omega
        · exact hX i f
        · exact hD i f
      | zero => simp
      | add x y _ _ h h' =>
        rw [add_smul]
        exact (totalDegree_add _ _).trans (max_le h h')
      | smul c x _ h =>
        rw [smul_assoc]
        exact (totalDegree_smul_le _ _).trans h
    intro q
    induction q with
    | zero =>
      intro a ha f hf
      rw [WeylAlgebra.bernsteinFiltration, pow_zero, Submodule.mem_one] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [algebraMap_smul]
      exact (totalDegree_smul_le _ _).trans (by simpa using hf)
    | succ q ih =>
      intro a ha f hf
      rw [WeylAlgebra.bernsteinFiltration, pow_succ'] at ha
      induction ha using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        rw [mul_smul]
        exact (hgen x hx _).trans (Nat.succ_le_succ (ih y hy f hf))
      | add x _ y _ h h' =>
        rw [add_smul]
        exact (totalDegree_add _ _).trans (max_le h h')
  have hle : Submodule.span k (Set.image2 (· • ·)
      (WeylAlgebra.bernsteinFiltration k ι p : Set (WeylAlgebra k ι))
      (S : Set (MvPolynomial ι k))) ≤ restrictDegree ι k (D + p) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, f, hf, rfl⟩
    exact restrictTotalDegree_le_restrictDegree _ _ _ ((mem_restrictTotalDegree _ _ _).2
      (hstep p a ha f (Finset.le_sup (f := totalDegree) hf)))
  refine (Submodule.rank_mono hle).trans ?_
  let e : {s : ι →₀ ℕ | ∀ a, s a ≤ D + p} ≃ (ι → Fin (D + p + 1)) :=
    { toFun := fun s a => ⟨s.1 a, Nat.lt_succ_of_le (s.2 a)⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm fun a => (f a : ℕ),
        fun a => Nat.le_of_lt_succ (f a).2⟩
      left_inv := fun s => Subtype.ext <| Finsupp.ext fun a => rfl
      right_inv := fun f => rfl }
  have hB : Module.rank k (restrictDegree ι k (D + p))
      = ((D + p + 1) ^ Fintype.card ι : ℕ) := by
    change Module.rank k (restrictSupport k {s : ι →₀ ℕ | ∀ a, s a ≤ D + p}) = _
    have : Finite {s : ι →₀ ℕ | ∀ a, s a ≤ D + p} := Finite.of_equiv _ e.symm
    have := Module.Finite.of_basis (basisRestrictSupport k {s : ι →₀ ℕ | ∀ a, s a ≤ D + p})
    rw [← Module.finrank_eq_rank, Module.finrank_eq_nat_card_basis
      (basisRestrictSupport k {s : ι →₀ ℕ | ∀ a, s a ≤ D + p}), Nat.card_congr e]
    simp [Nat.card_eq_fintype_card]
  rw [hB, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (by nlinarith) _

end ExponentialOperator
