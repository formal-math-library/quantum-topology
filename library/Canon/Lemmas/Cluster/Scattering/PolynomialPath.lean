/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact

/-!
# Generic paths near a quadratic path

A quadratic immersed path becomes generic after a small multiple of a bend `q t • w`, with `q` a
polynomial that vanishes at the times whose points are to be kept, when these points lie on no
rational hyperplane. So two such points are joined by a generic path in any neighbourhood of their
segment, and three of them lie on one generic path unless a line through them passes the middle
one last or first.

## Main statements

* `Cluster.exists_isGenericPath_perturb`;
* `Cluster.exists_isGenericPath_segment`;
* `Cluster.exists_isGenericPath_through`.
-/

open scoped ContDiff Topology
open Matrix Polynomial

namespace Cluster

variable {ι : Type*} [Fintype ι]

/-- The values of a covector along `a + t • v + t ^ 2 • u`, as a polynomial. -/
noncomputable def pairingPolynomial (c : ι → ℤ) (a v u : ι → ℝ) : ℝ[X] :=
  C (intPairing c a) + C (intPairing c v) * X + C (intPairing c u) * X ^ 2

/-- Near an immersed quadratic path there is a generic path through its points at the zeros of a
polynomial, if these lie on no rational hyperplane. -/
theorem exists_isGenericPath_perturb {a v u : ι → ℝ} {q : ℝ[X]} (hq0 : q.eval 0 = 0)
    (hq1 : q.eval 1 = 0) (hq' : q.derivative.eval 0 ≠ 0)
    (hgen : ∀ t ∈ Set.Icc (0 : ℝ) 1, q.eval t = 0 → IsGenericOn 0 (a + t • v + t ^ 2 • u))
    (himm : ∀ t ∈ Set.Icc (0 : ℝ) 1, v + (2 * t) • u ≠ 0) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • v + t ^ 2 • u ∈ U) :
    ∃ γ : ℝ → ι → ℝ, IsGenericPath γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) ∧
      ∀ t, q.eval t = 0 → γ t = a + t • v + t ^ 2 • u := by
  classical
  have ha : IsGenericOn 0 a := by
    simpa using hgen 0 (Set.left_mem_Icc.2 zero_le_one) hq0
  let R : (ι → ℤ) → ι → ℝ := fun c => Int.cast ∘ c
  let e : (ι → ℤ) × (ι → ℤ) → ι → ℝ := fun p =>
    intPairing p.2 a • R p.1 - intPairing p.1 a • R p.2
  obtain ⟨w, hw⟩ :=
    exists_forall_dotProduct_ne_zero ((Set.countable_range R).union (Set.countable_range e))
  have hcw : ∀ c : ι → ℤ, c ≠ 0 → intPairing c w ≠ 0 := fun c hc =>
    hw (R c) (Or.inl ⟨c, rfl⟩) fun h =>
      hc (funext fun i => by simpa [R] using congrFun h i)
  -- the two families of polynomials that govern the bad scales
  let f : (ι → ℤ) × (ι → ℤ) → ℝ[X] := fun p =>
    C (intPairing p.1 w) * pairingPolynomial p.2 a v u -
      C (intPairing p.2 w) * pairingPolynomial p.1 a v u
  let g : (ι → ℤ) → ℝ[X] := fun c =>
    (pairingPolynomial c a v u).derivative * q - pairingPolynomial c a v u * q.derivative
  have hf : ∀ c d : ι → ℤ, c ≠ 0 → (∀ x y : ℤ, x ≠ 0 → x • d ≠ y • c) → f (c, d) ≠ 0 := by
    intro c d hc hne h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    have h := congrArg (fun r => r.eval 0) h0
    refine hw (e (c, d)) (Or.inr ⟨_, rfl⟩) (fun he => hne (c i) (d i) hi ?_) ?_
    · exact zsmul_eq_zsmul_of_real (fun hca => hc (ha.eq_zero hca)) (sub_eq_zero.1 he).symm
    · simp only [f, pairingPolynomial, eval_sub, eval_mul, eval_C, eval_add, eval_X, eval_pow,
        mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, eval_zero] at h
      change (intPairing d a • R c - intPairing c a • R d) ⬝ᵥ w = 0
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct]
      change intPairing d a * intPairing c w - intPairing c a * intPairing d w = 0
      linarith
  have hg : ∀ c : ι → ℤ, c ≠ 0 → g c ≠ 0 := by
    intro c hc h0
    have h := congrArg (fun r => r.eval 0) h0
    simp only [g, pairingPolynomial, eval_sub, eval_mul, eval_C, eval_add, eval_X, eval_pow,
      mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, eval_zero, hq0,
      zero_sub, neg_eq_zero, mul_eq_zero] at h
    exact h.elim (fun hca => hc (ha.eq_zero hca)) hq'
  let scale : (ι → ℤ) → ℝ → ℝ := fun c t =>
    -(pairingPolynomial c a v u).eval t / (q.eval t * intPairing c w)
  let bad : Set ℝ :=
    (⋃ p ∈ {p : (ι → ℤ) × (ι → ℤ) | f p ≠ 0}, scale p.1 '' {t | (f p).IsRoot t}) ∪
      ⋃ c ∈ {c : ι → ℤ | c ≠ 0}, scale c '' {t | (g c).IsRoot t}
  have hbad : bad.Countable :=
    ((Set.to_countable _).biUnion fun p hp =>
      ((Polynomial.finite_setOfPred_isRoot hp).countable.image _)).union
      ((Set.to_countable _).biUnion fun c hc =>
        ((Polynomial.finite_setOfPred_isRoot (hg c hc)).countable.image _))
  -- the paths
  let γ : ℝ → ℝ → ι → ℝ := fun s t => a + t • v + t ^ 2 • u + (s * q.eval t) • w
  let γ' : ℝ → ℝ → ι → ℝ := fun s t => v + (2 * t) • u + (s * q.derivative.eval t) • w
  have hγ' : ∀ s t, HasDerivAt (γ s) (γ' s t) t := by
    intro s t
    have h1 := ((hasDerivAt_id' t).smul_const v).const_add a
    have h2 := (hasDerivAt_pow 2 t).smul_const u
    have h3 := ((q.hasDerivAt t).const_mul s).smul_const w
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp [γ']
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ U ∧ γ' s t ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : ℝ × ℝ => γ z.1 z.2 := by
      simp only [γ]
      fun_prop
    have hc' : Continuous fun z : ℝ × ℝ => γ' z.1 z.2 := by
      simp only [γ']
      fun_prop
    refine Filter.Eventually.and (hc.continuousAt.eventually_mem (hU.mem_nhds ?_))
      (hc'.continuousAt.eventually_ne ?_)
    · simpa [γ] using hin t ht
    · simpa [γ'] using himm t ht
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s, hs0, hsδ, hs⟩ := exists_mem_Ioo_notMem hδ hbad
  have hsU := hδs (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hsδ)
  have hpair : ∀ (c : ι → ℤ) t, intPairing c (γ s t) =
      (pairingPolynomial c a v u).eval t + s * q.eval t * intPairing c w := by
    intro c t
    simp only [γ, intPairing_add_right, intPairing_smul_right, pairingPolynomial, eval_add,
      eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hkeep : ∀ t, q.eval t = 0 → γ s t = a + t • v + t ^ 2 • u := fun t ht => by simp [γ, ht]
  refine ⟨γ s, ⟨?_, fun t ht => ?_, ?_, ?_, fun t ht c hc hct => ?_⟩,
    fun t ht => (hsU t ht).1, hkeep⟩
  · exact ((contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)).add
        ((contDiff_const.mul (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q ∞)).smul contDiff_const)
  · rw [(hγ' s t).deriv]
    exact (hsU t ht).2
  · rw [hkeep 0 hq0]
    exact hgen 0 (Set.left_mem_Icc.2 zero_le_one) hq0
  · rw [hkeep 1 hq1]
    exact hgen 1 (Set.right_mem_Icc.2 zero_le_one) hq1
  · have hqt : q.eval t ≠ 0 := fun h0 => hc ((hgen t ht h0).eq_zero (hkeep t h0 ▸ hct))
    have hscale : scale c t = s := by
      simp only [scale]
      rw [div_eq_iff (mul_ne_zero hqt (hcw c hc))]
      rw [hpair] at hct
      linarith
    refine ⟨⟨hct, fun d hd => ?_⟩, fun hder => hs (Or.inr ?_)⟩
    · by_contra hne
      push Not at hne
      refine hs (Or.inl (Set.mem_biUnion (x := (c, d)) (hf c d hc hne) ⟨t, ?_, hscale⟩))
      simp only [Set.mem_ofPred_eq, IsRoot.def, f, eval_sub, eval_mul, eval_C]
      rw [hpair] at hct hd
      linear_combination intPairing c w * hd - intPairing d w * hct
    · refine Set.mem_biUnion (x := c) hc ⟨t, ?_, hscale⟩
      rw [(hγ' s t).deriv] at hder
      simp only [Set.mem_ofPred_eq, IsRoot.def, g, eval_sub, eval_mul]
      simp only [γ', intPairing_add_right, intPairing_smul_right] at hder
      rw [hpair] at hct
      have hP : (pairingPolynomial c a v u).derivative.eval t =
          intPairing c v + 2 * t * intPairing c u := by
        simp [pairingPolynomial]
        ring
      rw [hP]
      linear_combination q.eval t * hder - q.derivative.eval t * hct

/-- Two distinct points on no rational hyperplane are joined by a generic path in any open set
that contains their segment. -/
theorem exists_isGenericPath_segment {a b : ι → ℝ} (hab : a ≠ b) (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (b - a) ∈ U) :
    ∃ γ : ℝ → ι → ℝ, IsGenericPath γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := by
  have hgen : ∀ t ∈ Set.Icc (0 : ℝ) 1, (X * (1 - X) : ℝ[X]).eval t = 0 →
      IsGenericOn 0 (a + t • (b - a) + t ^ 2 • (0 : ι → ℝ)) := by
    intro t _ h
    simp only [eval_mul, eval_X, eval_sub, eval_one, mul_eq_zero, sub_eq_zero] at h
    rcases h with rfl | rfl
    · simpa using ha
    · simpa using hb
  obtain ⟨γ, hγ, hγU, hkeep⟩ := exists_isGenericPath_perturb (a := a) (v := b - a) (u := 0)
    (q := X * (1 - X)) (by simp) (by simp) (by simp) hgen
    (fun t _ => by simpa using sub_ne_zero.2 hab.symm) hU (fun t ht => by simpa using hin t ht)
  exact ⟨γ, hγ, by simpa using hkeep 0 (by simp), by simpa using hkeep 1 (by simp), hγU⟩

/-- Three points on no rational hyperplane, the outer ones distinct, lie on a generic path in
their order, if the middle one is between the others on their line or off it. -/
theorem exists_isGenericPath_through {a b c : ι → ℝ} (hac : a ≠ c) (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) (hc : IsGenericOn 0 c)
    (h : ∀ l : ℝ, b - a = l • (c - a) → 0 < l ∧ l < 1) :
    ∃ (γ : ℝ → ι → ℝ) (τ : ℝ), IsGenericPath γ ∧ 0 < τ ∧ τ < 1 ∧ γ 0 = a ∧ γ τ = b ∧ γ 1 = c := by
  by_cases hl : ∃ l : ℝ, b - a = l • (c - a)
  · obtain ⟨l, hl⟩ := hl
    obtain ⟨hl0, hl1⟩ := h l hl
    have hbl : a + l • (c - a) = b := by rw [← hl, add_sub_cancel]
    have hgen : ∀ t ∈ Set.Icc (0 : ℝ) 1, (X * (1 - X) * (C l - X) : ℝ[X]).eval t = 0 →
        IsGenericOn 0 (a + t • (c - a) + t ^ 2 • (0 : ι → ℝ)) := by
      intro t _ h
      simp only [eval_mul, eval_X, eval_sub, eval_one, eval_C, mul_eq_zero, sub_eq_zero] at h
      rcases h with (rfl | rfl) | rfl
      · simpa using ha
      · simpa using hc
      · simpa [hbl] using hb
    obtain ⟨γ, hγ, -, hkeep⟩ := exists_isGenericPath_perturb (a := a) (v := c - a) (u := 0)
      (q := X * (1 - X) * (C l - X)) (by simp) (by simp) (by simpa using hl0.ne') hgen
      (fun t _ => by simpa using sub_ne_zero.2 hac.symm) isOpen_univ (fun _ _ => trivial)
    exact ⟨γ, l, hγ, hl0, hl1, by simpa using hkeep 0 (by simp),
      by simpa [hbl] using hkeep l (by simp), by simpa using hkeep 1 (by simp)⟩
  · push Not at hl
    set v := (4 : ℝ) • (b - a) - (c - a) with hv
    set u := (2 : ℝ) • (c - a) - (4 : ℝ) • (b - a) with hu
    have hb' : a + (1 / 2 : ℝ) • v + (1 / 2 : ℝ) ^ 2 • u = b := by rw [hv, hu]; module
    have hc' : a + (1 : ℝ) • v + (1 : ℝ) ^ 2 • u = c := by rw [hv, hu]; module
    have hgen : ∀ t ∈ Set.Icc (0 : ℝ) 1, (X * (1 - X) * (C (1 / 2) - X) : ℝ[X]).eval t = 0 →
        IsGenericOn 0 (a + t • v + t ^ 2 • u) := by
      intro t _ h
      simp only [eval_mul, eval_X, eval_sub, eval_one, eval_C, mul_eq_zero, sub_eq_zero] at h
      rcases h with (rfl | rfl) | rfl
      · simpa using ha
      · rwa [hc']
      · rwa [hb']
    have himm : ∀ t ∈ Set.Icc (0 : ℝ) 1, v + (2 * t) • u ≠ 0 := by
      intro t _ h0
      have e : (4 - 8 * t) • (b - a) = (1 - 4 * t) • (c - a) := by
        rw [← sub_eq_zero, ← h0, hv, hu]
        module
      rcases eq_or_ne (4 - 8 * t) 0 with ht | ht
      · rw [ht, zero_smul, eq_comm, smul_eq_zero] at e
        rcases e with e | e
        · linarith
        · exact hac (sub_eq_zero.1 e).symm
      · refine hl ((4 - 8 * t)⁻¹ * (1 - 4 * t)) ?_
        rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ ht, one_smul]
    obtain ⟨γ, hγ, -, hkeep⟩ := exists_isGenericPath_perturb (by simp) (by simp) (by simp) hgen
      himm isOpen_univ (fun _ _ => trivial)
    exact ⟨γ, 1 / 2, hγ, by norm_num, by norm_num, by simpa using hkeep 0 (by simp),
      by rw [hkeep _ (by simp), hb'], by rw [hkeep _ (by simp), hc']⟩

end Cluster
