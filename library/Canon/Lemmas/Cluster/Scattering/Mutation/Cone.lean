/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.SignedShear
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.OrzechProperty

/-!
# The open cone of a basis of exponents

A basis `v` of the exponents, indexed by the indices, has the open cone of the combinations with
positive coefficients at the exchangeable indices. If two of the vectors lie on different sides
of the hyperplane of `e k`, the cone meets it, so it has generic points on both sides.

## Main definitions

* `Cluster.chamberCone`: the cone.

## Main statements

* `Cluster.isOpen_chamberCone`;
* `Cluster.exists_mem_chamberCone_side`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {d : ι → ℕ+} {v : ι → ι → ℤ}

/-- The coordinates of a point of `M°` in real numbers. -/
theorem cast_dualBasisPoint (d : ι → ℕ+) (g : ι → ℤ) (i : ι) :
    (dualBasisPoint d g i : ℝ) = ((multiplierLcm d / d i : ℕ) : ℝ) * (g i : ℝ) := by
  rw [dualBasisPoint, Int.cast_mul, Int.cast_natCast]

/-- The points with positive coefficients at the exchangeable indices in the vectors `v`, in the
coordinates of the walls. -/
def chamberCone (ex : Finset ι) (d : ι → ℕ+) (v : ι → ι → ℤ) : Set (ι → ℝ) :=
  {Q | ∃ c : ι → ℝ, (∀ i ∈ ex, 0 < c i) ∧
    Q = ∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ)}

/-- Vectors whose integral combinations are all exponents have unique coefficients. -/
theorem eq_of_sum_smul_eq (hv : ∀ w : ι → ℤ, ∃ a : ι → ℤ, ∑ i, a i • v i = w) {a b : ι → ℤ}
    (h : ∑ i, a i • v i = ∑ i, b i • v i) : a = b := by
  classical
  set f : (ι → ℤ) →ₗ[ℤ] ι → ℤ := Fintype.linearCombination ℤ v
  have hf : Function.Injective f :=
    OrzechProperty.injective_of_surjective_endomorphism f fun w => by
      obtain ⟨a, ha⟩ := hv w
      exact ⟨a, by rw [Fintype.linearCombination_apply]; exact ha⟩
  exact hf (by rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]; exact h)

/-- The cone is open when the integral combinations of the vectors are all exponents. -/
theorem isOpen_chamberCone (hv : ∀ w : ι → ℤ, ∃ a : ι → ℤ, ∑ i, a i • v i = w) :
    IsOpen (chamberCone ex d v) := by
  classical
  set f : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
    Fintype.linearCombination ℝ fun i j => (dualBasisPoint d (v i) j : ℝ) with hf
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨a, ha⟩ := hv (Pi.single l 1)
    have hne : ((multiplierLcm d / d l : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast multiplierLcm_div_ne_zero d l
    refine ⟨fun i => (a i : ℝ) / ((multiplierLcm d / d l : ℕ) : ℝ), ?_⟩
    funext j
    have hj := congrFun ha j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [hf, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      cast_dualBasisPoint, Pi.basisFun_apply]
    have hj' := congrArg (Int.cast : ℤ → ℝ) hj
    push_cast at hj'
    rcases eq_or_ne j l with rfl | hjl
    · rw [Pi.single_eq_same] at hj' ⊢
      rw [Int.cast_one] at hj'
      rw [← hj']
      exact Finset.sum_congr rfl fun i _ => by field_simp
    · rw [Pi.single_eq_of_ne hjl, Int.cast_zero] at hj'
      rw [Pi.single_eq_of_ne hjl]
      calc _ = ((multiplierLcm d / d j : ℕ) : ℝ) / ((multiplierLcm d / d l : ℕ) : ℝ) *
            ∑ i, (a i : ℝ) * (v i j : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hj', mul_zero]
  have hset : chamberCone ex d v = f '' {c | ∀ i ∈ ex, 0 < c i} := by
    ext Q
    simp only [chamberCone, Set.mem_image, Set.mem_ofPred_eq, hf, Fintype.linearCombination_apply]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
  rw [hset]
  refine f.isOpenMap_of_finiteDimensional hsurj _ ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)

variable [DecidableEq ι]

/-- The cone of the unit vectors is the open positive chamber. -/
theorem mem_chamberCone_single {Q : ι → ℝ} :
    Q ∈ chamberCone ex d (fun i => Pi.single i 1) ↔ ∀ i ∈ ex, 0 < Q i := by
  have hsum : ∀ (c : ι → ℝ) (j : ι),
      (∑ i, c i • fun l => (dualBasisPoint d (Pi.single i 1) l : ℝ)) j =
        c j * ((multiplierLcm d / d j : ℕ) : ℝ) := fun c j => by
    simp [Finset.sum_apply, cast_dualBasisPoint, Pi.single_apply]
  have hL : ∀ j, 0 < ((multiplierLcm d / d j : ℕ) : ℝ) := fun j =>
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm (by exact_mod_cast multiplierLcm_div_ne_zero d j))
  refine ⟨?_, fun h => ⟨fun i => Q i / ((multiplierLcm d / d i : ℕ) : ℝ),
    fun i hi => div_pos (h i hi) (hL i), funext fun j => ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩ i hi
    rw [hsum]
    exact mul_pos (hc i hi) (hL i)
  · rw [hsum, div_mul_cancel₀ _ (hL j).ne']

/-- The shear of a side carries the cone of the sheared vectors to that of the vectors. -/
theorem shearPoint_mem_chamberCone {B : Matrix ι ex ℤ}
    (hM : HasMultipliers (scaledMatrix d B) d) (k : ex) (f : ℤ) {Q : ι → ℝ}
    (hQ : Q ∈ chamberCone ex d fun i => shearPoint (k : ι) (exchangeShift B k f) (v i)) :
    shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k f) Q ∈ chamberCone ex d v := by
  obtain ⟨c, hc, rfl⟩ := hQ
  refine ⟨c, hc, ?_⟩
  rw [shearPoint_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [dualBasisPoint_shearPoint_exchangeShift hM, ← shearPoint_intCast, shearPoint_shearPoint]

/-- The shear of a side carries the cone of the vectors to that of the sheared vectors. -/
theorem shearPoint_mem_chamberCone' {B : Matrix ι ex ℤ}
    (hM : HasMultipliers (scaledMatrix d B) d) (k : ex) (f : ℤ) {Q : ι → ℝ}
    (hQ : Q ∈ chamberCone ex d v) :
    shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k f) Q ∈
      chamberCone ex d fun i => shearPoint (k : ι) (exchangeShift B k f) (v i) := by
  obtain ⟨c, hc, rfl⟩ := hQ
  refine ⟨c, hc, ?_⟩
  rw [shearPoint_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [dualBasisPoint_shearPoint_exchangeShift hM, ← shearPoint_intCast]

omit [DecidableEq ι] in
/-- A point of the cone of vectors on one side lies on this side. -/
theorem mul_apply_nonpos_of_mem_chamberCone {k : ι} {f : ℤ}
    (hsign : ∀ i, f * v i k ≤ 0) (hfrozen : ∀ i ∉ ex, v i k = 0) {Q : ι → ℝ}
    (hQ : Q ∈ chamberCone ex d v) : (f : ℝ) * Q k ≤ 0 := by
  obtain ⟨c, hc, rfl⟩ := hQ
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, cast_dualBasisPoint]
  by_cases hi : i ∈ ex
  · have h1 : (f : ℝ) * (v i k : ℝ) ≤ 0 := by exact_mod_cast hsign i
    nlinarith [mul_nonneg (hc i hi).le (Nat.cast_nonneg (α := ℝ) (multiplierLcm d / d k))]
  · simp [hfrozen i hi]

/-- A cone with vectors on both sides of the hyperplane of `e k` has a generic point of it, and
points on no rational hyperplane on both sides. -/
theorem exists_mem_chamberCone_side {k : ex}
    (hv : ∀ w : ι → ℤ, ∃ a : ι → ℤ, ∑ i, a i • v i = w) {p q : ι}
    (hpk : 0 < v p k) (hqk : v q k < 0) :
    ∃ x a b : ι → ℝ, IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) x ∧
      a ∈ chamberCone ex d v ∧ b ∈ chamberCone ex d v ∧
      IsGenericOn 0 a ∧ IsGenericOn 0 b ∧ 0 < a k ∧ b k < 0 := by
  set L : ℝ := ((multiplierLcm d / d k : ℕ) : ℝ) with hL
  have hL0 : 0 < L := lt_of_le_of_ne (Nat.cast_nonneg _)
    (Ne.symm (by rw [hL]; exact_mod_cast multiplierLcm_div_ne_zero d k))
  set S : ℝ := ∑ i, (v i k : ℝ) with hS
  set α : ℝ := max (-S) 0 / (v p k : ℝ) with hα
  set β : ℝ := max S 0 / -(v q k : ℝ) with hβ
  have hp0 : (0 : ℝ) < v p k := by exact_mod_cast hpk
  have hq0 : (0 : ℝ) < -(v q k : ℝ) := by exact_mod_cast neg_pos.2 hqk
  set c : ι → ℝ := fun i => 1 + (if i = p then α else 0) + if i = q then β else 0 with hc
  have hcpos : ∀ i ∈ ex, 0 < c i := fun i _ => by
    have h1 : 0 ≤ α := div_nonneg (le_max_right _ _) hp0.le
    have h2 : 0 ≤ β := div_nonneg (le_max_right _ _) hq0.le
    simp only [hc]
    split_ifs <;> linarith
  set x₀ : ι → ℝ := ∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ) with hx₀
  have hx₀k : x₀ k = 0 := by
    have e : ∑ i, c i * (v i k : ℝ) = S + α * v p k + β * v q k := by
      simp [hc, hS, add_mul, Finset.sum_add_distrib, ite_mul]
    have e' : S + α * v p k + β * v q k = 0 := by
      rw [hα, div_mul_cancel₀ _ hp0.ne', hβ,
        show max S 0 / -(v q k : ℝ) * (v q k : ℝ) = -max S 0 by
          rw [div_neg, neg_mul, div_mul_cancel₀ _ (neg_ne_zero.1 hq0.ne')]]
      rcases le_total S 0 with h | h
      · rw [max_eq_left (neg_nonneg.2 h), max_eq_right h]; ring
      · rw [max_eq_right (neg_nonpos.2 h), max_eq_left h]; ring
    calc x₀ k = ∑ i, L * (c i * (v i k : ℝ)) := by
          rw [hx₀, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, cast_dualBasisPoint]
          ring
      _ = 0 := by rw [← Finset.mul_sum, e, e', mul_zero]
  have hU := (isOpen_chamberCone (ex := ex) (d := d) hv).mem_nhds
    (⟨c, hcpos, rfl⟩ : x₀ ∈ chamberCone ex d v)
  obtain ⟨x, hxU, hx⟩ := exists_isGenericOn_nhds (wallNormal (Finsupp.single k 1 : ex →₀ ℕ))
    (y := x₀) (by rw [intPairing_wallNormal_single, hx₀k]) hU
  have hxk : x k = 0 := by rw [← intPairing_wallNormal_single k x]; exact hx.1
  have hside : ∀ s : ℝ, s ≠ 0 → ∃ z ∈ chamberCone ex d v, IsGenericOn 0 z ∧ 0 < s * z k := by
    intro s hs
    have hlim : Filter.Tendsto (fun r : ℝ => x + (r * s) • Pi.single (k : ι) (1 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have hcont : Continuous fun r : ℝ => x + (r * s) • Pi.single (k : ι) (1 : ℝ) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((hlim.eventually ((isOpen_chamberCone (ex := ex) (d := d) hv).mem_nhds
      hxU)).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    set w := x + (r * s) • Pi.single (k : ι) (1 : ℝ)
    have hw : w ∈ chamberCone ex d v ∩ {z : ι → ℝ | 0 < s * z k} := by
      refine ⟨hr, ?_⟩
      simp only [w, Set.mem_ofPred_eq, Pi.add_apply, hxk, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, zero_add]
      nlinarith [mul_pos (Set.mem_Ioi.1 hr0) (mul_self_pos.2 hs)]
    obtain ⟨z, hz, hzg⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left w)
      (((isOpen_chamberCone (ex := ex) (d := d) hv).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_apply _)))).mem_nhds hw)
    exact ⟨z, hz.1, hzg, hz.2⟩
  obtain ⟨a, haU, ha, hak⟩ := hside 1 one_ne_zero
  obtain ⟨b, hbU, hb, hbk⟩ := hside (-1) (by norm_num)
  exact ⟨x, a, b, hx, haU, hbU, ha, hb, by linarith, by linarith⟩

end Cluster
