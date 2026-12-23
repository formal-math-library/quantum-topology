/-
The minimal index of a subfactor of type II₁ and its Jones index.
-/
import Canon.Lemmas.Subfactor.FiniteIndexExpectation
import Canon.Lemmas.VonNeumann.CornerIdeal
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Subfactor.Extremal
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The minimal index and the Jones index

For factors `N ≤ M` of type II₁ the Jones index is the index of the expectation `E` of `M` onto
`N` that preserves the trace `τ`, and the minimal index is the least index of all expectations.
So the minimal index is at most the Jones index, both are finite at the same time, and they are
equal exactly when the subfactor is extremal; in particular when it is irreducible.

Every other expectation is `x ↦ E (k * x)` for an element `k` of the relative commutant.  Its
inverse `k'` gives the index: for a finite basis `b` of `M` over `N` the index is the scalar
`∑ i, b i * k' * star (b i)`.  In the extremal case this is `τ k'` times the Jones index, and
`τ k' ≥ 1` because `τ k = 1`.  If the subfactor is not extremal, some `k'` near `1` gives less.

## Main results

* `Checks.MinimalIndex.minimalIndex_le_jonesIndex`
* `Checks.MinimalIndex.minimalIndex_eq_top_iff`
* `Checks.MinimalIndex.minimalIndex_eq_jonesIndex_iff`
* `Checks.MinimalIndex.minimalIndex_eq_jonesIndex_of_isIrreducible`
-/

open VonNeumannAlgebra Subfactor
open scoped ENNReal NNReal ComplexOrder

noncomputable section

namespace Checks.MinimalIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → H →L[ℂ] H} {τ : (H →L[ℂ] H) → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H}

/-- The inverse of an element of a von Neumann algebra belongs to it. -/
theorem mem_of_mul_eq_one {u w : H →L[ℂ] H} (hu : u ∈ P) (h : w * u = 1) (h' : u * w = 1) :
    w ∈ P := by
  rw [← P.commutant_commutant]
  refine mem_commutant_iff.2 fun g hg => ?_
  have hgu : u * g = g * u := mem_commutant_iff.1 hg u hu
  calc g * w = w * u * g * w := by rw [h, one_mul]
    _ = w * (u * g) * w := by rw [mul_assoc w]
    _ = w * g * (u * w) := by rw [hgu]; simp only [mul_assoc]
    _ = w * g := by rw [h', mul_one]

/-- An expectation is a given faithful one with a finite quasi-basis, composed with the
multiplication by an element of the relative commutant. -/
theorem exists_density (hE : IsExpectation N M E) (hf : IsFaithfulOn M E)
    (hb : IsQuasiBasis M E b) (hF : IsExpectation N M F) :
    ∃ k ∈ M, k ∈ N.commutant ∧ ∀ x ∈ M, F x = E (k * x) := by
  have hFb : ∀ i, F (b i) ∈ N := fun i => hF.map_mem (hb.mem i)
  have hterm : ∀ i, F (b i) * star (b i) ∈ M := fun i =>
    mul_mem (hE.le (hFb i)) (star_mem (hb.mem i))
  have hk : ∑ i, F (b i) * star (b i) ∈ M := sum_mem fun i _ => hterm i
  have key : ∀ x ∈ M, F x = E ((∑ i, F (b i) * star (b i)) * x) := fun x hx => by
    have hbx : ∀ i, star (b i) * x ∈ M := fun i => mul_mem (star_mem (hb.mem i)) hx
    conv_lhs => rw [← hb.expansion hx]
    rw [hF.map_sum _ fun i _ => mul_mem (hb.mem i) (hE.map_mem' (hbx i)), Finset.sum_mul,
      hE.map_sum _ fun i _ => mul_mem (hterm i) hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF.map_mul_right (hb.mem i) (hE.map_mem (hbx i)), mul_assoc,
      hE.map_mul_left (hFb i) (hbx i)]
  refine ⟨_, hk, mem_commutant_iff.2 fun a ha => ?_, key⟩
  set k := ∑ i, F (b i) * star (b i)
  have haM := hE.le ha
  have hy : a * k - k * a ∈ M := sub_mem (mul_mem haM hk) (mul_mem hk haM)
  have h0 : E ((a * k - k * a) * star (a * k - k * a)) = 0 := by
    set x := star (a * k - k * a)
    have hx : x ∈ M := star_mem hy
    rw [sub_mul, mul_assoc, mul_assoc, hE.map_sub (mul_mem haM (mul_mem hk hx))
      (mul_mem hk (mul_mem haM hx)), hE.map_mul_left ha (mul_mem hk hx), ← key x hx,
      ← key _ (mul_mem haM hx), hF.map_mul_left ha hx, sub_self]
  have h1 := hf _ (star_mem hy) (by rwa [star_star])
  exact sub_eq_zero.1 (by simpa using congrArg star h1)

/-- The expectation that preserves a faithful trace is central on the relative commutant. -/
theorem map_mul_comm (hE : IsConditionalExpectation N M τ E) {a x : H →L[ℂ] H} (ha : a ∈ M)
    (ha' : a ∈ N.commutant) (hx : x ∈ M) : E (a * x) = E (x * a) := by
  have hτ := hE.isFaithfulTracialState
  have hEe := hE.isExpectation
  have hax := mul_mem ha hx
  have hxa := mul_mem hx ha
  have hd : E (a * x) - E (x * a) ∈ N := sub_mem (hEe.map_mem hax) (hEe.map_mem hxa)
  set z := star (E (a * x) - E (x * a))
  have hz : z ∈ N := star_mem hd
  have hzM := hEe.le hz
  have hza : z * a = a * z := mem_commutant_iff.1 ha' z hz
  have h0 : τ (z * (E (a * x) - E (x * a))) = 0 := by
    rw [mul_sub, hτ.map_sub (mul_mem hzM (hEe.map_mem' hax)) (mul_mem hzM (hEe.map_mem' hxa)),
      ← hEe.map_mul_left hz hax, ← hEe.map_mul_left hz hxa, hE.map_eq (mul_mem hzM hax),
      hE.map_eq (mul_mem hzM hxa), ← mul_assoc, hza, mul_assoc, hτ.mul_comm ha (mul_mem hzM hx),
      mul_assoc, sub_self]
  exact sub_eq_zero.1 (hτ.eq_zero_of_star_mul_self (hEe.le hd) h0)

/-- The sum of a quasi-basis of `F` is a sum over a quasi-basis of `E`, when `E` is `F` composed
with the multiplication by `k`. -/
theorem sum_mul_star_eq (hb : IsQuasiBasis M E b) (hF : IsExpectation N M F)
    (hc : IsQuasiBasis M F c) {k : H →L[ℂ] H} (hk : k ∈ M)
    (h : ∀ x ∈ M, E x = F (k * x)) :
    ∑ j, c j * star (c j) = ∑ i, b i * k * star (b i) := by
  calc ∑ j, c j * star (c j)
      = ∑ j, (∑ i, b i * E (star (b i) * c j)) * star (c j) :=
        Finset.sum_congr rfl fun j _ => by rw [hb.expansion (hc.mem j)]
    _ = ∑ i, b i * ∑ j, F (k * star (b i) * c j) * star (c j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [h _ (mul_mem (star_mem (hb.mem i)) (hc.mem j)), mul_assoc k, mul_assoc]
    _ = ∑ i, b i * k * star (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc.expansion_right hF (mul_mem hk (star_mem (hb.mem i))), mul_assoc]

/-- The density of an expectation with respect to the one that preserves the trace is
self-adjoint. -/
theorem star_eq_of_density (hτ : M.IsTrace τ) (hE : IsConditionalExpectation N M τ E)
    (hF : IsExpectation N M F) {k : H →L[ℂ] H} (hk : k ∈ M) (h : ∀ x ∈ M, F x = E (k * x)) :
    star k = k := by
  have hval : ∀ x ∈ M, τ (k * x) = τ (F x) := fun x hx => by
    rw [h x hx, hE.map_eq (mul_mem hk hx)]
  have hz : k - star k ∈ M := sub_mem hk (star_mem hk)
  have key : ∀ x ∈ M, τ (k * star x) = τ (star k * star x) := fun x hx => by
    rw [hval _ (star_mem hx), hF.map_star hx, hτ.map_star (hF.map_mem' hx), ← hval x hx,
      ← hτ.map_star (mul_mem hk hx), star_mul, hτ.mul_comm (star_mem hx) (star_mem hk)]
  have h0 : τ (star (star (k - star k)) * star (k - star k)) = 0 := by
    rw [star_star, sub_mul, hτ.map_sub (mul_mem hk (star_mem hz))
      (mul_mem (star_mem hk) (star_mem hz)), key _ hz, sub_self]
  have h1 := hτ.eq_zero_of_star_mul_self (star_mem hz) h0
  have h2 : k - star k = 0 := by simpa using congrArg star h1
  exact (sub_eq_zero.1 h2).symm

/-- In the extremal case no expectation has a smaller index than the one that preserves the
trace. -/
theorem le_of_tracesAgree [Nontrivial H] (hτ : M.IsTrace τ)
    (hE : IsConditionalExpectation N M τ E) (hb : IsQuasiBasis M E b) {r s : ℝ≥0}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H))
    (hagree : ∀ x ∈ M, x ∈ N.commutant →
      ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i))
    (hF : IsExpectation N M F) (hc : IsQuasiBasis M F c)
    (hs : ∑ j, c j * star (c j) = (s : ℂ) • (1 : H →L[ℂ] H)) : r ≤ s := by
  have hEe := hE.isExpectation
  have hr1 : (1 : ℝ) ≤ r := hb.one_le hEe (by exact_mod_cast hr)
  have hs1 : (1 : ℝ) ≤ s := hc.one_le hF (by exact_mod_cast hs)
  have hEf := hb.isFaithfulOn hEe (r := r) (by exact_mod_cast hr) (by linarith)
  have hFf := hc.isFaithfulOn hF (r := s) (by exact_mod_cast hs) (by linarith)
  obtain ⟨k, hk, -, hFk⟩ := exists_density hEe hEf hb hF
  obtain ⟨k', hk', hk'N, hEk⟩ := exists_density hF hFf hc hEe
  have hcancel : ∀ {G : (H →L[ℂ] H) → H →L[ℂ] H} (_ : IsExpectation N M G)
      (_ : IsFaithfulOn M G) {y : H →L[ℂ] H} (_ : y ∈ M) (_ : ∀ x ∈ M, G (y * x) = G x), y = 1 := by
    intro G hG hGf y hy h
    have hz : y - 1 ∈ M := sub_mem hy (one_mem M)
    have h1 := hGf _ (star_mem hz) (by
      rw [star_star, sub_mul, one_mul, hG.map_sub (mul_mem hy (star_mem hz)) (star_mem hz),
        h _ (star_mem hz), sub_self])
    have h2 : y - 1 = 0 := by simpa using congrArg star h1
    exact sub_eq_zero.1 h2
  have hkk' : k * k' = 1 := hcancel hEe hEf (mul_mem hk hk') fun x hx => by
    rw [mul_assoc, ← hFk _ (mul_mem hk' hx), ← hEk x hx]
  have hk'k : k' * k = 1 := hcancel hF hFf (mul_mem hk' hk) fun x hx => by
    rw [mul_assoc, ← hEk _ (mul_mem hk hx), ← hFk x hx]
  have hks := star_eq_of_density hτ hE hF hk hFk
  have hk's : star k' = k' := by
    have h1 : star k' * k = 1 := by
      have := congrArg star hkk'
      rwa [star_mul, hks, star_one] at this
    calc star k' = star k' * (k * k') := by rw [hkk', mul_one]
      _ = k' := by rw [← mul_assoc, h1, one_mul]
  have hτk : τ k = 1 := by
    have h := hFk 1 (one_mem M)
    rw [mul_one, hF.map_one] at h
    rw [← hE.map_eq hk, ← h, hτ.map_one]
  have hz : k' - 1 ∈ M := sub_mem hk' (one_mem M)
  have hpos : 0 ≤ τ k' - 1 := by
    have h1 : k * (star (k' - 1) * (k' - 1)) = k' + k - (2 : ℂ) • 1 := by
      rw [star_sub, star_one, hk's, ← mul_assoc, mul_sub k, mul_one, hkk', sub_mul, one_mul,
        mul_sub k, mul_one, hkk', two_smul]
      abel
    have h2 : τ (F (star (k' - 1) * (k' - 1))) = τ k' - 1 := by
      rw [hFk _ (mul_mem (star_mem hz) hz), hE.map_eq (mul_mem hk (mul_mem (star_mem hz) hz)), h1,
        hτ.map_sub (add_mem hk' hk) (M.smul_mem 2 (one_mem M)), hτ.map_add hk' hk,
        hτ.map_smul 2 (one_mem M), hτ.map_one, hτk]
      ring
    rw [← h2]
    exact hτ.nonneg (hF.map_mem' (mul_mem (star_mem hz) hz))
      (hF.map_nonneg (mul_mem (star_mem hz) hz) (star_mul_self_nonneg _))
  have hsum := sum_mul_star_eq hb hF hc hk' hEk
  rw [hs, hagree k' hk' hk'N, hr, smul_smul] at hsum
  have h1 : (s : ℂ) = τ k' * r := by
    have h2 : ((s : ℂ) - τ k' * r) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, hsum, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right one_ne_zero)
  have h2 : (s : ℝ) = (τ k').re * r := by
    have := congrArg Complex.re h1
    simpa using this
  have h3 : 1 ≤ (τ k').re := by
    have := (Complex.nonneg_iff.1 hpos).1
    simpa using this
  rw [← NNReal.coe_le_coe, h2]
  nlinarith

/-- An invertible self-adjoint element `u` of the relative commutant gives another expectation,
with the index `τ (u⁻²) • ∑ i, b i * u² * star (b i)`. -/
theorem exists_weighted [Nontrivial H] (hN : N.IsFactorB) (hτ : M.IsTrace τ)
    (hE : IsConditionalExpectation N M τ E) (hb : IsQuasiBasis M E b) {u w : H →L[ℂ] H}
    (hu : u ∈ M) (huN : u ∈ N.commutant) (hus : star u = u) (huw : u * w = 1) (hwu : w * u = 1) :
    ∃ (t : ℝ) (F : (H →L[ℂ] H) → H →L[ℂ] H) (c : ι → H →L[ℂ] H), 0 < t ∧ τ (w * w) = t ∧
      IsExpectation N M F ∧ IsQuasiBasis M F c ∧
      ∑ i, c i * star (c i) = (t : ℂ) • ∑ i, b i * (u * u) * star (b i) := by
  have hEe := hE.isExpectation
  have hw : w ∈ M := mem_of_mul_eq_one hu hwu huw
  have hwN : w ∈ N.commutant := mem_of_mul_eq_one huN hwu huw
  have hws : star w = w := by
    have h1 : star w * u = 1 := by
      have := congrArg star huw
      rwa [star_mul, hus, star_one] at this
    calc star w = star w * (u * w) := by rw [huw, mul_one]
      _ = w := by rw [← mul_assoc, h1, one_mul]
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hwu
    exact zero_ne_one hwu
  have hcomm : ∀ a ∈ N, a * w = w * a := fun a ha => mem_commutant_iff.1 hwN a ha
  obtain ⟨t, ht0, ht⟩ := hτ.exists_pos_eq_star_mul_self hw hw0
  rw [hws] at ht
  have hEw : E (w * w) = (t : ℂ) • 1 := by
    obtain ⟨z, hz⟩ := hN (E (w * w)) (hEe.map_mem (mul_mem hw hw)) (mem_commutant_iff.2
      fun a ha => by
        rw [← hEe.map_mul_left ha (mul_mem hw hw), ← hEe.map_mul_right (mul_mem hw hw) ha,
          ← mul_assoc, hcomm a ha, mul_assoc, hcomm a ha, mul_assoc])
    have h1 := hE.map_eq (mul_mem hw hw)
    rw [hz, hτ.map_smul z (one_mem M), hτ.map_one, mul_one, ht] at h1
    rw [hz, h1]
  have htt : ((t⁻¹ : ℝ) : ℂ) * t = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht0.ne', Complex.ofReal_one]
  have hmem : ∀ {x : H →L[ℂ] H}, x ∈ M → w * x * w ∈ M := fun hx => mul_mem (mul_mem hw hx) hw
  refine ⟨t, fun x => ((t⁻¹ : ℝ) : ℂ) • E (w * x * w), fun i => ((√t : ℝ) : ℂ) • (b i * u), ht0,
    ht, ⟨hEe.le, fun x hx => N.smul_mem _ (hEe.map_mem (hmem hx)), fun x hx y hy => ?_,
      fun z x hx => ?_, fun x hx h0 => ?_, fun a ha x hx c hc => ?_, fun a ha => ?_⟩,
    ⟨fun i => M.smul_mem _ (mul_mem (hb.mem i) hu), fun x hx => ?_⟩, ?_⟩
  · simp only [mul_add, add_mul, hEe.map_add (hmem hx) (hmem hy), smul_add]
  · simp only [mul_smul_comm, smul_mul_assoc, hEe.map_smul z (hmem hx)]
    rw [smul_comm]
  · show 0 ≤ ((t⁻¹ : ℝ) : ℂ) • E (w * x * w)
    rw [Complex.coe_smul]
    refine smul_nonneg (inv_nonneg.2 ht0.le) (hEe.map_nonneg (hmem hx) ?_)
    have := star_left_conjugate_nonneg h0 w
    rwa [hws] at this
  · show ((t⁻¹ : ℝ) : ℂ) • E (w * (a * x * c) * w) = a * (((t⁻¹ : ℝ) : ℂ) • E (w * x * w)) * c
    rw [mul_smul_comm, smul_mul_assoc, ← hEe.map_mul_mul ha (hmem hx) hc]
    congr 2
    calc w * (a * x * c) * w = w * a * x * (c * w) := by simp only [mul_assoc]
      _ = a * w * x * (w * c) := by rw [hcomm c hc, hcomm a ha]
      _ = a * (w * x * w) * c := by simp only [mul_assoc]
  · show ((t⁻¹ : ℝ) : ℂ) • E (w * a * w) = a
    rw [← hcomm a ha, mul_assoc, hEe.map_mul_left ha (mul_mem hw hw), hEw, mul_smul_comm, mul_one,
      smul_smul, htt, one_smul]
  · have h1 : ∀ i, ((√t : ℝ) : ℂ) • (b i * u) * (((t⁻¹ : ℝ) : ℂ) •
        E (w * (star (((√t : ℝ) : ℂ) • (b i * u)) * x) * w)) =
          b i * E (star (b i) * (x * w)) * u := fun i => by
      have h2 : w * (star (((√t : ℝ) : ℂ) • (b i * u)) * x) * w =
          ((√t : ℝ) : ℂ) • (star (b i) * (x * w)) := by
        rw [star_smul, star_mul, hus, Complex.star_def, Complex.conj_ofReal]
        simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, hwu, one_mul]
      have h3 : star (b i) * (x * w) ∈ M := mul_mem (star_mem (hb.mem i)) (mul_mem hx hw)
      rw [h2, hEe.map_smul _ h3, smul_mul_smul_comm, mul_smul_comm, smul_smul]
      rw [show ((√t : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm, Real.mul_self_sqrt ht0.le,
          mul_inv_cancel₀ ht0.ne', Complex.ofReal_one], one_smul, mul_assoc, mul_assoc,
        mem_commutant_iff.1 huN _ (hEe.map_mem h3)]
    simp only [h1]
    rw [← Finset.sum_mul, hb.expansion (mul_mem hx hw), mul_assoc, hwu, mul_one]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, star_mul, hus, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
    simp only [mul_assoc]

/-- The trace of `(1 + ε h)⁻²` differs from `1` in second order, for `h` of trace `0`. -/
theorem re_trace_inv_sq_le [Nontrivial H] (hτ : M.IsTrace τ) {h w : H →L[ℂ] H} (hh : h ∈ M)
    (h0 : τ h = 0) {ε : ℝ} (hε : |ε| * ‖h‖ ≤ 1 / 2) (hw : w * (1 + (ε : ℂ) • h) = 1)
    (hw' : (1 + (ε : ℂ) • h) * w = 1) : (τ (w * w)).re ≤ 1 + 8 * ‖h‖ ^ 2 * ε ^ 2 := by
  have hwM : w ∈ M := mem_of_mul_eq_one (add_mem (one_mem M) (M.smul_mem _ hh)) hw hw'
  have h1 : (ε : ℂ) • (w * h) = 1 - w := by
    rw [mul_add, mul_one, mul_smul_comm] at hw
    exact eq_sub_of_add_eq' hw
  have h2 : ((ε : ℂ) * ε) • (w * (h * h)) = (ε : ℂ) • h - 1 + w := by
    rw [← smul_smul, ← mul_assoc, ← smul_mul_assoc, h1, sub_mul, one_mul, smul_sub, h1]
    abel
  have h3 : w * w = 1 - (2 * (ε : ℂ)) • h +
      ((ε : ℂ) * ε) • ((2 : ℂ) • (w * (h * h)) + w * (w * (h * h))) := by
    rw [smul_add, smul_comm, h2, ← mul_smul_comm _ w, h2, mul_add, mul_sub, mul_one, mul_smul_comm,
      h1]
    module
  have hwn : ‖w‖ ≤ 2 := by
    have h4 : w = 1 - (ε : ℂ) • (w * h) := by rw [h1, sub_sub_cancel]
    have h5 : ‖w‖ ≤ 1 + |ε| * (‖w‖ * ‖h‖) := by
      calc ‖w‖ = ‖1 - (ε : ℂ) • (w * h)‖ := congrArg _ h4
        _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖(ε : ℂ) • (w * h)‖ := norm_sub_le _ _
        _ ≤ 1 + |ε| * (‖w‖ * ‖h‖) := by
          rw [norm_one, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact norm_mul_le _ _
    nlinarith [norm_nonneg w, norm_nonneg h, abs_nonneg ε]
  have hX : w * (h * h) ∈ M := mul_mem hwM (mul_mem hh hh)
  have hY : (2 : ℂ) • (w * (h * h)) + w * (w * (h * h)) ∈ M :=
    add_mem (M.smul_mem _ hX) (mul_mem hwM hX)
  rw [h3, hτ.map_add (sub_mem (one_mem M) (M.smul_mem _ hh)) (M.smul_mem _ hY),
    hτ.map_sub (one_mem M) (M.smul_mem _ hh), hτ.map_one, hτ.map_smul _ hh, h0, mul_zero, sub_zero,
    hτ.map_smul _ hY, ← Complex.ofReal_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  have h6 : ‖w * (h * h)‖ ≤ 2 * (‖h‖ * ‖h‖) :=
    (norm_mul_le _ _).trans (mul_le_mul hwn (norm_mul_le _ _) (norm_nonneg _) zero_le_two)
  have h7 : (τ ((2 : ℂ) • (w * (h * h)) + w * (w * (h * h)))).re ≤ 8 * ‖h‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((hτ.norm_le hY).trans ((norm_add_le _ _).trans ?_))
    have h8 : ‖(2 : ℂ) • (w * (h * h))‖ ≤ 2 * (2 * (‖h‖ * ‖h‖)) := by
      rw [norm_smul]
      norm_num
      linarith
    have h9 : ‖w * (w * (h * h))‖ ≤ 2 * (2 * (‖h‖ * ‖h‖)) :=
      (norm_mul_le _ _).trans (mul_le_mul hwn h6 (norm_nonneg _) zero_le_two)
    nlinarith
  nlinarith [mul_self_nonneg ε]

/-- If no expectation has a smaller index than the one that preserves the trace, the sums over a
basis vanish on the self-adjoint elements of trace `0` of the relative commutant. -/
theorem sum_eq_zero_of_forall_le [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hτ : M.IsTrace τ) (hE : IsConditionalExpectation N M τ E) (hb : IsQuasiBasis M E b) {r : ℝ≥0}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H))
    (hmin : ∀ (F : (H →L[ℂ] H) → H →L[ℂ] H) (c : ι → H →L[ℂ] H) (s : ℝ≥0), IsExpectation N M F →
      IsQuasiBasis M F c → ∑ i, c i * star (c i) = (s : ℂ) • (1 : H →L[ℂ] H) → r ≤ s)
    {h : H →L[ℂ] H} (hh : h ∈ M) (hhN : h ∈ N.commutant) (hhs : star h = h) (h0 : τ h = 0) :
    ∑ i, b i * h * star (b i) = 0 := by
  have hEe := hE.isExpectation
  have hr1 : (1 : ℝ) ≤ r := hb.one_le hEe (by exact_mod_cast hr)
  have hscalar : ∀ y ∈ M, y ∈ N.commutant → star y = y →
      ∃ z : ℝ, ∑ i, b i * y * star (b i) = (z : ℂ) • (1 : H →L[ℂ] H) := fun y hy hyN hys => by
    obtain ⟨z, hz⟩ := hM _ (sum_mem fun i _ => mul_mem (mul_mem (hb.mem i) hy)
      (star_mem (hb.mem i))) (hb.sum_mul_mul_star_mem_commutant hEe hyN)
    have h1 : star (∑ i, b i * y * star (b i)) = ∑ i, b i * y * star (b i) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul, star_mul, star_star, hys, mul_assoc]
    rw [hz, star_smul, star_one] at h1
    have h2 : (star z - z) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, h1, sub_self]
    have h3 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right one_ne_zero)
    exact ⟨z.re, by rw [hz, Complex.conj_eq_iff_re.1 h3]⟩
  obtain ⟨p, hp⟩ := hscalar h hh hhN hhs
  obtain ⟨q, hq⟩ := hscalar (h * h) (mul_mem hh hh) (mul_mem hhN hhN) (by rw [star_mul, hhs])
  set C := 8 * ‖h‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  let g : ℝ → ℝ := fun ε => (1 + C * ε ^ 2) * (r + 2 * ε * p + ε ^ 2 * q)
  have hsmall : ∀ᶠ ε : ℝ in nhds 0, |ε| * ‖h‖ < 1 / 2 := by
    have h1 : Filter.Tendsto (fun ε : ℝ => |ε| * ‖h‖) (nhds 0) (nhds (|0| * ‖h‖)) :=
      (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero, zero_mul] at h1
    exact h1.eventually_lt_const (by norm_num)
  have hlocal : IsLocalMin g 0 := by
    filter_upwards [hsmall] with ε hε
    have hg0 : g 0 = r := by simp [g]
    rw [hg0]
    have hunit : IsUnit (1 - -((ε : ℂ) • h)) := isUnit_one_sub_of_norm_lt_one (by
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      linarith)
    rw [sub_neg_eq_add] at hunit
    obtain ⟨v, hv⟩ := hunit
    have huw : (1 + (ε : ℂ) • h) * ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
      rw [← hv]; exact v.mul_inv
    have hwu : ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (1 + (ε : ℂ) • h) = 1 := by
      rw [← hv]; exact v.inv_mul
    set w : H →L[ℂ] H := ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
    obtain ⟨t, F, c, ht0, ht, hF, hc, hsum⟩ := exists_weighted hN hτ hE hb
      (add_mem (one_mem M) (M.smul_mem _ hh)) (add_mem (one_mem _) (N.commutant.smul_mem _ hhN))
      (by rw [star_add, star_one, star_smul, hhs, Complex.star_def, Complex.conj_ofReal]) huw hwu
    have htle := re_trace_inv_sq_le hτ hh h0 hε.le hwu huw
    rw [ht, Complex.ofReal_re] at htle
    have hexp : ∑ i, b i * ((1 + (ε : ℂ) • h) * (1 + (ε : ℂ) • h)) * star (b i) =
        ((r + 2 * ε * p + ε ^ 2 * q : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      have h1 : ∀ i, b i * ((1 + (ε : ℂ) • h) * (1 + (ε : ℂ) • h)) * star (b i) =
          b i * star (b i) + (2 * (ε : ℂ)) • (b i * h * star (b i)) +
            ((ε : ℂ) * ε) • (b i * (h * h) * star (b i)) := fun i => by
        simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
        module
      simp only [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hr,
        hp, hq, smul_smul, smul_smul, ← add_smul, ← add_smul]
      push_cast
      congr 1
      ring
    rw [hexp, smul_smul, ← Complex.ofReal_mul] at hsum
    obtain ⟨s, hs⟩ := exists_nnreal_of_smul_one_nonneg (H := H)
      (c := ((t * (r + 2 * ε * p + ε ^ 2 * q) : ℝ) : ℂ))
      (by rw [← hsum]; exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg (c i))
    have hrs := hmin F c s hF hc (by rw [hsum, hs])
    have hs' : t * (r + 2 * ε * p + ε ^ 2 * q) = s := by exact_mod_cast hs
    have hrs' : (r : ℝ) ≤ t * (r + 2 * ε * p + ε ^ 2 * q) := by
      rw [hs']
      exact_mod_cast hrs
    have hpos : 0 < r + 2 * ε * p + ε ^ 2 * q := by
      by_contra hneg
      have := mul_nonneg ht0.le (neg_nonneg.2 (not_lt.1 hneg))
      linarith
    exact hrs'.trans (mul_le_mul_of_nonneg_right htle hpos.le)
  have hder : HasDerivAt g (2 * p) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => 1 + C * ε ^ 2) (C * (2 * 0)) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul C).const_add 1
    have h2 : HasDerivAt (fun ε : ℝ => r + 2 * ε * p + ε ^ 2 * q) (2 * p + 2 * 0 * q) 0 := by
      have h3 : HasDerivAt (fun ε : ℝ => (r : ℝ) + 2 * ε * p) (2 * p) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const p).const_add (r : ℝ)
      have h4 : HasDerivAt (fun ε : ℝ => ε ^ 2 * q) (2 * 0 * q) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const q
      exact h3.add h4
    exact (h1.mul h2).congr_deriv (by ring)
  have hp0 : p = 0 := by
    have := hlocal.hasDerivAt_eq_zero hder
    linarith
  rw [hp, hp0, Complex.ofReal_zero, zero_smul]

variable {N M : VonNeumannAlgebra H}

/-- The minimal index of an inclusion of factors is at most its Jones index. -/
theorem minimalIndex_le_jonesIndex (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) : minimalIndex N M ≤ jonesIndex N M := by
  have hH := nontrivial_of_isTrace hτ
  by_cases h : jonesIndex N M = ⊤
  · rw [h]
    exact le_top
  have hE := hτ.isExpectation_traceExpectation hNM
  have heq : jonesIndex N M = kosakiIndex N M (traceExpectation N τ) := by
    rw [kosakiIndex_eq_quasiBasisIndex hN hM hE]
    exact jonesIndex_eq_quasiBasisIndex_traceExpectation
      (fun _ _ _ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
      hN hM hNM hτ
  rw [heq] at h ⊢
  exact iInf₂_le _ ⟨hE, isNormalOn_of_kosakiIndex_ne_top hE h⟩

/-- The minimal index and the Jones index are infinite at the same time. -/
theorem minimalIndex_eq_top_iff (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) : minimalIndex N M = ⊤ ↔ jonesIndex N M = ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← top_le_iff, ← h]
    exact minimalIndex_le_jonesIndex hN hM hNM hτ
  · refine iInf₂_eq_top.2 fun E hE => ?_
    by_contra hne
    exact (exists_isExpectation_kosakiIndex_ne_top_iff hN hM hNM hτ).1 ⟨E, hE.1, hne⟩ h

/-- A quasi-basis of an expectation that preserves the trace has the Jones index as its sum. -/
theorem exists_sum_eq [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (hE : IsConditionalExpectation N M τ E) (hb : IsQuasiBasis M E b) :
    ∃ r : ℝ≥0, ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) ∧ jonesIndex N M = r := by
  have hEe := hE.isExpectation
  obtain ⟨z, hz⟩ := hM _ (sum_mem fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i)))
    (mem_commutant_iff.2 fun m hm => hb.sum_mul_star_comm hEe hm)
  obtain ⟨r, rfl⟩ := exists_nnreal_of_smul_one_nonneg (H := H) (c := z)
    (by rw [← hz]; exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg (b i))
  have h := quasiBasisIndex_eq hEe hb hz
  refine ⟨r, hz, ?_⟩
  rw [jonesIndex_eq_quasiBasisIndex hN hEe hτ (fun x hx => hE.map_eq hx)
    (by rw [h]; exact ENNReal.coe_ne_top), h]

/-- The two indices agree exactly when the trace of the larger factor and that of the commutant of
the smaller one agree on the relative commutant. -/
theorem minimalIndex_eq_jonesIndex_iff_tracesAgree (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    minimalIndex N M = jonesIndex N M ↔ TracesAgree N M := by
  have hH := nontrivial_of_isTrace hτ
  refine ⟨fun heq σ E n b hσ hE hb x hx hxN => ?_, fun hagree => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := exists_sum_eq hN hM hσ hE hb
    have hzero := fun {h : H →L[ℂ] H} => sum_eq_zero_of_forall_le hN hM hσ hE hb hr
      (fun F c s hF hc hs => by
        have h1 : minimalIndex N M ≤ kosakiIndex N M F := iInf₂_le F ⟨hF, hc.isNormalOn hF⟩
        rw [heq, hr', kosakiIndex_eq_quasiBasisIndex hN hM hF, quasiBasisIndex_eq hF hc hs] at h1
        exact_mod_cast h1) (h := h)
    have hself : ∀ y ∈ M, y ∈ N.commutant → star y = y →
        ∑ i, b i * y * star (b i) = σ y • ∑ i, b i * star (b i) := fun y hy hyN hys => by
      have h1 := hzero (h := y - σ y • 1) (sub_mem hy (M.smul_mem _ (one_mem M)))
        (sub_mem hyN (N.commutant.smul_mem _ (one_mem _)))
        (by
          rw [star_sub, star_smul, star_one, hys, Complex.star_def, ← hσ.map_star hy, hys])
        (by rw [hσ.map_sub hy (M.smul_mem _ (one_mem M)), hσ.map_smul _ (one_mem M), hσ.map_one,
          mul_one, sub_self])
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] at h1
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero] at h1
      exact h1
    have ha : x + star x ∈ M := add_mem hx (star_mem hx)
    have hb' : Complex.I • (x - star x) ∈ M := M.smul_mem _ (sub_mem hx (star_mem hx))
    have h1 := hself _ ha (add_mem hxN (star_mem hxN)) (by rw [star_add, star_star, add_comm])
    have h2 := hself _ hb' (N.commutant.smul_mem _ (sub_mem hxN (star_mem hxN))) (by
      rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
        neg_sub])
    have hx2 : x = (2⁻¹ : ℂ) • (x + star x) - (Complex.I / 2) • (Complex.I • (x - star x)) := by
      rw [smul_smul, div_mul_eq_mul_div, Complex.I_mul_I]
      module
    have hσx : σ x = 2⁻¹ * σ (x + star x) - Complex.I / 2 * σ (Complex.I • (x - star x)) := by
      conv_lhs => rw [hx2]
      rw [hσ.map_sub (M.smul_mem _ ha) (M.smul_mem _ hb'), hσ.map_smul _ ha, hσ.map_smul _ hb']
    have hsum : ∑ i, b i * x * star (b i) = (2⁻¹ : ℂ) • (∑ i, b i * (x + star x) * star (b i)) -
        (Complex.I / 2) • ∑ i, b i * (Complex.I • (x - star x)) * star (b i) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hx2]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [hsum, h1, h2, hσx, smul_smul, smul_smul, ← sub_smul]
  · refine le_antisymm (minimalIndex_le_jonesIndex hN hM hNM hτ) ?_
    by_cases htop : jonesIndex N M = ⊤
    · rw [(minimalIndex_eq_top_iff hN hM hNM hτ).2 htop]
      exact le_top
    obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ htop
    have hE := (hτ.isExpectation_traceExpectation hNM).isConditionalExpectation hτ fun x hx =>
      hτ.traceExpectation_trace hNM hx
    obtain ⟨r, hr, hr'⟩ := exists_sum_eq hN hM hτ hE hb
    rw [hr']
    refine le_iInf₂ fun F hF => ?_
    rw [kosakiIndex_eq_quasiBasisIndex hN hM hF.1]
    by_cases hFtop : quasiBasisIndex M F = ⊤
    · rw [hFtop]
      exact le_top
    obtain ⟨m, c, s, hc, hs⟩ := exists_basis_of_quasiBasisIndex_ne_top hFtop
    rw [quasiBasisIndex_eq hF.1 hc hs]
    exact_mod_cast le_of_tracesAgree hτ hE hb hr (fun x hx hxN => hagree τ _ n b hτ hE hb x hx hxN)
      hF.1 hc hs

/-- **The minimal index and the Jones index.**  For factors `N ≤ M` of type II₁ and finite Jones
index the two numbers are equal exactly when the subfactor is extremal. -/
theorem minimalIndex_eq_jonesIndex_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) : minimalIndex N M = jonesIndex N M ↔ IsExtremal N M := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  rw [minimalIndex_eq_jonesIndex_iff_tracesAgree hN.1 hM.1 hNM hτ]
  exact ⟨fun ht => ⟨hN, hM, hNM, h, ht⟩, fun ht => ht.2.2.2.2⟩

/-- The minimal index of an irreducible subfactor of type II₁ is its Jones index, finite or not. -/
theorem minimalIndex_eq_jonesIndex_of_isIrreducible (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (h : IsIrreducible N M) : minimalIndex N M = jonesIndex N M := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  refine (minimalIndex_eq_jonesIndex_iff_tracesAgree hN.1 hM.1 h.1 hτ).2
    fun σ E n b hσ _ _ x hx hxN => ?_
  obtain ⟨z, rfl⟩ := h.2 x hx hxN
  rw [hσ.map_smul _ (one_mem M), hσ.map_one, mul_one, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_one, smul_mul_assoc]

end Checks.MinimalIndex
