/-
Families of functions that are bounded in local Lebesgue and Sobolev norms.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.DiracSystem.WeakDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Families bounded in local norms

For a family of functions on an open set `U` of a finite-dimensional space, boundedness in the
local norm of `Lᵖ` asks that on every compact subset of `U` the integrals of the `p`th powers be
bounded along the family.  Boundedness in the local norm of the Sobolev space of order `k` is
defined by recursion: the family and its derivatives along a fixed family of vectors, `k` times
over, are bounded in square mean on compact sets.  No constant is tracked, and sums, smooth
coefficients and products of two families keep boundedness by the rules of Leibniz and Hölder.

## Main definitions

* `DiracSystem.IsLocBdd μ p U u`: the family `u` is bounded in the local norm of `Lᵖ`.
* `DiracSystem.IsBddSobolev μ v U k u`: it is bounded in the local norm of order `k`.

## Main results

* `DiracSystem.IsBddSobolev.clm_apply`: smooth coefficients preserve boundedness.
* `DiracSystem.IsBddSobolev.deriv`: derivatives lower the order by one.
-/

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {α : Type*} {ι : Type*}

/-- The functions of the family are continuous on `U`, and on each compact subset the integrals
of the `p`th powers of their norms are bounded along the family. -/
def IsLocBdd (μ : Measure E) (p : ℕ) (U : Set E) (u : α → E → F) : Prop :=
  (∀ n, ContinuousOn (u n) U) ∧
    ∀ K, IsCompact K → K ⊆ U → ∃ C, ∀ n, ∫ x in K, ‖u n x‖ ^ p ∂μ ≤ C

/-- The functions of the family are smooth on `U`, and they and their derivatives along the
vectors `v i` up to the order `k` are bounded in square mean on compact subsets. -/
def IsBddSobolev (μ : Measure E) (v : ι → E) (U : Set E) : ℕ → (α → E → F) → Prop
  | 0, u => (∀ n, ContDiffOn ℝ ∞ (u n) U) ∧ IsLocBdd μ 2 U u
  | k + 1, u => ((∀ n, ContDiffOn ℝ ∞ (u n) U) ∧ IsLocBdd μ 2 U u) ∧
      ∀ i, IsBddSobolev μ v U k fun n x => fderiv ℝ (u n) x (v i)

variable [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Powers of the norm of a function that is continuous on `U` are integrable on compact subsets
of `U`. -/
theorem integrableOn_norm_pow {f : E → F} (hf : ContinuousOn f U) (p : ℕ) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) : IntegrableOn (fun x => ‖f x‖ ^ p) K μ :=
  ((hf.mono hKU).norm.pow p).integrableOn_compact hK

omit [NormedSpace ℝ E] in
omit [NormedSpace ℝ F] in
/-- A bound for a power of a norm on `U` by an integrable expression gives local boundedness. -/
theorem isLocBdd_of_le {p : ℕ} {u : α → E → F} (hu : ∀ n, ContinuousOn (u n) U)
    (h : ∀ K, IsCompact K → K ⊆ U → ∃ (g : α → E → ℝ) (C : ℝ), ∀ n,
      IntegrableOn (g n) K μ ∧ (∀ x ∈ K, ‖u n x‖ ^ p ≤ g n x) ∧ ∫ x in K, g n x ∂μ ≤ C) :
    IsLocBdd μ p U u := by
  refine ⟨hu, fun K hK hKU => ?_⟩
  obtain ⟨g, C, hg⟩ := h K hK hKU
  exact ⟨C, fun n => (setIntegral_mono_on (integrableOn_norm_pow (hu n) p hK hKU) (hg n).1
    hK.measurableSet (hg n).2.1).trans (hg n).2.2⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsFiniteMeasureOnCompacts μ] in
/-- Families that agree on `U` are bounded together. -/
theorem IsLocBdd.congr {p : ℕ} {u w : α → E → F} (h : IsLocBdd μ p U u)
    (he : ∀ n, EqOn (u n) (w n) U) : IsLocBdd μ p U w := by
  refine ⟨fun n => (h.1 n).congr (he n).symm, fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := h.2 K hK hKU
  refine ⟨C, fun n => le_of_eq_of_le ?_ (hC n)⟩
  exact setIntegral_congr_fun hK.measurableSet fun x hx => by
    simp only [he n (hKU hx)]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ F'] in
/-- A family dominated in norm by a multiple of a bounded one, plus a constant, is bounded. -/
theorem IsLocBdd.of_norm_le {p : ℕ} {u : α → E → F} {w : α → E → F'} (hw : IsLocBdd μ p U w)
    (hu : ∀ n, ContinuousOn (u n) U)
    (h : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∀ x ∈ K, ‖u n x‖ ≤ M * ‖w n x‖) :
    IsLocBdd μ p U u := by
  refine isLocBdd_of_le hu fun K hK hKU => ?_
  obtain ⟨M, hM⟩ := h K hK hKU
  obtain ⟨C, hC⟩ := hw.2 K hK hKU
  refine ⟨fun n x => |M| ^ p * ‖w n x‖ ^ p, |M| ^ p * C, fun n =>
    ⟨(integrableOn_norm_pow (hw.1 n) p hK hKU).const_mul _, fun x hx => ?_, ?_⟩⟩
  · dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hM n x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))) p
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (by positivity)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A family bounded pointwise on compact sets is bounded in every local norm. -/
theorem isLocBdd_of_bound {p : ℕ} {u : α → E → F} (hu : ∀ n, ContinuousOn (u n) U)
    (h : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∀ x ∈ K, ‖u n x‖ ≤ M) :
    IsLocBdd μ p U u := by
  refine isLocBdd_of_le hu fun K hK hKU => ?_
  obtain ⟨M, hM⟩ := h K hK hKU
  exact ⟨fun _ _ => |M| ^ p, ∫ _ in K, |M| ^ p ∂μ, fun n =>
    ⟨integrableOn_const (hs := hK.measure_lt_top.ne), fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) ((hM n x hx).trans (le_abs_self M)) p, le_rfl⟩⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A higher exponent gives boundedness for a lower one. -/
theorem IsLocBdd.mono_exponent {p q : ℕ} {u : α → E → F} (hu : IsLocBdd μ q U u) (hpq : p ≤ q) :
    IsLocBdd μ p U u := by
  refine isLocBdd_of_le hu.1 fun K hK hKU => ?_
  obtain ⟨C, hC⟩ := hu.2 K hK hKU
  refine ⟨fun n x => 1 + ‖u n x‖ ^ q, (∫ _ in K, (1 : ℝ) ∂μ) + C, fun n =>
    ⟨Integrable.fun_add (integrableOn_const (hs := hK.measure_lt_top.ne))
        (integrableOn_norm_pow (hu.1 n) q hK hKU), fun x _ => ?_, ?_⟩⟩
  · rcases le_total ‖u n x‖ 1 with h | h
    · linarith [pow_le_one₀ (norm_nonneg _) h (n := p), pow_nonneg (norm_nonneg (u n x)) q]
    · linarith [pow_le_pow_right₀ h hpq]
  · rw [integral_add (integrableOn_const (C := (1 : ℝ)) (hs := hK.measure_lt_top.ne))
      (integrableOn_norm_pow (hu.1 n) q hK hKU)]
    linarith [hC n]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The sum of two families bounded in square mean is bounded in square mean. -/
theorem IsLocBdd.add {u w : α → E → F} (hu : IsLocBdd μ 2 U u) (hw : IsLocBdd μ 2 U w) :
    IsLocBdd μ 2 U fun n x => u n x + w n x := by
  refine isLocBdd_of_le (fun n => (hu.1 n).add (hw.1 n)) fun K hK hKU => ?_
  obtain ⟨C, hC⟩ := hu.2 K hK hKU
  obtain ⟨D, hD⟩ := hw.2 K hK hKU
  have i1 := fun n => (integrableOn_norm_pow (μ := μ) (hu.1 n) 2 hK hKU).const_mul 2
  have i2 := fun n => (integrableOn_norm_pow (μ := μ) (hw.1 n) 2 hK hKU).const_mul 2
  refine ⟨fun n x => 2 * ‖u n x‖ ^ 2 + 2 * ‖w n x‖ ^ 2, 2 * C + 2 * D, fun n =>
    ⟨Integrable.fun_add (i1 n) (i2 n), fun x _ => ?_, ?_⟩⟩
  · nlinarith [norm_add_le (u n x) (w n x), norm_nonneg (u n x + w n x),
      sq_nonneg (‖u n x‖ - ‖w n x‖)]
  · rw [integral_add (i1 n) (i2 n), integral_const_mul, integral_const_mul]
    linarith [hC n, hD n]

omit [NormedSpace ℝ E] in
/-- Continuous coefficients preserve local boundedness. -/
theorem IsLocBdd.clm_apply {p : ℕ} {u : α → E → F} (hu : IsLocBdd μ p U u) {a : E → F →L[ℝ] F'}
    (ha : ContinuousOn a U) : IsLocBdd μ p U fun n x => a x (u n x) := by
  refine hu.of_norm_le (fun n => ha.clm_apply (hu.1 n)) fun K hK hKU => ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU)
  exact ⟨M, fun n x hx => ((a x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
/-- The product of two families bounded in the norm of `L⁴` is bounded in square mean. -/
theorem IsLocBdd.bilinear {u : α → E → F} {w : α → E → F'} (hu : IsLocBdd μ 4 U u)
    (hw : IsLocBdd μ 4 U w) {b : E → F →L[ℝ] F' →L[ℝ] G} (hb : ContinuousOn b U) :
    IsLocBdd μ 2 U fun n x => b x (u n x) (w n x) := by
  refine isLocBdd_of_le (fun n => (hb.clm_apply (hu.1 n)).clm_apply (hw.1 n)) fun K hK hKU => ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F' →L[ℝ] G) (hb.mono hKU)
  obtain ⟨C, hC⟩ := hu.2 K hK hKU
  obtain ⟨D, hD⟩ := hw.2 K hK hKU
  have i1 := fun n => (integrableOn_norm_pow (μ := μ) (hu.1 n) 4 hK hKU).const_mul (M ^ 2 / 2)
  have i2 := fun n => (integrableOn_norm_pow (μ := μ) (hw.1 n) 4 hK hKU).const_mul (M ^ 2 / 2)
  refine ⟨fun n x => M ^ 2 / 2 * ‖u n x‖ ^ 4 + M ^ 2 / 2 * ‖w n x‖ ^ 4,
    M ^ 2 / 2 * C + M ^ 2 / 2 * D, fun n => ⟨Integrable.fun_add (i1 n) (i2 n), fun x hx => ?_, ?_⟩⟩
  · have h1 : ‖b x (u n x) (w n x)‖ ≤ M * ‖u n x‖ * ‖w n x‖ :=
      ((b x).le_opNorm₂ _ _).trans (by gcongr; exact hM x hx)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
      mul_nonneg (sq_nonneg M) (sq_nonneg (‖u n x‖ ^ 2 - ‖w n x‖ ^ 2))]
  · rw [integral_add (i1 n) (i2 n), integral_const_mul, integral_const_mul]
    have : 0 ≤ M ^ 2 / 2 := by positivity
    gcongr
    · exact hC n
    · exact hD n

variable {v : ι → E}

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The members of a bounded family are smooth. -/
theorem IsBddSobolev.contDiffOn {k : ℕ} {u : α → E → F} (h : IsBddSobolev μ v U k u) (n : α) :
    ContDiffOn ℝ ∞ (u n) U := by
  cases k with
  | zero => exact h.1 n
  | succ k => exact h.1.1 n

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- A bounded family is bounded in square mean. -/
theorem IsBddSobolev.isLocBdd {k : ℕ} {u : α → E → F} (h : IsBddSobolev μ v U k u) :
    IsLocBdd μ 2 U u := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.1.2

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- Boundedness of order `k + 1` gives that of order `k`. -/
theorem IsBddSobolev.of_succ {k : ℕ} {u : α → E → F} (h : IsBddSobolev μ v U (k + 1) u) :
    IsBddSobolev μ v U k u := by
  induction k generalizing u with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- Boundedness of a higher order gives that of a lower one. -/
theorem IsBddSobolev.mono {k l : ℕ} {u : α → E → F} (h : IsBddSobolev μ v U k u) (hlk : l ≤ k) :
    IsBddSobolev μ v U l u := by
  induction k, hlk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih h.of_succ

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The derivative of a family bounded to order `k + 1` is bounded to order `k`. -/
theorem IsBddSobolev.deriv {k : ℕ} {u : α → E → F} (h : IsBddSobolev μ v U (k + 1) u) (i : ι) :
    IsBddSobolev μ v U k fun n x => fderiv ℝ (u n) x (v i) :=
  h.2 i

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative along a vector of a function that is smooth on an open set is smooth there. -/
theorem contDiffOn_fderiv_apply (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (w : E) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x w) U :=
  (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

omit [MeasurableSpace E] [BorelSpace E] in
/-- Derivatives along two vectors of a function that is smooth on an open set commute there. -/
theorem fderiv_fderiv_apply_comm (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) {x : E}
    (hx : x ∈ U) (y z : E) : fderiv ℝ (fun x => fderiv ℝ f x y) x z =
      fderiv ℝ (fun x => fderiv ℝ f x z) x y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen hU (m := ∞) le_rfl).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hx)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
    (by simpa using ENat.LEInfty.out)).eq z y

omit [MeasurableSpace E] [BorelSpace E] in
/-- The rule of Leibniz for a coefficient that is smooth on an open set. -/
theorem fderiv_clm_apply_on (hU : IsOpen U) {a : E → F →L[ℝ] F'} (ha : ContDiffOn ℝ ∞ a U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (w : E) :
    fderiv ℝ (fun y => a y (f y)) x w = fderiv ℝ a x w (f x) + a x (fderiv ℝ f x w) := by
  rw [fderiv_clm_apply ((ha.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))
    ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))]
  simp [add_comm]

omit [IsFiniteMeasureOnCompacts μ] in
/-- Families that agree on an open set are bounded together. -/
theorem IsBddSobolev.congr (hU : IsOpen U) {k : ℕ} {u w : α → E → F}
    (h : IsBddSobolev μ v U k u) (he : ∀ n, EqOn (u n) (w n) U) : IsBddSobolev μ v U k w := by
  induction k generalizing u w with
  | zero => exact ⟨fun n => (h.1 n).congr (he n).symm, h.2.congr he⟩
  | succ k ih =>
    refine ⟨⟨fun n => (h.1.1 n).congr (he n).symm, h.1.2.congr he⟩, fun i =>
      ih (h.2 i) fun n x hx => ?_⟩
    have := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (he n))
    simp only [this]

/-- Sums of bounded families are bounded. -/
theorem IsBddSobolev.add (hU : IsOpen U) {k : ℕ} {u w : α → E → F}
    (hu : IsBddSobolev μ v U k u) (hw : IsBddSobolev μ v U k w) :
    IsBddSobolev μ v U k fun n x => u n x + w n x := by
  induction k generalizing u w with
  | zero => exact ⟨fun n => (hu.1 n).add (hw.1 n), hu.2.add hw.2⟩
  | succ k ih =>
    refine ⟨⟨fun n => (hu.1.1 n).add (hw.1.1 n), hu.1.2.add hw.1.2⟩, fun i =>
      (ih (hu.2 i) (hw.2 i)).congr hU fun n x hx => ?_⟩
    rw [fderiv_fun_add (((hu.1.1 n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))
      (((hw.1.1 n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))]
    rfl

/-- Smooth coefficients preserve boundedness. -/
theorem IsBddSobolev.clm_apply (hU : IsOpen U) {k : ℕ} {u : α → E → F}
    (hu : IsBddSobolev μ v U k u) {a : E → F →L[ℝ] F'} (ha : ContDiffOn ℝ ∞ a U) :
    IsBddSobolev μ v U k fun n x => a x (u n x) := by
  induction k generalizing u a with
  | zero => exact ⟨fun n => ha.clm_apply (hu.1 n), hu.2.clm_apply ha.continuousOn⟩
  | succ k ih =>
    refine ⟨⟨fun n => ha.clm_apply (hu.1.1 n), hu.1.2.clm_apply ha.continuousOn⟩, fun i => ?_⟩
    exact ((ih hu.of_succ (contDiffOn_fderiv_apply hU ha (v i))).add hU (ih (hu.2 i) ha)).congr hU
      fun n x hx => (fderiv_clm_apply_on hU ha (hu.1.1 n) hx (v i)).symm

/-- A family whose members are one smooth function is bounded. -/
theorem isBddSobolev_const (hU : IsOpen U) (k : ℕ) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    IsBddSobolev μ v U k fun _ : α => f := by
  have hb : ∀ {g : E → F}, ContDiffOn ℝ ∞ g U → IsLocBdd μ 2 U fun _ : α => g := fun hg =>
    isLocBdd_of_bound (fun _ => hg.continuousOn) fun K hK hKU =>
      (hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)).imp fun M hM _ => hM
  induction k generalizing f with
  | zero => exact ⟨fun _ => hf, hb hf⟩
  | succ k ih => exact ⟨⟨fun _ => hf, hb hf⟩, fun i => ih (contDiffOn_fderiv_apply hU hf (v i))⟩

/-- Finite sums of bounded families are bounded. -/
theorem IsBddSobolev.sum (hU : IsOpen U) {k : ℕ} {κ : Type*} (s : Finset κ)
    {u : κ → α → E → F} (h : ∀ j ∈ s, IsBddSobolev μ v U k (u j)) :
    IsBddSobolev μ v U k fun n x => ∑ j ∈ s, u j n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBddSobolev_const (α := α) hU k (contDiffOn_const (c := (0 : F)))
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using (h j (Finset.mem_insert_self j s)).add hU
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end DiracSystem
