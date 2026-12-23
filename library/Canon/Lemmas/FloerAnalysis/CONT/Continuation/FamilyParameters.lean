/-
Smooth functions on a vector space that depend on countably many parameters.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Bases

/-!
# Series of bump functions

A countable family of small bump functions in an open subset of a finite-dimensional space, one
inside every neighbourhood of every point, gives smooth functions `series h c` with values in
`ℝ^m` that depend on a sequence `c` of parameters: the parameters enter through a bounded
function, so all derivatives are bounded independently of `c` and depend continuously on `c` for
the product topology.  The parameters form a Baire space and may be moved in any finite set of
places.

## Main definitions and results

* `FloerAnalysis.Continuation.IsBumpFamily O δ h`: the hypotheses on the bump functions.
* `FloerAnalysis.Continuation.exists_isBumpFamily`: they exist.
* `FloerAnalysis.Continuation.series h c`: the function of the parameters `c`.
-/

open Set Filter Function Metric
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Countably many non-negative smooth functions with compact supports in `O`, one positive at a
given point inside each neighbourhood of it, whose derivatives of every order have a summable
bound, that of order zero with sum at most `δ`. -/
structure IsBumpFamily (O : Set V) (δ : ℝ) (h : ℕ → V → ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (h k)
  hasCompactSupport : ∀ k, HasCompactSupport (h k)
  tsupport_subset : ∀ k, tsupport (h k) ⊆ O
  nonneg : ∀ k z, 0 ≤ h k z
  exists_mem : ∀ z ∈ O, ∀ W ∈ 𝓝 z, ∃ k, tsupport (h k) ⊆ W ∧ 0 < h k z
  exists_bound : ∃ M : ℕ → ℕ → ℝ, (∀ i, Summable (M i)) ∧ ∑' k, M 0 k ≤ δ ∧
    ∀ i k z, ‖iteratedFDeriv ℝ i (h k) z‖ ≤ M i k

/-- Such families exist. -/
theorem exists_isBumpFamily [FiniteDimensional ℝ V] {O : Set V} (hO : IsOpen O) {δ : ℝ}
    (hδ : 0 < δ) : ∃ h : ℕ → V → ℝ, IsBumpFamily O δ h := by
  classical
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : Nonempty V := ⟨0⟩
  set q := TopologicalSpace.denseSeq V
  let bump : (k : ℕ) → ContDiffBump (q k.unpair.1) := fun k =>
    { rIn := 1 / (2 * (k.unpair.2 + 1 : ℝ))
      rOut := 1 / (k.unpair.2 + 1 : ℝ)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith [(k.unpair.2.cast_nonneg : (0 : ℝ) ≤ _)] }
  let f : ℕ → V → ℝ := fun k =>
    if closedBall (q k.unpair.1) (bump k).rOut ⊆ O then bump k else 0
  have hf : ∀ k, ContDiff ℝ ∞ (f k) := fun k => by
    simp only [f]
    split_ifs
    exacts [(bump k).contDiff, contDiff_const]
  have hfc : ∀ k, HasCompactSupport (f k) := fun k => by
    simp only [f]
    split_ifs
    exacts [(bump k).hasCompactSupport, HasCompactSupport.zero]
  have hfi : ∀ k i, ∃ C, ∀ z, ‖iteratedFDeriv ℝ i (f k) z‖ ≤ C := fun k i =>
    ((hf k).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hfc k).iteratedFDeriv i)
  choose C hC using hfi
  have hC0 : ∀ k i, 0 ≤ C k i := fun k i => (norm_nonneg _).trans (hC k i 0)
  set w : ℕ → ℝ := fun k => δ * (1 / 2) ^ (k + 1) / (1 + ∑ i ∈ Finset.range (k + 1), C k i)
  have hden : ∀ k, (0 : ℝ) < 1 + ∑ i ∈ Finset.range (k + 1), C k i := fun k =>
    lt_add_of_pos_of_le one_pos (Finset.sum_nonneg fun i _ => hC0 k i)
  have hw : ∀ k, 0 < w k := fun k => div_pos (mul_pos hδ (by positivity)) (hden k)
  have hwC : ∀ i k, i ≤ k → w k * C k i ≤ δ * (1 / 2) ^ (k + 1) := fun i k hik => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (hden k)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Finset.single_le_sum (f := C k) (fun j _ => hC0 k j)
      (Finset.mem_range.2 (show i < k + 1 by omega))]
  have hgeo : HasSum (fun k : ℕ => δ * (1 / 2 : ℝ) ^ (k + 1)) δ := by
    have h := (hasSum_geometric_two' δ)
    refine h.congr_fun fun k => ?_
    rw [pow_succ, one_div_pow]
    ring
  have hsum : ∀ i, Summable fun k => w k * C k i := fun i =>
    hgeo.summable.of_norm_bounded_eventually_nat (eventually_atTop.2 ⟨i, fun k hk => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw k).le (hC0 k i))]
      exact hwC i k hk⟩)
  refine ⟨fun k => w k • f k, fun k => (hf k).const_smul (w k), fun k => (hfc k).smul_left,
    fun k => ?_, fun k z => mul_nonneg (hw k).le ?_, fun z hz W hW => ?_,
    fun i k => w k * C k i, hsum, ?_, fun i k z => ?_⟩
  · refine (tsupport_smul_subset_right (fun _ : V => w k) (f k)).trans ?_
    simp only [f]
    split_ifs with h
    · rw [(bump k).tsupport_eq]; exact h
    · simp [tsupport]
  · simp only [f]
    split_ifs
    exacts [(bump k).nonneg, le_rfl]
  · obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (hO.mem_nhds hz))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨l, hl⟩ := (TopologicalSpace.denseRange_denseSeq V).exists_dist_lt z
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    refine ⟨Nat.pair l n, ?_⟩
    have hk1 : q (Nat.pair l n).unpair.1 = q l := by rw [Nat.unpair_pair]
    have hk2 : (bump (Nat.pair l n)).rOut = 1 / ((n : ℝ) + 1) := by
      simp only [bump, Nat.unpair_pair]
    have hsub : closedBall (q (Nat.pair l n).unpair.1) (bump (Nat.pair l n)).rOut ⊆ W ∩ O := by
      rw [hk2, hk1]
      intro y hy
      refine hrsub (mem_ball.2 ?_)
      calc dist y z ≤ dist y (q l) + dist (q l) z := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt ((mem_closedBall.1 hy).trans hn.le)
            (by rw [dist_comm]; exact hl.trans hn)
        _ = r := add_halves r
    have hfk : f (Nat.pair l n) = bump (Nat.pair l n) := if_pos (hsub.trans inter_subset_right)
    refine ⟨(tsupport_smul_subset_right (fun _ : V => w _) (f _)).trans ?_, mul_pos (hw _) ?_⟩
    · rw [hfk, ContDiffBump.tsupport_eq]
      exact hsub.trans inter_subset_left
    · have : z ∈ support (f (Nat.pair l n)) := by
        rw [hfk, ContDiffBump.support_eq, mem_ball, hk2, hk1]
        exact hl
      rw [hfk] at this ⊢
      exact (bump (Nat.pair l n)).nonneg.lt_of_ne' this
  · calc ∑' k, w k * C k 0 ≤ ∑' k, δ * (1 / 2 : ℝ) ^ (k + 1) :=
          (hsum 0).tsum_le_tsum (fun k => hwC 0 k k.zero_le) hgeo.summable
      _ = δ := hgeo.tsum_eq
  · rw [show (w k • f k) = fun z => w k • f k z from rfl,
      iteratedFDeriv_const_smul_apply' ((hf k).contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (hw k).le]
    exact mul_le_mul_of_nonneg_left (hC k i z) (hw k).le

/-- The bounded function through which the parameters enter. -/
def squash (r : ℝ) : ℝ := Real.arctan r / 2

/-- It is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash := Real.contDiff_arctan.div_const 2

/-- It has values in `[-1, 1]`. -/
theorem abs_squash_le (r : ℝ) : |squash r| ≤ 1 := by
  rw [squash, abs_le]
  constructor <;>
    linarith [Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r, Real.pi_le_four]

/-- Its derivative. -/
theorem hasDerivAt_squash (r : ℝ) : HasDerivAt squash (1 / (1 + r ^ 2) / 2) r :=
  (Real.hasDerivAt_arctan r).div_const 2

variable {m : ℕ}

/-- The parameter in the place `k` of the series. -/
def squashVec (c : ℕ → Fin m → ℝ) (k : ℕ) : Fin m → ℝ := fun j => squash (c k j)

/-- The parameters enter by vectors of norm at most one. -/
theorem norm_squashVec_le (c : ℕ → Fin m → ℝ) (k : ℕ) : ‖squashVec c k‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => abs_squash_le (c k j)

/-- The function of the parameters `c`. -/
def series (h : ℕ → V → ℝ) (c : ℕ → Fin m → ℝ) (z : V) : Fin m → ℝ :=
  ∑' k, h k z • squashVec c k

namespace IsBumpFamily

variable {O : Set V} {δ : ℝ} {h : ℕ → V → ℝ} (hh : IsBumpFamily O δ h) (c : ℕ → Fin m → ℝ)

include hh

/-- The terms are smooth. -/
theorem contDiff_term (k : ℕ) : ContDiff ℝ ∞ fun z => h k z • squashVec c k :=
  (hh.contDiff k).smul contDiff_const

/-- The derivatives of the terms have a summable bound that does not depend on the parameters. -/
theorem exists_term_bound : ∃ M : ℕ → ℕ → ℝ, (∀ i, Summable (M i)) ∧ ∑' k, M 0 k ≤ δ ∧
    ∀ (c : ℕ → Fin m → ℝ) i k z,
      ‖iteratedFDeriv ℝ i (fun z => h k z • squashVec c k) z‖ ≤ M i k := by
  obtain ⟨M, hM, hM0, hb⟩ := hh.exists_bound
  refine ⟨M, hM, hM0, fun c i k z => ?_⟩
  set L : ℝ →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (squashVec c k)
  rw [show (fun z => h k z • squashVec c k) = L ∘ h k from rfl,
    L.iteratedFDeriv_comp_left (hh.contDiff k).contDiffAt (by exact_mod_cast le_top)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((one_mul _).trans_le (hb i k z)))
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact norm_squashVec_le c k

/-- The series is smooth. -/
theorem contDiff_series : ContDiff ℝ ∞ (series h c) := by
  obtain ⟨M, hM, -, hb⟩ := hh.exists_term_bound (m := m)
  exact contDiff_tsum (fun k => hh.contDiff_term c k) (fun i _ => hM i) fun i k z _ => hb c i k z

/-- Its derivatives are bounded independently of the parameters. -/
theorem exists_series_bound (i : ℕ) :
    ∃ C, ∀ (c : ℕ → Fin m → ℝ) z, ‖iteratedFDeriv ℝ i (series h c) z‖ ≤ C := by
  obtain ⟨M, hM, -, hb⟩ := hh.exists_term_bound (m := m)
  refine ⟨∑' k, M i k, fun c z => ?_⟩
  rw [show series h c = fun z => ∑' k, h k z • squashVec c k from rfl,
    iteratedFDeriv_tsum_apply (fun k => hh.contDiff_term c k) (fun i _ => hM i)
      (fun i k z _ => hb c i k z) (N := ⊤) (by exact_mod_cast le_top) z]
  exact tsum_of_norm_bounded (hM i).hasSum fun k => hb c i k z

/-- Its values have norm at most `δ`. -/
theorem norm_series_le (z : V) : ‖series h c z‖ ≤ δ := by
  obtain ⟨M, hM, hM0, hb⟩ := hh.exists_term_bound (m := m)
  refine (tsum_of_norm_bounded (hM 0).hasSum fun k => ?_).trans hM0
  simpa using hb c 0 k z

/-- It vanishes off `O`. -/
theorem series_eq_zero {z : V} (hz : z ∉ O) : series h c z = 0 := by
  have h0 : ∀ k, h k z = 0 := fun k => image_eq_zero_of_notMem_tsupport fun hk =>
    hz (hh.tsupport_subset k hk)
  simp [series, h0]

/-- The derivatives of the series are continuous in the parameters and the point together. -/
theorem continuous_iteratedFDeriv_series (i : ℕ) :
    Continuous fun a : (ℕ → Fin m → ℝ) × V => iteratedFDeriv ℝ i (series h a.1) a.2 := by
  obtain ⟨M, hM, -, hb⟩ := hh.exists_term_bound (m := m)
  have heq : (fun a : (ℕ → Fin m → ℝ) × V => iteratedFDeriv ℝ i (series h a.1) a.2) =
      fun a => ∑' k, iteratedFDeriv ℝ i (fun z => h k z • squashVec a.1 k) a.2 :=
    funext fun a => iteratedFDeriv_tsum_apply (fun k => hh.contDiff_term a.1 k) (fun i _ => hM i)
      (fun i k z _ => hb a.1 i k z) (N := ⊤) (by exact_mod_cast le_top) a.2
  rw [heq]
  refine continuous_tsum (fun k => ?_) (hM i) fun k a => hb a.1 i k a.2
  have hterm : (fun a : (ℕ → Fin m → ℝ) × V =>
      iteratedFDeriv ℝ i (fun z => h k z • squashVec a.1 k) a.2) = fun a =>
      (ContinuousLinearMap.toSpanSingleton ℝ (squashVec a.1 k)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ i (h k) a.2) := by
    funext a
    exact (ContinuousLinearMap.toSpanSingleton ℝ (squashVec a.1 k)).iteratedFDeriv_comp_left
      (hh.contDiff k).contDiffAt (by exact_mod_cast le_top)
  rw [hterm]
  have hsq : Continuous fun a : (ℕ → Fin m → ℝ) × V =>
      ContinuousLinearMap.toSpanSingleton ℝ (squashVec a.1 k) :=
    (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ (Fin m → ℝ)).toLinearMap.continuous_of_finiteDimensional.comp <|
      continuous_pi fun j => contDiff_squash.continuous.comp <|
        (continuous_apply j).comp ((continuous_apply k).comp continuous_fst)
  exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i => V) ℝ
    (Fin m → ℝ)).continuous₂.comp (hsq.prodMk
      (((hh.contDiff k).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_snd))

/-- The series is continuous in the parameters and the point together. -/
theorem continuous_series : Continuous fun a : (ℕ → Fin m → ℝ) × V => series h a.1 a.2 := by
  exact ((continuous_eval_const (fun _ : Fin 0 => (0 : V))).comp
    (hh.continuous_iteratedFDeriv_series 0)).congr fun a => iteratedFDeriv_zero_apply _

end IsBumpFamily

/-- The parameters moved by `a` in the places `y`. -/
def moved {n : ℕ} (c : ℕ → Fin m → ℝ) (y : Fin n → ℕ × Fin m) (a : Fin n → ℝ) :
    ℕ → Fin m → ℝ :=
  fun k j => c k j + ∑ i, if y i = (k, j) then a i else 0

/-- Nothing moved. -/
theorem moved_zero {n : ℕ} (c : ℕ → Fin m → ℝ) (y : Fin n → ℕ × Fin m) : moved c y 0 = c := by
  funext k j
  simp [moved]

/-- The moved parameters depend continuously on the motion. -/
theorem continuous_moved {n : ℕ} (c : ℕ → Fin m → ℝ) (y : Fin n → ℕ × Fin m) :
    Continuous (moved c y) := by
  refine continuous_pi fun k => continuous_pi fun j => continuous_const.add
    (continuous_finsetSum _ fun i _ => ?_)
  split_ifs
  exacts [continuous_apply i, continuous_const]

variable {O : Set V} {δ : ℝ} {h : ℕ → V → ℝ}

/-- Moving finitely many parameters adds a finite sum. -/
theorem IsBumpFamily.series_moved (hh : IsBumpFamily O δ h) {n : ℕ} (c : ℕ → Fin m → ℝ)
    (y : Fin n → ℕ × Fin m) (a : Fin n → ℝ) (z : V) :
    series h (moved c y a) z = series h c z +
      ∑ k ∈ Finset.univ.image fun i => (y i).1,
        h k z • (squashVec (moved c y a) k - squashVec c k) := by
  classical
  obtain ⟨M, hM, -, hb⟩ := hh.exists_term_bound (m := m)
  have hs : ∀ c' : ℕ → Fin m → ℝ, Summable fun k => h k z • squashVec c' k := fun c' =>
    Summable.of_norm_bounded (hM 0) fun k => by simpa using hb c' 0 k z
  rw [series, series, ← sub_eq_iff_eq_add', ← (hs _).tsum_sub (hs _),
    tsum_eq_sum (s := Finset.univ.image fun i => (y i).1) fun k hk => ?_]
  · exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
  · have : moved c y a k = c k := by
      funext j
      rw [moved, Finset.sum_eq_zero fun i _ => if_neg fun he =>
        hk (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by rw [he]⟩), add_zero]
    rw [show squashVec (moved c y a) k = squashVec c k from funext fun j => by
      simp only [squashVec, this], sub_self]

/-- The series is smooth in the motion and the point together. -/
theorem IsBumpFamily.contDiff_series_moved (hh : IsBumpFamily O δ h) {n : ℕ}
    (c : ℕ → Fin m → ℝ) (y : Fin n → ℕ × Fin m) :
    ContDiff ℝ ∞ fun q : (Fin n → ℝ) × V => series h (moved c y q.1) q.2 := by
  simp only [hh.series_moved c y]
  refine ((hh.contDiff_series c).comp contDiff_snd).add (ContDiff.sum fun k _ => ?_)
  refine ((hh.contDiff k).comp contDiff_snd).smul ((contDiff_pi.2 fun j => ?_).sub contDiff_const)
  refine contDiff_squash.comp (contDiff_const.add (ContDiff.sum fun i _ => ?_))
  split_ifs
  exacts [(contDiff_apply ℝ ℝ i).comp contDiff_fst, contDiff_const]

/-- The derivative of the series in a motion. -/
theorem IsBumpFamily.hasDerivAt_series_moved (hh : IsBumpFamily O δ h) {n : ℕ}
    (c : ℕ → Fin m → ℝ) (y : Fin n → ℕ × Fin m) (a : Fin n → ℝ) (z : V) :
    HasDerivAt (fun r : ℝ => series h (moved c y (r • a)) z)
      (∑ i, (a i * h (y i).1 z * (1 / (1 + c (y i).1 (y i).2 ^ 2) / 2)) •
        Pi.single (y i).2 (1 : ℝ)) 0 := by
  classical
  simp only [hh.series_moved c y]
  refine ((hasDerivAt_pi.2 fun j => ?_).const_add _).congr_of_eventuallyEq EventuallyEq.rfl
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, squashVec, smul_eq_mul]
  have hk : ∀ k, HasDerivAt (fun r : ℝ => h k z * (squash (moved c y (r • a) k j) - squash (c k j)))
      (h k z * (1 / (1 + c k j ^ 2) / 2 * ∑ i, if y i = (k, j) then a i else 0)) 0 := fun k => by
    have h1 : HasDerivAt (fun r : ℝ => moved c y (r • a) k j)
        (∑ i, if y i = (k, j) then a i else 0) 0 := by
      simp only [moved, Pi.smul_apply, smul_eq_mul, ← mul_ite_zero, ← Finset.mul_sum]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (∑ i, if y i = (k, j) then a i else 0)).const_add (c k j)
    exact (((hasDerivAt_squash (c k j)).comp_of_eq 0 h1 (by simp [moved])).sub_const _).const_mul _
  refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ.image fun i => (y i).1) => hk k).congr_deriv ?_
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (y i).1]
  · by_cases hj : (y i).2 = j
    · subst hj
      simp [mul_comm, mul_left_comm, mul_assoc]
    · simp [Prod.ext_iff, hj]
  · intro k _ hk
    rw [if_neg fun he => hk (by rw [he])]
  · intro h'
    exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩) h'

end FloerAnalysis.Continuation
