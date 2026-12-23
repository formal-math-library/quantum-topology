/-
The dynamics of a short-range interaction and its power series on local elements.
-/
import Canon.Lemmas.BulkGap.CommutatorBound
import Canon.Lemmas.Checks.Quantum.Dynamics
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The dynamics of short-range interactions

The iterated commutators of a local element with the Hamiltonians of large volumes do not depend on
the volume, and the bound on them makes the exponential series of the evolutions converge to that of
the limits for short times, the same for all local elements.  So the dynamics exists, and the orbits
of local elements are analytic.

* `ComparisonTheorems.BulkGap.exists_iterates`: the iterated commutators of a local element.
* `ComparisonTheorems.BulkGap.existsUnique_isDynamics`: the dynamics.
* `ComparisonTheorems.BulkGap.exists_forall_hasSum`: the orbits of local elements as power series.
* `ComparisonTheorems.BulkGap.analyticOnNhd_dynamics`: they are analytic, with their derivatives.
-/

open Filter Topology LatticeDynamics Quantum.Lattice
open scoped Nat

namespace ComparisonTheorems.BulkGap

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Φ : ∀ X : Finset V, VolumeOp d X} {N : ℕ}
  {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- Finitely many terms meet a finite set of sites. -/
theorem IsShortRange.exists_range (hΦ : IsShortRange Φ N) (X : Finset V) :
    ∃ U : Finset V, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ U → Φ Y = 0 := by
  have hfin : ∀ x, {Y : Finset V | x ∈ Y ∧ Φ Y ≠ 0}.Finite := fun x => by
    by_contra h
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq h (N + 1)
    exact absurd (hΦ.card_terms_le x S fun Y hY => hS hY) (by omega)
  refine ⟨X.biUnion fun x => (hfin x).toFinset.biUnion id, fun Y hY hYU => ?_⟩
  by_contra h0
  obtain ⟨x, hxY, hxX⟩ := Finset.not_disjoint_iff.1 hY
  exact hYU ((Finset.subset_biUnion_of_mem id ((hfin x).mem_toFinset.2 ⟨hxY, h0⟩)).trans
    (Finset.subset_biUnion_of_mem (fun x => (hfin x).toFinset.biUnion id) hxX))

/-- The commutator of a local element with the Hamiltonian of a large volume is local and does not
depend on the volume. -/
theorem exists_commutator_eq (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N) {X : Finset V}
    {a : A} (ha : a ∈ localRange ι X) : ∃ (Y : Finset V) (b : A), b ∈ localRange ι Y ∧
      ∀ᶠ Λ in atTop, commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) a = b := by
  obtain ⟨U, hU⟩ := hΦ.exists_range X
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨c, hc⟩ := hι.exists_commutator_volumeHamiltonian_eq Φ X U hU a
  refine ⟨U ∪ X, c, ?_, (eventually_ge_atTop U).mono fun Λ hΛ => hc Λ hΛ⟩
  rw [← hc U subset_rfl]
  have h1 := hι.monotone_localRange (Finset.subset_union_left (s₁ := U) (s₂ := X))
    (apply_mem_localRange U (volumeHamiltonian Φ U))
  have h2 := hι.monotone_localRange (Finset.subset_union_right (s₁ := U) (s₂ := X))
    (apply_mem_localRange X a)
  exact sub_mem (mul_mem h1 h2) (mul_mem h2 h1)

/-- The iterated commutators of a local element with the Hamiltonians of large volumes. -/
theorem exists_iterates (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N) {X : Finset V}
    {a : A} (ha : a ∈ localRange ι X) : ∃ c : ℕ → A, c 0 = a ∧ ∀ n, (∃ Y, c n ∈ localRange ι Y) ∧
      ∀ᶠ Λ in atTop, commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) (c n) = c (n + 1) := by
  choose! Y f hf hf' using fun (X : Finset V) (a : A) (ha : a ∈ localRange ι X) =>
    exists_commutator_eq hι hΦ ha
  let p : ℕ → Finset V × A := fun n => (fun q => (Y q.1 q.2, f q.1 q.2))^[n] (X, a)
  have hp : ∀ n, p (n + 1) = (Y (p n).1 (p n).2, f (p n).1 (p n).2) := fun n =>
    Function.iterate_succ_apply' _ n _
  have hmem : ∀ n, (p n).2 ∈ localRange ι (p n).1 := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => rw [hp]; exact hf _ _ ih
  exact ⟨fun n => (p n).2, rfl, fun n => ⟨⟨_, hmem n⟩, by simpa only [hp] using hf' _ _ (hmem n)⟩⟩

/-- The iterated commutators with the Hamiltonian of a large volume. -/
theorem eventually_pow_eq {a : A} {c : ℕ → A} (h0 : c 0 = a) (hc : ∀ n, ∀ᶠ Λ in atTop,
    commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) (c n) = c (n + 1)) (n : ℕ) :
    ∀ᶠ Λ in atTop, (commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) ^ n) a = c n := by
  induction n with
  | zero => exact .of_forall fun Λ => by rw [pow_zero, one_apply_eq_self, h0]
  | succ n ih =>
    filter_upwards [ih, hc n] with Λ h1 h2
    rw [pow_succ', mul_apply_eq_comp, h1, h2]

/-- **The series of the evolution.** For short times the evolutions of a local element converge to
the exponential series of its iterated commutators. -/
theorem tendsto_heisenberg (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N) {M : ℝ}
    (hM : ∀ X, ‖Φ X‖ ≤ M) {X : Finset V} {a : A} (ha : a ∈ localRange ι X) {c : ℕ → A}
    (h0 : c 0 = a) (hc : ∀ n, ∀ᶠ Λ in atTop,
      commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) (c n) = c (n + 1)) {t : ℝ}
    (ht : |t| * (4 * M * N * (N + 1)) < 1) :
    Summable (fun n : ℕ => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • c n) ∧
      Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop
        (𝓝 (∑' n : ℕ, ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • c n)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  have hpow := norm_commutatorMap_pow_le hι hΦ hM (ha := ha)
  have hK0 : 0 ≤ 4 * M * N * (N + 1 : ℝ) := by positivity
  generalize 4 * M * N * (N + 1 : ℝ) = K at ht hpow hK0
  have hsum : Summable fun n : ℕ => 2 ^ X.card * ‖a‖ * (|t| * K) ^ n :=
    (summable_geometric_of_lt_one (by positivity) ht).mul_left _
  have hbound : ∀ (Λ : Finset V) (n : ℕ), ‖((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) •
      (commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) ^ n) a‖ ≤
        2 ^ X.card * ‖a‖ * (|t| * K) ^ n := fun Λ n => by
    have hn : (0 : ℝ) < n ! := by positivity
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (n ! : ℝ)⁻¹ * |t| ^ n * (2 ^ X.card * n ! * K ^ n * ‖a‖) :=
          mul_le_mul_of_nonneg_left (hpow Λ n) (by positivity)
      _ = 2 ^ X.card * ‖a‖ * (|t| * K) ^ n := by
          rw [mul_pow]
          field_simp
  have hlim := fun n => tendsto_const_nhds.congr' ((eventually_pow_eq h0 hc n).mono
    fun Λ h => congrArg (fun b => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • b) h.symm)
  refine ⟨.of_norm_bounded hsum fun n => ?_, ?_⟩
  · exact le_of_tendsto (hlim n).norm (.of_forall fun Λ => hbound Λ n)
  · simp only [← (hasSum_heisenberg _ t a).tsum_eq]
    exact tendsto_tsum_of_dominated_convergence hsum hlim (.of_forall fun Λ => hbound Λ)

/-- The sum of an exponential series near `0` is analytic there, with the term of degree one as
derivative. -/
theorem analyticAt_of_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    {c : ℕ → E} (h : ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • c n) (f t)) :
    AnalyticAt ℝ f 0 ∧ HasDerivAt f (Complex.I • c 1) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ E := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (((n ! : ℂ)⁻¹ * Complex.I ^ n) • c n)
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.2 <| h.mono fun t ht => by
    rw [zero_add]
    refine ht.congr_fun fun n => ?_
    simp only [p, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
      Pi.one_apply, Finset.prod_const_one, one_smul, ← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf
  exact ⟨hp.analyticAt, by simpa [p] using hp.hasDerivAt⟩

/-- Evolutions that converge on local elements converge on all elements. -/
theorem exists_tendsto_heisenberg (hι : IsQuasiLocalAlgebra d ι) (hsa : ∀ X, IsSelfAdjoint (Φ X))
    {t : ℝ} (h : ∀ X, ∀ a ∈ localRange ι X, ∃ b,
      Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop (𝓝 b)) (a : A) :
    ∃ b, Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop (𝓝 b) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨x, hx, hax⟩ := hι.dense_localRange.exists_dist_lt a (show 0 < ε / 3 by positivity)
  obtain ⟨X, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := h X x hx
  obtain ⟨Λ₀, h0⟩ := Metric.cauchySeq_iff.1 hb.cauchySeq (ε / 3) (by positivity)
  have hd : ∀ Λ, dist (heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a)
      (heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t x) < ε / 3 := fun Λ => by
    refine lt_of_le_of_lt ?_ hax
    rw [dist_eq_norm, dist_eq_norm]
    refine le_trans (le_of_eq ?_)
      (norm_heisenberg_le (hι.isSelfAdjoint_apply_volumeHamiltonian hsa Λ) t (a - x))
    simp only [heisenberg, mul_sub, sub_mul]
  refine ⟨Λ₀, fun m hm n hn => ?_⟩
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (hd m) (h0 m hm n hn))
        ((dist_comm _ _).trans_lt (hd n))
    _ = ε := by ring

/-- A property of short times that is kept under addition holds at all times. -/
theorem forall_of_short {p : ℝ → Prop} {r : ℝ} (hr : 0 < r) (h : ∀ t, |t| < r → p t)
    (hadd : ∀ s t, p s → p t → p (s + t)) (t : ℝ) : p t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / r)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hs : |t / n| < r := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm]
    exact (div_lt_iff₀ hr).1 hn
  have hk : ∀ k : ℕ, p (k * (t / n)) := fun k => by
    induction k with
    | zero => exact h _ (by simpa using hr)
    | succ k ih => simpa only [Nat.cast_succ, add_mul, one_mul] using hadd _ _ ih (h _ hs)
  simpa only [mul_div_cancel₀ t hn0.ne'] using hk n

/-- The evolutions converge at all times if they do for short times. -/
theorem exists_forall_tendsto_heisenberg (hι : IsQuasiLocalAlgebra d ι)
    (hsa : ∀ X, IsSelfAdjoint (Φ X)) {r : ℝ} (hr : 0 < r) (h : ∀ t : ℝ, |t| < r → ∀ a, ∃ b,
      Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop (𝓝 b)) (t : ℝ) (a : A) :
    ∃ b, Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop (𝓝 b) := by
  refine forall_of_short hr h (fun s t hs ht a => ?_) t a
  obtain ⟨b, hb⟩ := ht a
  obtain ⟨c, hc⟩ := hs b
  have h0 := squeeze_zero_norm (fun Λ => norm_heisenberg_le
    (hι.isSelfAdjoint_apply_volumeHamiltonian hsa Λ) s _) (tendsto_iff_norm_sub_tendsto_zero.1 hb)
  refine ⟨c, (zero_add c ▸ h0.add hc).congr fun Λ => ?_⟩
  rw [heisenberg_add_time]
  simp only [heisenberg, mul_sub, sub_mul, sub_add_cancel]

/-- Limits of the evolutions that are continuous in time form the dynamics. -/
theorem exists_isDynamics_of_tendsto (hι : IsQuasiLocalAlgebra d ι) (hsa : ∀ X, IsSelfAdjoint (Φ X))
    {L : ℝ → A → A} (h : ∀ t a,
      Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop (𝓝 (L t a)))
    (hL : ∀ X, ∀ a ∈ localRange ι X, ContinuousAt (fun t => L t a) 0) :
    ∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ ∧ ∀ t a, τ t a = L t a := by
  have hH := hι.isSelfAdjoint_apply_volumeHamiltonian hsa
  have hzero : ∀ a, L 0 a = a := fun a => tendsto_nhds_unique (h 0 a) (by simp)
  have hsub : ∀ t a b, L t (a - b) = L t a - L t b := fun t a b => tendsto_nhds_unique (h t _)
    (((h t a).sub (h t b)).congr fun Λ => by simp only [heisenberg, mul_sub, sub_mul])
  have hnorm : ∀ t a, ‖L t a‖ ≤ ‖a‖ := fun t a =>
    le_of_tendsto (h t a).norm (.of_forall fun Λ => norm_heisenberg_le (hH Λ) t a)
  have hgroup : ∀ s t a, L (s + t) a = L s (L t a) := fun s t a => by
    have h0 := squeeze_zero_norm (fun Λ => norm_heisenberg_le (hH Λ) s _)
      (tendsto_iff_norm_sub_tendsto_zero.1 (h t a))
    refine tendsto_nhds_unique (h (s + t) a) ((zero_add (L s (L t a)) ▸ h0.add (h s _)).congr
      fun Λ => ?_)
    rw [heisenberg_add_time]
    simp only [heisenberg, mul_sub, sub_mul, sub_add_cancel]
  have hinv : ∀ t a, L (-t) (L t a) = a := fun t a => by rw [← hgroup, neg_add_cancel, hzero]
  let τ : ℝ → (A ≃⋆ₐ[ℂ] A) := fun t =>
    { toFun := L t
      invFun := L (-t)
      left_inv := hinv t
      right_inv := fun a => by simpa using hinv (-t) a
      map_mul' := fun a b => tendsto_nhds_unique (h t _) (((h t a).mul (h t b)).congr fun Λ =>
        (heisenberg_mul_mul (hH Λ) t a b).symm)
      map_add' := fun a b => tendsto_nhds_unique (h t _) (((h t a).add (h t b)).congr fun Λ => by
        simp only [heisenberg, mul_add, add_mul])
      map_star' := fun a => tendsto_nhds_unique (h t _) ((h t a).star.congr fun Λ => by
        simp only [heisenberg_eq_conj (hH Λ), star_mul, star_star, mul_assoc])
      map_smul' := fun c a => tendsto_nhds_unique (h t _) (((h t a).const_smul c).congr fun Λ => by
        simp only [heisenberg, mul_smul_comm, smul_mul_assoc]) }
  refine ⟨τ, ⟨hι, hsa, hgroup, fun a => continuous_of_uniform_approx_of_continuous fun u hu => ?_,
    fun t X a => h t (ι X a)⟩, fun t a => rfl⟩
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨x, hx, hax⟩ := hι.dense_localRange.exists_dist_lt a hε
  obtain ⟨X, hx⟩ := Set.mem_iUnion.1 hx
  refine ⟨fun t => L t x, continuous_iff_continuousAt.2 fun t₀ => ?_, fun t => hεu ?_⟩
  · have h1 : Tendsto (fun t => L (t - t₀) x) (𝓝 t₀) (𝓝 x) := by
      have h2 := (hL X x hx).tendsto
      rw [hzero] at h2
      exact h2.comp (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 h1))
    refine le_trans (le_of_eq ?_) (hnorm t₀ _)
    rw [hsub, ← hgroup, add_sub_cancel]
  · rw [dist_eq_norm] at hax ⊢
    exact (hsub t a x ▸ hnorm t (a - x)).trans_lt hax

/-- For short times, the same for all local elements, the evolutions of a local element converge to
the exponential series of its iterated commutators. -/
theorem exists_radius (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N) {M : ℝ}
    (hM : ∀ X, ‖Φ X‖ ≤ M) : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → ∀ X, ∀ a ∈ localRange ι X,
      ∀ c : ℕ → A, c 0 = a → (∀ n, ∀ᶠ Λ in atTop,
        commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) (c n) = c (n + 1)) →
      ∃ b, HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • c n) b ∧
        Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop (𝓝 b) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  have hK : 0 ≤ 4 * M * N * (N + 1 : ℝ) := by positivity
  refine ⟨(4 * M * N * (N + 1 : ℝ) + 1)⁻¹, by positivity, fun t ht X a ha c h0 hc => ?_⟩
  obtain ⟨h1, h2⟩ := tendsto_heisenberg hι hΦ hM ha h0 hc (t := t)
    ((mul_le_mul_of_nonneg_left (lt_add_one _).le (abs_nonneg t)).trans_lt
      ((lt_div_iff₀ (by positivity)).1 (by rwa [one_div])))
  exact ⟨_, h1.hasSum, h2⟩

/-- **The dynamics.** An interaction of short range with self-adjoint terms of bounded norm has
exactly one dynamics. -/
theorem existsUnique_isDynamics (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N)
    (hsa : ∀ X, IsSelfAdjoint (Φ X)) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) :
    ∃! τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ := by
  obtain ⟨r, hr, h⟩ := exists_radius hι hΦ hM
  choose L hL using exists_forall_tendsto_heisenberg hι hsa hr fun t ht a =>
    exists_tendsto_heisenberg hι hsa (fun X x hx => by
      obtain ⟨c, h0, hc⟩ := exists_iterates hι hΦ hx
      obtain ⟨b, -, hb⟩ := h t ht X x hx c h0 fun n => (hc n).2
      exact ⟨b, hb⟩) a
  obtain ⟨τ, hτ, -⟩ := exists_isDynamics_of_tendsto hι hsa hL fun X a ha => by
    obtain ⟨c, h0, hc⟩ := exists_iterates hι hΦ ha
    refine (analyticAt_of_hasSum (c := c) ?_).1.continuousAt
    filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
    obtain ⟨b, hb, hb'⟩ := h t (by simpa using ht) X a ha c h0 fun n => (hc n).2
    rwa [tendsto_nhds_unique (hL t a) hb']
  exact ⟨τ, hτ, fun σ hσ => funext fun t => StarAlgEquiv.ext fun a => tendsto_nhds_unique
    (Checks.Quantum.tendsto_evolution hσ t a) (Checks.Quantum.tendsto_evolution hτ t a)⟩

variable {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (hΦ : IsShortRange Φ N) {M : ℝ}
  (hM : ∀ X, ‖Φ X‖ ≤ M)
include hτ hΦ hM

/-- For short times, the same for all local elements, the orbit of a local element is the
exponential series of its iterated commutators. -/
theorem exists_forall_hasSum : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → ∀ X, ∀ a ∈ localRange ι X,
    ∀ c : ℕ → A, c 0 = a → (∀ n, ∀ᶠ Λ in atTop,
      commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) (c n) = c (n + 1)) →
    HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • c n) (τ t a) := by
  obtain ⟨r, hr, h⟩ := exists_radius hτ.isQuasiLocalAlgebra hΦ hM
  refine ⟨r, hr, fun t ht X a ha c h0 hc => ?_⟩
  obtain ⟨b, hb, hb'⟩ := h t ht X a ha c h0 hc
  rwa [tendsto_nhds_unique (Checks.Quantum.tendsto_evolution hτ t a) hb']

/-- **The orbits of local elements.** They are analytic, and the derivative at time `0` is `i` times
the limit of the commutators with the Hamiltonians. -/
theorem analyticOnNhd_dynamics {X : Finset V} {a : VolumeOp d X} {b : A}
    (hb : Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 b)) :
    AnalyticOnNhd ℝ (fun t => τ t (ι X a)) Set.univ ∧
      HasDerivAt (fun t => τ t (ι X a)) (Complex.I • b) 0 := by
  obtain ⟨r, hr, h⟩ := exists_forall_hasSum hτ hΦ hM
  obtain ⟨c, h0, hc⟩ := exists_iterates hτ.isQuasiLocalAlgebra hΦ (apply_mem_localRange X a)
  obtain ⟨h1, h2⟩ := analyticAt_of_hasSum (f := fun t => τ t (ι X a)) (c := c) <| by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
    exact h t (by simpa using ht) X _ (apply_mem_localRange X a) c h0 fun n => (hc n).2
  have hcb : c 1 = b := tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((hc 0).2.mono fun Λ hΛ => by rw [← hΛ, h0, commutatorMap_apply])) hb
  refine ⟨fun t _ => ?_, hcb ▸ h2⟩
  have h3 : AnalyticAt ℝ (fun s => τ (s - t) (ι X a)) t :=
    AnalyticAt.fun_comp_of_eq h1 (analyticAt_id.sub analyticAt_const) (sub_self t)
  refine ((((τ t : A →+ A).toRealLinearMap (StarAlgEquiv.isometry (τ t)).continuous).analyticAt
    _).comp h3).congr (.of_forall fun s => ?_)
  show τ t (τ (s - t) (ι X a)) = τ s (ι X a)
  rw [← hτ.apply_add, add_sub_cancel]

end ComparisonTheorems.BulkGap
