/-
Bounds on the order of a pole, and iterated derivatives of applied operators.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bounded poles and iterated derivatives

A map has a pole of order at most `N` at `p` when, near `p`, it is `(t - p)⁻ᴺ` times an analytic
map.  A principal part that has a pole of order at most `N` has no terms of higher order.  The
derivatives of `h ↦ f (x + h) (D h)` are combinations of derivatives of `f` with coefficients that
do not depend on `f` and `x`.

## Main definitions

* `HasPoleAtMost`: the bound on the order of a pole.

## Main results

* `principalPart_eq_zero`: no terms above the bound.
* `exists_iteratedDeriv_clm_apply`: the derivatives of an applied operator.
-/

noncomputable section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Near `p`, the point excepted, `f` is `(t - p)⁻ᴺ` times an analytic map. -/
def HasPoleAtMost (N : ℕ) (f : ℂ → E) (p : ℂ) : Prop :=
  ∃ H : ℂ → E, AnalyticAt ℂ H p ∧ f =ᶠ[𝓝[≠] p] fun t => ((t - p) ^ N)⁻¹ • H t

namespace HasPoleAtMost

variable {f f' : ℂ → E} {p : ℂ} {M N : ℕ}

theorem congr (h : HasPoleAtMost N f p) (hff' : f =ᶠ[𝓝[≠] p] f') : HasPoleAtMost N f' p :=
  let ⟨H, hH, he⟩ := h
  ⟨H, hH, hff'.symm.trans he⟩

theorem of_analyticAt (h : AnalyticAt ℂ f p) : HasPoleAtMost 0 f p :=
  ⟨f, h, by simp⟩

theorem mono (h : HasPoleAtMost M f p) (hMN : M ≤ N) : HasPoleAtMost N f p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  obtain ⟨H, hH, he⟩ := h
  refine ⟨fun t => (t - p) ^ k • H t, ((analyticAt_id.sub analyticAt_const).pow k).smul hH, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with t ht htp
  have : t - p ≠ 0 := sub_ne_zero.2 htp
  rw [ht, smul_smul, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ this), mul_one]

theorem zero : HasPoleAtMost N (0 : ℂ → E) p :=
  ⟨0, analyticAt_const, Eventually.of_forall fun t => by simp⟩

theorem add (h : HasPoleAtMost N f p) (h' : HasPoleAtMost N f' p) :
    HasPoleAtMost N (f + f') p := by
  obtain ⟨H, hH, he⟩ := h
  obtain ⟨H', hH', he'⟩ := h'
  exact ⟨H + H', hH.add hH', (he.add he').trans (Eventually.of_forall fun t => by simp)⟩

theorem const_smul (h : HasPoleAtMost N f p) (a : ℂ) : HasPoleAtMost N (a • f) p := by
  obtain ⟨H, hH, he⟩ := h
  exact ⟨fun t => a • H t, hH.const_smul, he.mono fun t ht => by simp [ht, smul_comm a]⟩

theorem smul {τ : ℂ → ℂ} (h : HasPoleAtMost M τ p) (h' : HasPoleAtMost N f p) :
    HasPoleAtMost (M + N) (fun t => τ t • f t) p := by
  obtain ⟨H, hH, he⟩ := h
  obtain ⟨H', hH', he'⟩ := h'
  refine ⟨fun t => H t • H' t, hH.smul hH', ?_⟩
  filter_upwards [he, he'] with t ht ht'
  rw [ht, ht', smul_eq_mul, smul_smul, smul_smul, pow_add, mul_inv]
  congr 1
  ring

theorem sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → E}
    (h : ∀ i ∈ s, HasPoleAtMost N (g i) p) : HasPoleAtMost N (∑ i ∈ s, g i) p :=
  Finset.sum_induction g (fun u => HasPoleAtMost N u p) (fun _ _ => add) zero h

theorem continuousLinearMap_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Λ : E →L[ℂ] F) (h : HasPoleAtMost N f p) : HasPoleAtMost N (fun t => Λ (f t)) p := by
  obtain ⟨H, hH, he⟩ := h
  exact ⟨fun t => Λ (H t), (Λ.analyticAt _).comp hH, he.mono fun t ht => by simp [ht]⟩

theorem meromorphicAt (h : HasPoleAtMost N f p) : MeromorphicAt f p := by
  obtain ⟨H, hH, he⟩ := h
  exact MeromorphicAt.congr
    ((((MeromorphicAt.id p).sub (MeromorphicAt.const p p)).pow N).inv.smul hH.meromorphicAt)
    he.symm

end HasPoleAtMost

/-- A meromorphic map has a pole of bounded order. -/
theorem MeromorphicAt.exists_hasPoleAtMost {f : ℂ → E} {p : ℂ} (h : MeromorphicAt f p) :
    ∃ N, HasPoleAtMost N f p := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, _, hN, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.2 ht))]

/-- A principal part that has a pole of order at most `N` has no coefficient of higher order. -/
theorem principalPart_eq_zero {p : ℂ} {N : ℕ} :
    ∀ {M : ℕ} {a : ℕ → E}, HasPoleAtMost N
      (fun t => ∑ i ∈ Finset.range M, ((t - p) ^ (i + 1))⁻¹ • a i) p →
      ∀ i, N ≤ i → i < M → a i = 0
  | 0, _, _, i, _, hi => absurd hi (by omega)
  | n + 1, a, h, i, hNi, hi => by
    rcases lt_or_ge n N with hn | hn
    · omega
    have htop : a n = 0 := by
      obtain ⟨H, hH, he⟩ := h
      set Z : ℂ → E := fun t => (∑ j ∈ Finset.range (n + 1), (t - p) ^ (n - j) • a j) -
        (t - p) ^ (n + 1 - N) • H t with hZ
      have hZan : AnalyticAt ℂ Z p :=
        (Finset.analyticAt_fun_sum _ fun j _ =>
          ((analyticAt_id.sub analyticAt_const).pow _).smul analyticAt_const).sub
          (((analyticAt_id.sub analyticAt_const).pow _).smul hH)
      have hzero : Z p = 0 := by
        refine tendsto_nhds_unique (l := 𝓝[≠] p)
          (hZan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [he, self_mem_nhdsWithin] with t ht htp
        have hne : t - p ≠ 0 := sub_ne_zero.2 htp
        have := congrArg (fun v => (t - p) ^ (n + 1) • v) ht
        simp only [Finset.smul_sum, smul_smul] at this
        rw [hZ, eq_comm, sub_eq_zero]
        convert this using 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [← pow_sub₀ _ hne (by omega)]
          congr 2
          omega
        · rw [← pow_sub₀ _ hne (by omega)]
      rw [hZ] at hzero
      simp only [sub_self, zero_pow (show n + 1 - N ≠ 0 by omega), zero_smul, sub_zero] at hzero
      rwa [Finset.sum_eq_single n (fun j hj hjn => by
        rw [Finset.mem_range] at hj
        rw [zero_pow (by omega), zero_smul]) (by simp), Nat.sub_self, pow_zero, one_smul] at hzero
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with rfl | hin
    · exact htop
    refine principalPart_eq_zero (M := n) (h.congr ?_) i hNi hin
    exact Eventually.of_forall fun t => by simp [Finset.sum_range_succ, htop]

section Derivatives

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A continuous linear map commutes with iterated derivatives. -/
theorem iteratedDeriv_clm_apply_of_analyticAt (Λ : E →L[ℂ] F) :
    ∀ (n : ℕ) {f : ℂ → E} {x : ℂ}, AnalyticAt ℂ f x →
      iteratedDeriv n (fun z => Λ (f z)) x = Λ (iteratedDeriv n f x)
  | 0, _, _, _ => by simp
  | n + 1, f, x, hf => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have : deriv (fun z => Λ (f z)) =ᶠ[𝓝 x] fun z => Λ (deriv f z) :=
      hf.eventually_analyticAt.mono fun z hz =>
        (Λ.hasFDerivAt.comp_hasDerivAt z hz.differentiableAt.hasDerivAt).deriv
    rw [this.iteratedDeriv_eq n]
    exact iteratedDeriv_clm_apply_of_analyticAt Λ n hf.deriv

theorem AnalyticAt.iteratedDeriv' {f : ℂ → E} {x : ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) x := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ']; exact ih hf.deriv

omit [CompleteSpace E] in
/-- The derivatives of `h ↦ f (x + h) (D h)` are combinations of derivatives of `f` at `x + h₀`,
with coefficients that depend on neither `f` nor `x`. -/
theorem exists_iteratedDeriv_clm_apply (n : ℕ) {D : ℂ → E} {h₀ : ℂ} (hD : AnalyticAt ℂ D h₀)
    [CompleteSpace E] :
    ∃ d : ℕ → E, ∀ (f : ℂ → E →L[ℂ] F) (x : ℂ), AnalyticAt ℂ f (x + h₀) →
      iteratedDeriv n (fun h => f (x + h) (D h)) h₀ =
        ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f (x + h₀) (d k) := by
  induction n generalizing D with
  | zero => exact ⟨fun _ => D h₀, fun f x _ => by simp⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih hD
    obtain ⟨d', hd'⟩ := ih hD.deriv
    refine ⟨fun k => (if k = 0 then 0 else d (k - 1)) + if k ≤ n then d' k else 0,
      fun f x hf => ?_⟩
    have hshift : ∀ {u : ℂ → E →L[ℂ] F} {h : ℂ}, AnalyticAt ℂ u (x + h) →
        AnalyticAt ℂ (fun h => u (x + h)) h := fun hu =>
      hu.comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    have happ : ∀ {u : ℂ → E →L[ℂ] F} {v : ℂ → E}, AnalyticAt ℂ u (x + h₀) →
        AnalyticAt ℂ v h₀ → AnalyticAt ℂ (fun h => u (x + h) (v h)) h₀ := fun hu hv =>
      ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear _).comp₂ (hshift hu) hv
    have hev : deriv (fun h => f (x + h) (D h)) =ᶠ[𝓝 h₀]
        (fun h => deriv f (x + h) (D h)) + fun h => f (x + h) (deriv D h) := by
      have ht : Tendsto (fun h => x + h) (𝓝 h₀) (𝓝 (x + h₀)) := (continuous_const_add x).tendsto h₀
      filter_upwards [ht.eventually hf.eventually_analyticAt, hD.eventually_analyticAt] with h h1 h2
      have h3 : HasDerivAt (fun h => f (x + h)) (deriv f (x + h)) h :=
        HasDerivAt.comp_const_add x h h1.differentiableAt.hasDerivAt
      exact (h3.clm_apply h2.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_add (happ hf.deriv hD).contDiffAt (happ hf hD.deriv).contDiffAt,
      hd _ _ hf.deriv, hd' _ _ hf]
    simp only [map_add, Finset.sum_add_distrib, ← iteratedDeriv_succ']
    congr 1
    · rw [Finset.sum_range_succ' _ (n + 1)]
      simp
    · rw [Finset.sum_range_succ _ (n + 1), if_neg (by omega), map_zero, add_zero]
      exact Finset.sum_congr rfl fun k hk => by
        rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

omit [CompleteSpace F] in
/-- The derivatives at `0` of `h • Φ h`. -/
theorem iteratedDeriv_id_smul_zero (n : ℕ) {Φ : ℂ → E} {a : ℂ} (hΦ : AnalyticAt ℂ Φ a) :
    iteratedDeriv (n + 1) (fun h => h • Φ h) a =
      a • iteratedDeriv (n + 1) Φ a + ((n + 1 : ℕ) : ℂ) • iteratedDeriv n Φ a := by
  induction n generalizing Φ with
  | zero =>
    have h : HasDerivAt (fun h => h • Φ h) _ a :=
      (hasDerivAt_id a).smul hΦ.differentiableAt.hasDerivAt
    simp [iteratedDeriv_succ, h.deriv]
  | succ n ih =>
    have hev : deriv (fun h => h • Φ h) =ᶠ[𝓝 a] (fun h => h • deriv Φ h) + Φ := by
      filter_upwards [hΦ.eventually_analyticAt] with h hh
      have h' : HasDerivAt (fun h => h • Φ h) _ h :=
        (hasDerivAt_id h).smul hh.differentiableAt.hasDerivAt
      simp [h'.deriv]
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq (n + 1),
      iteratedDeriv_add (f := fun h => h • deriv Φ h)
        (analyticAt_id.smul hΦ.deriv).contDiffAt hΦ.contDiffAt, ih hΦ.deriv,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ', add_assoc,
      show ((n + 1 + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 from Nat.cast_succ _, add_smul, one_smul]

end Derivatives
