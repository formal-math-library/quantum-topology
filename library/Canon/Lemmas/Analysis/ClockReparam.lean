/-
Changes of parameter which follow a prescribed clock.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Reparametrisations following a prescribed clock

Let an arc be parametrised by `σ ∈ [s, s₁]`, and let `f` be a clock on it: a smooth function
with positive derivative.  A second clock `θ` prescribes, for each time `τ`, the reading
`θ τ` that the point visited at time `τ` should have.  This file constructs the change of
parameter `A` with `f (A τ) = θ τ`, which moreover is the identity before the arc is reached, so
that it can be glued to the old parametrisation.  The clock `θ` is allowed to stall: it is only
monotone, and `A` is regular wherever `θ` is.

## Main results

* `SmoothReparam.exists_inverse_of_eq_id`: a smooth function with positive derivative which is
  the identity near `±∞` has a smooth inverse with positive derivative.
* `SmoothReparam.exists_clock_reparam_left`: the change of parameter following a clock from some
  time on, the identity near the left end.
* `SmoothReparam.exists_clock_reparam_right`: its mirror image, following the clock up to some
  time and the identity near the right end.
-/

open Set Filter
open scoped ContDiff Topology

namespace SmoothReparam

/-- A smooth function with positive derivative which is the identity on `(-∞, c]` and on
`[d, ∞)` has a smooth two-sided inverse with positive derivative. -/
theorem exists_inverse_of_eq_id {φ : ℝ → ℝ} {c d : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ x, 0 < deriv φ x) (hc : ∀ x, x ≤ c → φ x = x) (hd : ∀ x, d ≤ x → φ x = x) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, 0 < deriv ψ y) ∧ (∀ x, ψ (φ x) = x) ∧
      ∀ y, φ (ψ y) = y := by
  have htop : Tendsto φ atTop atTop :=
    tendsto_atTop_of_eq_affine (α := 1) (β := 0) one_pos fun x hx => by rw [hd x hx]; ring
  have hbot : Tendsto φ atBot atBot :=
    tendsto_atBot_of_eq_affine (α := 1) (β := 0) one_pos fun x hx => by rw [hc x hx]; ring
  have hsurj : Function.Surjective φ := hφ.continuous.surjective htop hbot
  refine ⟨Function.invFun φ, ?_, fun y => ?_, MonotoneInterpolation.invFun_apply hpos,
    fun y => MonotoneInterpolation.apply_invFun (hsurj y)⟩
  · rw [contDiff_iff_contDiffAt]
    exact fun y => MonotoneInterpolation.contDiffAt_invFun hφ hpos (hsurj y)
  · exact MonotoneInterpolation.deriv_invFun_pos hφ hpos (hsurj y)

/-- **Following a prescribed clock, left end.**  Let `f` be smooth with positive derivative on
`[s, s₁]` and let `θ` be a smooth monotone function whose values from `τ₀ > s` on lie in
`(f s, f s₁]`, with positive derivative on `[τ₀, τ₁]`.  Then there is a smooth monotone `A`
which is the identity up to some `s' > s`, which from `τ₀` on takes values in `[s, s₁]` with
`f (A τ) = θ τ`, and whose derivative is positive up to `τ₁` and wherever that of `θ` is. -/
theorem exists_clock_reparam_left {f θ : ℝ → ℝ} {s s₁ τ₀ τ₁ : ℝ} (hf : ContDiff ℝ ∞ f)
    (hθ : ContDiff ℝ ∞ θ) (hss₁ : s < s₁) (hsτ : s < τ₀) (hτ : τ₀ < τ₁)
    (hfd : ∀ σ ∈ Icc s s₁, 0 < deriv f σ) (hθmono : Monotone θ)
    (hθmem : ∀ τ, τ₀ ≤ τ → θ τ ∈ Ioc (f s) (f s₁))
    (hθd : ∀ τ ∈ Icc τ₀ τ₁, 0 < deriv θ τ) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ Monotone A ∧
      (∃ s', s < s' ∧ s' < τ₀ ∧ ∀ τ, τ ≤ s' → A τ = τ) ∧
      (∀ τ, τ₀ ≤ τ → A τ ∈ Icc s s₁ ∧ f (A τ) = θ τ) ∧
      (∀ τ, τ ≤ τ₁ → 0 < deriv A τ) ∧
      ∀ τ, τ₀ ≤ τ → 0 < deriv θ τ → 0 < deriv A τ := by
  -- a global increasing diffeomorphism `φ` equal to `f` on `[s, s₁]`, and its inverse `ψ`
  obtain ⟨φ, hφ, hφd, hφf, c', d', -, -, hφc, hφd'⟩ :=
    exists_contDiff_eq_on_Icc (c := min s (f s) - 1) (d := max s₁ (f s₁) + 1) hf hfd
      (by linarith [min_le_left s (f s)]) hss₁.le (by linarith [le_max_left s₁ (f s₁)])
      (by linarith [min_le_right s (f s)]) (by linarith [le_max_right s₁ (f s₁)])
  obtain ⟨ψ, hψ, hψd, hψφ, hφψ⟩ := exists_inverse_of_eq_id hφ hφd hφc hφd'
  have hψmono : StrictMono ψ := strictMono_of_deriv_pos hψd
  -- the clock `θ` read through `ψ`
  have hB : ContDiff ℝ ∞ fun τ => ψ (θ τ) := hψ.comp hθ
  have hBmono : Monotone fun τ => ψ (θ τ) := hψmono.monotone.comp hθmono
  have hBpos : ∀ τ, 0 < deriv θ τ → 0 < deriv (fun τ => ψ (θ τ)) τ := fun τ h => by
    have h1 : HasDerivAt ψ (deriv ψ (θ τ)) (θ τ) :=
      (hψ.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt θ (deriv θ τ) τ :=
      (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun τ => ψ (θ τ)) (deriv ψ (θ τ) * deriv θ τ) τ := h1.comp τ h2
    rw [h3.deriv]
    exact mul_pos (hψd _) h
  have hBmem : ∀ τ, τ₀ ≤ τ → ψ (θ τ) ∈ Ioc s s₁ := fun τ h => by
    have h1 := hθmem τ h
    rw [← hφf s ⟨le_rfl, hss₁.le⟩, ← hφf s₁ ⟨hss₁.le, le_rfl⟩] at h1
    constructor
    · have h2 := hψmono h1.1
      rwa [hψφ] at h2
    · have h2 := hψmono.monotone h1.2
      rwa [hψφ] at h2
  -- the identity up to `s'`, joined to the clock on `[τ₀, τ₁]`
  obtain ⟨σ, hσ, hσd, hσB, c'', d'', hc'', -, hσc, -⟩ :=
    exists_contDiff_eq_on_Icc (c := s) (d := max τ₁ (ψ (θ τ₁)) + 1) hB
      (fun τ hτ' => hBpos τ (hθd τ hτ')) hsτ hτ.le (by linarith [le_max_left τ₁ (ψ (θ τ₁))])
      (hBmem τ₀ le_rfl).1 (by linarith [le_max_right τ₁ (ψ (θ τ₁))])
  set A : ℝ → ℝ := fun τ => if τ ≤ (τ₀ + τ₁) / 2 then σ τ else ψ (θ τ) with hA
  have hAσ : ∀ τ, τ ≤ τ₁ → A τ = σ τ := fun τ h => by
    simp only [hA]
    split_ifs with h'
    · rfl
    · exact (hσB τ ⟨by linarith [not_le.1 h'], h⟩).symm
  have hAB : ∀ τ, τ₀ ≤ τ → A τ = ψ (θ τ) := fun τ h => by
    simp only [hA]
    split_ifs with h'
    · exact hσB τ ⟨h, by linarith⟩
    · rfl
  have hevσ : ∀ τ, τ < τ₁ → A =ᶠ[𝓝 τ] σ := fun τ h => by
    filter_upwards [gt_mem_nhds h] with x hx using hAσ x hx.le
  have hevB : ∀ τ, τ₀ < τ → A =ᶠ[𝓝 τ] fun τ => ψ (θ τ) := fun τ h => by
    filter_upwards [lt_mem_nhds h] with x hx using hAB x hx.le
  have hAsmooth : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    rcases lt_or_ge τ τ₁ with h | h
    · exact hσ.contDiffAt.congr_of_eventuallyEq (hevσ τ h)
    · exact hB.contDiffAt.congr_of_eventuallyEq (hevB τ (by linarith))
  have hAdσ : ∀ τ, τ < τ₁ → 0 < deriv A τ := fun τ h => by
    rw [(hevσ τ h).deriv_eq]
    exact hσd τ
  have hAdB : ∀ τ, τ₀ < τ → deriv A τ = deriv (fun τ => ψ (θ τ)) τ := fun τ h =>
    (hevB τ h).deriv_eq
  refine ⟨A, hAsmooth, ?_, ⟨min c'' ((s + τ₀) / 2), lt_min hc'' (by linarith),
    (min_le_right _ _).trans_lt (by linarith), fun τ h => ?_⟩, fun τ h => ?_, fun τ h => ?_,
    fun τ h hpos => ?_⟩
  · refine monotone_of_deriv_nonneg (hAsmooth.differentiable (by simp)) fun τ => ?_
    rcases lt_or_ge τ τ₁ with h | h
    · exact (hAdσ τ h).le
    · rw [hAdB τ (by linarith)]
      exact hBmono.deriv_nonneg
  · rw [hAσ τ (by linarith [min_le_right c'' ((s + τ₀) / 2)]),
      hσc τ (h.trans (min_le_left _ _))]
  · rw [hAB τ h]
    have h1 := hBmem τ h
    exact ⟨⟨h1.1.le, h1.2⟩, by rw [← hφf _ ⟨h1.1.le, h1.2⟩, hφψ]⟩
  · rcases h.lt_or_eq with h | rfl
    · exact hAdσ τ h
    · rw [hAdB _ hτ]
      exact hBpos _ (hθd _ ⟨hτ.le, le_rfl⟩)
  · rcases h.lt_or_eq with h | rfl
    · rw [hAdB τ h]
      exact hBpos τ hpos
    · exact hAdσ _ hτ

/-- **Following a prescribed clock, right end.**  The mirror image of
`exists_clock_reparam_left`: `f` has positive derivative on `[t₁, t]`, the values of the monotone
`θ` up to `τ₁ < t` lie in `[f t₁, f t)`, and `A` is the identity from some `t' < t` on. -/
theorem exists_clock_reparam_right {f θ : ℝ → ℝ} {t₁ t τ₀ τ₁ : ℝ} (hf : ContDiff ℝ ∞ f)
    (hθ : ContDiff ℝ ∞ θ) (ht : t₁ < t) (hτ : τ₀ < τ₁) (hτt : τ₁ < t)
    (hfd : ∀ σ ∈ Icc t₁ t, 0 < deriv f σ) (hθmono : Monotone θ)
    (hθmem : ∀ τ, τ ≤ τ₁ → θ τ ∈ Ico (f t₁) (f t))
    (hθd : ∀ τ ∈ Icc τ₀ τ₁, 0 < deriv θ τ) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ Monotone A ∧
      (∃ t', τ₁ < t' ∧ t' < t ∧ ∀ τ, t' ≤ τ → A τ = τ) ∧
      (∀ τ, τ ≤ τ₁ → A τ ∈ Icc t₁ t ∧ f (A τ) = θ τ) ∧
      (∀ τ, τ₀ ≤ τ → 0 < deriv A τ) ∧
      ∀ τ, τ ≤ τ₁ → 0 < deriv θ τ → 0 < deriv A τ := by
  have hfdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hθdiff : Differentiable ℝ θ := hθ.differentiable (by simp)
  obtain ⟨B, hB, hBmono, ⟨s', hs', hs'τ, hBid⟩, hBmem, hBd, hBd'⟩ :=
    exists_clock_reparam_left (f := fun x => -f (-x)) (θ := fun x => -θ (-x)) (s := -t)
      (s₁ := -t₁) (τ₀ := -τ₁) (τ₁ := -τ₀) (hf.comp contDiff_neg).neg (hθ.comp contDiff_neg).neg
      (by linarith) (by linarith) (by linarith)
      (fun σ hσ => by
        rw [deriv_neg_comp_neg hfdiff]
        exact hfd (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩)
      (fun x y hxy => neg_le_neg (hθmono (neg_le_neg hxy)))
      (fun τ hτ' => by
        have h := hθmem (-τ) (by linarith)
        simp only [neg_neg]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩)
      (fun τ hτ' => by
        rw [deriv_neg_comp_neg hθdiff]
        exact hθd (-τ) ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩)
  have hBdiff : Differentiable ℝ B := hB.differentiable (by simp)
  refine ⟨fun τ => -B (-τ), (hB.comp contDiff_neg).neg,
    fun x y hxy => neg_le_neg (hBmono (neg_le_neg hxy)),
    ⟨-s', by linarith, by linarith, fun τ h => ?_⟩, fun τ h => ?_, fun τ h => ?_,
    fun τ h hpos => ?_⟩
  · beta_reduce
    rw [hBid (-τ) (by linarith), neg_neg]
  · obtain ⟨h1, h2⟩ := hBmem (-τ) (by linarith)
    beta_reduce at h2 ⊢
    rw [neg_neg] at h2
    exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, neg_injective h2⟩
  · rw [deriv_neg_comp_neg hBdiff]
    exact hBd (-τ) (by linarith)
  · rw [deriv_neg_comp_neg hBdiff]
    refine hBd' (-τ) (by linarith) ?_
    rw [deriv_neg_comp_neg hθdiff, neg_neg]
    exact hpos

end SmoothReparam
