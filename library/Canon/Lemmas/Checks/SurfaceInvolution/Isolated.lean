/-
The fixed points of an orientation-preserving involution of a surface are isolated.
-/
import Canon.Lemmas.Checks.SurfaceInvolution.ArcPair
import Canon.Lemmas.Checks.SurfaceInvolution.Reflection
import Canon.Lemmas.Surface.PlaneCoveredCurves

/-!
# Fixed points of orientation-preserving involutions of the plane

An involution defined near a fixed point in the plane that preserves orientation there is the
identity near the point or has no other fixed point near it. No differentiability is asked.

Otherwise two different fixed points can be joined to a point that moves, by segments without
further fixed points. The two segments give a Jordan curve which the involution reflects, and such a
map reverses orientation.

## Main result

* `Checks.SurfaceInvolution.eventually_fixed_or_isolated`
-/

open Set Metric Filter Topology
open scoped ComplexConjugate unitInterval

noncomputable section

namespace Checks.SurfaceInvolution

/-- The first fixed point on a segment that starts at a point which moves. -/
theorem exists_first_fixed {f : ℂ → ℂ} {D : Set ℂ} (hD : Convex ℝ D) (hc : ContinuousOn f D)
    {y w : ℂ} (hy : y ∈ D) (hw : w ∈ D) (hfy : f y ≠ y) (hfw : f w = w) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ f (y + t * (w - y)) = y + t * (w - y) ∧
      ∀ s, 0 ≤ s → s ≤ t → f (y + s * (w - y)) = y + s * (w - y) → s = t := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t * (w - y) ∈ D := fun t ht => by
    have h := hD.add_smul_sub_mem hy hw ht
    rwa [Complex.real_smul] at h
  have hcont : ContinuousOn (fun t : ℝ => f (y + t * (w - y)) - (y + t * (w - y))) (Icc 0 1) :=
    (hc.comp (by fun_prop) hmem).sub (by fun_prop)
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩
      (fun t : ℝ => f (y + t * (w - y)) - (y + t * (w - y))) ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ⟨⟨ht0, ht1⟩, ht⟩, hmin⟩ := hT.exists_isLeast ⟨1, by simp, by simp [hfw]⟩
  rw [mem_preimage, mem_singleton_iff, sub_eq_zero] at ht
  refine ⟨t, lt_of_le_of_ne ht0 ?_, ht1, ht, fun s hs hst h => hst.antisymm (hmin ?_)⟩
  · rintro rfl
    simp at ht
    exact hfy ht
  · exact ⟨⟨hs, hst.trans ht1⟩, by simp [h]⟩

/-- Two fixed points in a convex set are joined, by way of a point which moves and does not lie on
the line through them, by a path without further fixed points. -/
theorem exists_path_between_fixed {f : ℂ → ℂ} {D : Set ℂ} (hD : Convex ℝ D)
    (hc : ContinuousOn f D) {x p y : ℂ} (hx : x ∈ D) (hp : p ∈ D) (hy : y ∈ D) (hfx : f x = x)
    (hfp : f p = p) (hfy : f y ≠ y) (hdet : ((p - y) * conj (x - y)).im ≠ 0) :
    ∃ (a b : ℂ) (α : Path a b), a ≠ b ∧ range α ⊆ D ∧ f a = a ∧ f b = b ∧
      ∀ t, f (α t) = α t → t = 0 ∨ t = 1 := by
  obtain ⟨t₁, h₁, h₁', hf₁, hm₁⟩ := exists_first_fixed hD hc hy hx hfy hfx
  obtain ⟨t₂, h₂, h₂', hf₂, hm₂⟩ := exists_first_fixed hD hc hy hp hfy hfp
  have hmem : ∀ {w : ℂ} {t : ℝ}, w ∈ D → 0 ≤ t → t ≤ 1 → y + t * (w - y) ∈ D := fun hw h0 h1 => by
    have h := hD.add_smul_sub_mem hy hw ⟨h0, h1⟩
    rwa [Complex.real_smul] at h
  -- the path runs along the two segments
  have hleft : ∀ t : ℝ, t ≤ 1 / 2 → y + ((max 0 (1 - 2 * t) * t₁ : ℝ) : ℂ) * (x - y) +
      ((max 0 (2 * t - 1) * t₂ : ℝ) : ℂ) * (p - y) =
        y + (((1 - 2 * t) * t₁ : ℝ) : ℂ) * (x - y) := fun t ht => by
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    simp
  have hright : ∀ t : ℝ, 1 / 2 ≤ t → y + ((max 0 (1 - 2 * t) * t₁ : ℝ) : ℂ) * (x - y) +
      ((max 0 (2 * t - 1) * t₂ : ℝ) : ℂ) * (p - y) =
        y + (((2 * t - 1) * t₂ : ℝ) : ℂ) * (p - y) := fun t ht => by
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    simp
  let α : Path (y + t₁ * (x - y)) (y + t₂ * (p - y)) :=
    { toFun := fun t => y + ((max 0 (1 - 2 * (t : ℝ)) * t₁ : ℝ) : ℂ) * (x - y) +
        ((max 0 (2 * (t : ℝ) - 1) * t₂ : ℝ) : ℂ) * (p - y)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        have h := hright 1 (by norm_num)
        norm_num at h ⊢ }
  refine ⟨_, _, α, fun h => hdet ?_, ?_, hf₁, hf₂, fun t ht => ?_⟩
  · have h' : (p - y) = ((t₁ / t₂ : ℝ) : ℂ) * (x - y) := by
      have h2 : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₂.ne'
      push_cast
      field_simp
      linear_combination -h
    rw [h', mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rintro _ ⟨t, rfl⟩
    have h0 := t.2.1
    have h1 := t.2.2
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [show α t = _ from hleft t h]
      exact hmem hx (by nlinarith) (by nlinarith)
    · rw [show α t = _ from hright t h]
      exact hmem hp (by nlinarith) (by nlinarith)
  · have h0 := t.2.1
    have h1 := t.2.2
    change f (y + _ + _) = y + _ + _ at ht
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [hleft t h] at ht
      have := hm₁ _ (by nlinarith) (by nlinarith) ht
      left
      ext
      show (t : ℝ) = 0
      have h3 : (t : ℝ) * t₁ = 0 := by linarith
      simpa [h₁.ne'] using h3
    · rw [hright t h] at ht
      have := hm₂ _ (by nlinarith) (by nlinarith) ht
      right
      ext
      show (t : ℝ) = 1
      have h3 : ((t : ℝ) - 1) * t₂ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 h₂.ne'

/-- **Fixed points of orientation-preserving involutions are isolated.** An involution defined near
its fixed point `x`, continuous and orientation preserving there, is the identity near `x` or has no
other fixed point near `x`. -/
theorem eventually_fixed_or_isolated {f : ℂ → ℂ} {x : ℂ} (hx : f x = x)
    (ho : IsOrientationPreservingAt f x) {U : Set ℂ} (hU : U ∈ 𝓝 x) (hc : ContinuousOn f U)
    (hinv : ∀ z ∈ U, f (f z) = z) :
    (∀ᶠ z in 𝓝 x, f z = z) ∨ ∀ᶠ z in 𝓝 x, f z = z → z = x := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  have hcR : ContinuousOn f (ball x R) := hc.mono hRU
  have hiR : InjOn f (ball x R) := fun z hz w hw h => by
    rw [← hinv z (hRU hz), ← hinv w (hRU hw), h]
  have hcont : Tendsto f (𝓝 x) (𝓝 x) := by
    have h := hcR.continuousAt (ball_mem_nhds x hR)
    rwa [ContinuousAt, hx] at h
  obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.1
    (inter_mem (ball_mem_nhds x hR) (hcont (ball_mem_nhds x hR)))
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  obtain ⟨y₀, hy₀, hyr⟩ := (h1.and_eventually (ball_mem_nhds x hr)).exists
  obtain ⟨p, ⟨hp, hpx⟩, hpr⟩ := (h2.and_eventually (ball_mem_nhds x hr)).exists
  -- a moving point off the line through `x` and `p`
  obtain ⟨y, hyr', hfy, hdet⟩ : ∃ y ∈ ball x r, f y ≠ y ∧ ((p - y) * conj (x - y)).im ≠ 0 := by
    have hline : Tendsto (fun ε : ℝ => y₀ + ε * (Complex.I * (p - x))) (𝓝 0) (𝓝 y₀) := by
      have h : Continuous fun ε : ℝ => y₀ + ε * (Complex.I * (p - x)) := by fun_prop
      simpa using h.tendsto 0
    have hopen : ∀ᶠ y in 𝓝 y₀, y ∈ ball x r ∧ f y ≠ y := by
      have hcy : ContinuousAt f y₀ :=
        hcR.continuousAt (isOpen_ball.mem_nhds (hrR hyr).1)
      exact Filter.Eventually.and (isOpen_ball.mem_nhds hyr)
        ((hcy.sub continuousAt_id).eventually_ne (sub_ne_zero.2 hy₀) |>.mono
          fun _ h => sub_ne_zero.1 h)
    have hne : ∃ᶠ ε : ℝ in 𝓝 0,
        ((p - (y₀ + ε * (Complex.I * (p - x)))) *
          conj (x - (y₀ + ε * (Complex.I * (p - x))))).im ≠ 0 := by
      have hn : Complex.normSq (p - x) ≠ 0 := by simpa [sub_eq_zero] using hpx
      refine (mem_closure_iff_frequently.1 (dense_compl_singleton
        (-((p - x) * conj (x - y₀)).im / Complex.normSq (p - x)) 0)).mono fun ε hε h => hε ?_
      rw [mem_singleton_iff, eq_div_iff hn]
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply] at h ⊢
      linear_combination h
    obtain ⟨ε, h3, h4, h5⟩ := (hne.and_eventually (hline.eventually hopen)).exists
    exact ⟨_, h4, h5, h3⟩
  obtain ⟨a, b, α, hab, hαr, ha, hb, hfree⟩ := exists_path_between_fixed (convex_ball x r)
    (hcR.mono fun z hz => (hrR hz).1) (mem_ball_self hr) hpr hyr' hx hp hfy hdet
  have hαR : range α ⊆ ball x R := fun z hz => (hrR (hαr hz)).1
  have hfα : range (f ∘ α) ⊆ ball x R := by
    rintro _ ⟨t, rfl⟩
    exact (hrR (hαr ⟨t, rfl⟩)).2
  obtain ⟨γ, hγ, hγi, hγf, hγs⟩ := exists_reflected_curve hab α
    (hcR.comp_continuous α.continuous fun t => hαR ⟨t, rfl⟩)
    (fun t => hinv _ (hRU (hαR ⟨t, rfl⟩))) ha hb hfree
  have hγR : range γ ⊆ ball x R := hγs.trans (union_subset hαR hfα)
  have hcell : Jordan.cell (range γ) ⊆ ball x R :=
    union_subset (Jordan.inside_subset_of_convex (convex_ball x R) (isCompact_range hγ) hγR) hγR
  refine not_isOrientationPreservingAt_of_reflection isOpen_ball (convex_ball x R).isPreconnected
    hcR hiR hγ hγi hcell hγf ?_
  exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by rw [Complex.finrank_real_complex]) isOpen_ball hcR hiR (convex_ball x R).isPreconnected
    subset_rfl (mem_ball_self hR) (hγR ⟨1, rfl⟩) ho

end Checks.SurfaceInvolution
