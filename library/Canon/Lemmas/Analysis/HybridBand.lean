/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.HybridBand.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Hybrids of two embedded bands with a common edge

Let `F` and `N` be two maps of a product `K = [0, s₁] × Q` into a normed space which agree on the
edge `s = 0`; for `Q = [-1, 1]` they are two bands which leave the same arc, and for
`Q = [0, 1] × [-1, 1]` two families of such bands.  Let `F` be an embedding (injective with
injective derivative) and let every convex combination of the derivatives of `F` and `N` along
the edge be injective.  This file proves that the *hybrids* `F + W • (N - F)`, which are `N`
where the profile `W` is `1` and `F` where it is `0`, are embeddings of `K` for all profiles `W`
in a class which is convex, is stable under multiplication by the numbers of `[0, 1]`, and
contains cut-offs equal to `1` near the edge: `W` has values in `[0, 1]`, vanishes where
`s ≥ s₂`, and satisfies `-η ≤ s * ∂W/∂s ≤ 0` and `‖∂W/∂q‖ ≤ X`.  Here `X` is given and `η`,
`s₂` depend on `F`, `N` and `X` only.

No bound on `∂W/∂s` itself can be asked for, since `W` has to fall from `1` to `0` in the short
interval `[0, s₂]`; the bound on `s * ∂W/∂s` is what a logarithmic cut-off satisfies, and it is
enough because `N - F` vanishes on the edge: at the point `(s, q)` the derivative of the hybrid
is close to the combination `(1 - b) • DF + b • DN` of the derivatives at `(0, q)`, with
`b = W + s * ∂W/∂s` in `[-η, 1]`.

## Main statements

* `HybridBand.injective_fderivWithin_of_le_norm_sub`: a map which does not contract distances
  near a point of a convex set with nonempty interior has injective derivative within the set.
* `HybridBand.exists_pos_forall_le_norm_apply`: a compact family of injective linear maps of a
  finite-dimensional space is uniformly bounded below.
* `HybridBand.le_norm_hybrid_sub`: the two-point estimate for a hybrid near the edge.
* `HybridBand.exists_forall_injOn_hybrid`: the hybrids are embeddings.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HybridBand

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The linearisation of a map on a convex zone: if on a convex subset `Z` of `K` the derivative of
`f` within `K` stays within `δ` of a fixed linear map `L`, then `f y - f x` differs from
`L (y - x)` by at most `δ * ‖y - x‖`, for `x` and `y` in `Z`. -/
theorem norm_sub_sub_le_of_fderivWithin {f : P → E} {K Z : Set P} (hf : DifferentiableOn ℝ f K)
    (hZK : Z ⊆ K) (hZ : Convex ℝ Z) {L : P →L[ℝ] E} {δ : ℝ}
    (hδ : ∀ x ∈ Z, ‖fderivWithin ℝ f K x - L‖ ≤ δ) {x y : P} (hx : x ∈ Z) (hy : y ∈ Z) :
    ‖f y - f x - L (y - x)‖ ≤ δ * ‖y - x‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => f z - L z)
    (f' := fun z => fderivWithin ℝ f K z - L) (s := Z) (x := x) (y := y) (C := δ)
    (fun z hz => ((hf z (hZK hz)).hasFDerivWithinAt.mono hZK).sub L.hasFDerivWithinAt) hδ hZ hx hy
  have e : f y - L y - (f x - L x) = f y - f x - L (y - x) := by
    rw [map_sub]; abel
  rwa [e] at h

/-- A map which does not contract distances near a point of a convex set with nonempty interior
has injective derivative within the set at that point. -/
theorem injective_fderivWithin_of_le_norm_sub {K : Set P} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {f : P → E} {p : P} (hp : p ∈ K)
    (hf : DifferentiableWithinAt ℝ f K p) {c : ℝ} (hc : 0 < c) {U : Set P} (hU : U ∈ 𝓝 p)
    (h : ∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, c * ‖y - x‖ ≤ ‖f y - f x‖) :
    Function.Injective (fderivWithin ℝ f K p) := by
  set f' := fderivWithin ℝ f K p with hf'def
  have hf' : HasFDerivWithinAt f f' K p := hf.hasFDerivWithinAt
  refine (injective_iff_map_eq_zero f').2 fun v hv => ?_
  by_contra hv0
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨z, hz⟩ := hKi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  set ε : ℝ := r / (2 * ‖v‖) with hεdef
  have hε : 0 < ε := by positivity
  have hεv : ε * ‖v‖ < r := by
    have : ε * ‖v‖ = r / 2 := by rw [hεdef]; field_simp
    linarith
  -- the two directions
  have hmem : ∀ σ : ℝ, |σ| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, p + t • ((z - p) + (σ * ε) • v) ∈ K := by
    intro σ hσ t ht
    have hzK : z + (σ * ε) • v ∈ K := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_pos hε]
      calc |σ| * ε * ‖v‖ ≤ 1 * ε * ‖v‖ := by gcongr
        _ < r := by linarith
    have := hK hp hzK (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    module
  have hlim : ∀ σ : ℝ, |σ| ≤ 1 → Tendsto (fun n : ℕ => (n : ℝ) •
      (f (p + (n : ℝ)⁻¹ • ((z - p) + (σ * ε) • v)) - f p)) atTop
      (𝓝 (f' ((z - p) + (σ * ε) • v))) := by
    intro σ hσ
    refine hf'.lim (l := atTop) (c := fun n : ℕ => (n : ℝ))
      (d := fun n : ℕ => (n : ℝ)⁻¹ • ((z - p) + (σ * ε) • v)) ?_ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using h0.smul_const ((z - p) + (σ * ε) • v)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact hmem σ hσ _ ⟨by positivity, inv_le_one_of_one_le₀ hn'⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [smul_smul, mul_inv_cancel₀ hn', one_smul]
  have h1 := hlim 1 (by simp)
  have h2 := hlim (-1) (by simp)
  have hd := (h1.sub h2).norm
  have hzero : f' ((z - p) + (1 * ε) • v) - f' ((z - p) + (-1 * ε) • v) = 0 := by
    rw [← map_sub]
    have : (z - p) + (1 * ε) • v - ((z - p) + (-1 * ε) • v) = (2 * ε) • v := by module
    rw [this, map_smul, hv, smul_zero]
  rw [hzero, norm_zero] at hd
  -- the points tend to `p`
  have htend : ∀ σ : ℝ, Tendsto (fun n : ℕ => p + (n : ℝ)⁻¹ • ((z - p) + (σ * ε) • v)) atTop
      (𝓝 p) := by
    intro σ
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := p)).add (h0.smul_const ((z - p) + (σ * ε) • v))
    simpa using this
  have hev : ∀ᶠ n : ℕ in atTop, c * (2 * ε * ‖v‖) ≤ ‖(n : ℝ) •
      (f (p + (n : ℝ)⁻¹ • ((z - p) + (1 * ε) • v)) - f p) - (n : ℝ) •
      (f (p + (n : ℝ)⁻¹ • ((z - p) + (-1 * ε) • v)) - f p)‖ := by
    filter_upwards [eventually_ge_atTop 1, (htend 1).eventually hU, (htend (-1)).eventually hU]
      with n hn hU1 hU2
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hI : ((n : ℝ))⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hn'⟩
    have hb := h _ ⟨hmem (-1) (by simp) _ hI, hU2⟩ _ ⟨hmem 1 (by simp) _ hI, hU1⟩
    have e1 : p + (n : ℝ)⁻¹ • ((z - p) + (1 * ε) • v) -
        (p + (n : ℝ)⁻¹ • ((z - p) + (-1 * ε) • v)) = ((n : ℝ)⁻¹ * (2 * ε)) • v := by module
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hn0]
    calc c * (2 * ε * ‖v‖) = n * (c * ((n : ℝ)⁻¹ * (2 * ε) * ‖v‖)) := by field_simp
      _ ≤ _ := by gcongr
  have := ge_of_tendsto hd hev
  have hpos : 0 < c * (2 * ε * ‖v‖) := by positivity
  linarith

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative along the edge `s = 0` of a map which vanishes on the edge is zero: for a map
`g` on the product of `[0, s₁]` with a set `Q` with unique derivatives, which vanishes at the
points `(0, q')` with `q'` in `Q`, the derivative within the product at `(0, q)` kills the vectors
`(0, y)`. -/
theorem fderivWithin_edge_apply_eq_zero {g : ℝ × G → E} {Q : Set G} {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hQ : UniqueDiffOn ℝ Q) {q : G} (hq : q ∈ Q)
    (hg : DifferentiableWithinAt ℝ g (Icc 0 s₁ ×ˢ Q) (0, q))
    (h0 : ∀ q' ∈ Q, g (0, q') = 0) (y : G) :
    fderivWithin ℝ g (Icc 0 s₁ ×ˢ Q) (0, q) (0, y) = 0 := by
  have hι : HasFDerivWithinAt (fun y : G => ((0 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ G) Q q :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) q).hasFDerivWithinAt
  have hmaps : MapsTo (fun y : G => ((0 : ℝ), y)) Q (Icc 0 s₁ ×ˢ Q) := fun y hy =>
    ⟨⟨le_rfl, hs₁⟩, hy⟩
  have hc := hg.hasFDerivWithinAt.comp q hι hmaps
  have hz : HasFDerivWithinAt (g ∘ fun y : G => ((0 : ℝ), y)) (0 : G →L[ℝ] E) Q q :=
    (hasFDerivWithinAt_const (0 : E) q Q).congr (fun y hy => h0 y hy) (h0 q hq)
  have := (hQ q hq).eq hc hz
  have h2 := congrArg (fun L : G →L[ℝ] E => L y) this
  simpa using h2

/-- A compact family of injective linear maps of a finite-dimensional space is uniformly bounded
below. -/
theorem exists_pos_forall_le_norm_apply [FiniteDimensional ℝ P] {α : Type*} [TopologicalSpace α]
    {T : Set α} (hT : IsCompact T) {L : α → P →L[ℝ] E} (hL : ContinuousOn L T)
    (hinj : ∀ x ∈ T, Function.Injective (L x)) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ T, ∀ v, m * ‖v‖ ≤ ‖L x v‖ := by
  have hcomp : IsCompact (T ×ˢ Metric.sphere (0 : P) 1) := hT.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun z : α × P => ‖L z.1 z.2‖) (T ×ˢ Metric.sphere (0 : P) 1) :=
    ((hL.comp continuousOn_fst fun z hz => hz.1).clm_apply continuousOn_snd).norm
  obtain ⟨m, hm, hle⟩ := exists_pos_forall_le hcomp hcont fun z hz => by
    have hz2 : ‖z.2‖ = 1 := by simpa using hz.2
    have hne : z.2 ≠ 0 := fun h => by simp [h] at hz2
    exact norm_pos_iff.2 fun h => hne (hinj z.1 hz.1 (by rw [h, map_zero]))
  refine ⟨m, hm, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : P) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have h1 := hle (x, ‖v‖⁻¹ • v) ⟨hx, hu⟩
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at h1
    calc m * ‖v‖ ≤ ‖v‖⁻¹ * ‖L x v‖ * ‖v‖ := by gcongr
      _ = ‖L x v‖ := by field_simp

/-- The two-point estimate for a hybrid `F + W • g` near the edge.  On a convex zone `Z` of the
set `K`, let the derivatives of `F` and `g` stay within `δ` of their values `LF`, `Lg` at the
point `(0, p.2)` of the edge, where `g` vanishes and `Lg` kills the vectors along the edge.  If
all the maps `LF + b • Lg`, `-η ≤ b ≤ 1`, increase norms by the factor `m`, then for every
profile `W` with values in `[0, 1]`, with `-η ≤ s * ∂W/∂s ≤ 0` and with `∂W/∂q` bounded by `X`,
the hybrid increases the distance of `p` and `p'` by the factor
`m - (2 + η) * δ - σ * X * (M + δ)`, where `σ` bounds the first coordinate on `Z`. -/
theorem le_norm_hybrid_sub {K Z : Set (ℝ × G)} {F g : ℝ × G → E} {W : ℝ × G → ℝ}
    (hK0 : ∀ x ∈ K, 0 ≤ x.1) (hF : DifferentiableOn ℝ F K) (hg : DifferentiableOn ℝ g K)
    (hW : DifferentiableOn ℝ W K) (hZK : Z ⊆ K) (hZ : Convex ℝ Z) {p p' : ℝ × G} (hp : p ∈ Z)
    (hp' : p' ∈ Z) (hp0 : ((0 : ℝ), p.2) ∈ Z) (hle : p.1 ≤ p'.1) {δ σ η X M m : ℝ}
    (hδ : 0 ≤ δ) (hX : 0 ≤ X) (hη : 0 ≤ η) (hσ : ∀ x ∈ Z, x.1 ≤ σ)
    (hFδ : ∀ x ∈ Z, ‖fderivWithin ℝ F K x - fderivWithin ℝ F K (0, p.2)‖ ≤ δ)
    (hgδ : ∀ x ∈ Z, ‖fderivWithin ℝ g K x - fderivWithin ℝ g K (0, p.2)‖ ≤ δ)
    (hg0 : g (0, p.2) = 0) (hedge : ∀ y : G, fderivWithin ℝ g K (0, p.2) (0, y) = 0)
    (hM : ‖fderivWithin ℝ g K (0, p.2) (1, 0)‖ ≤ M)
    (hW01 : ∀ x ∈ K, 0 ≤ W x ∧ W x ≤ 1)
    (hWs : ∀ x ∈ K, -η ≤ x.1 * fderivWithin ℝ W K x (1, 0) ∧
      x.1 * fderivWithin ℝ W K x (1, 0) ≤ 0)
    (hWq : ∀ x ∈ K, ∀ y : G, |fderivWithin ℝ W K x (0, y)| ≤ X * ‖y‖)
    (hm : ∀ b ∈ Icc (-η) 1, ∀ v,
      m * ‖v‖ ≤ ‖fderivWithin ℝ F K (0, p.2) v + b • fderivWithin ℝ g K (0, p.2) v‖) :
    (m - (2 + η) * δ - σ * X * (M + δ)) * ‖p' - p‖ ≤
      ‖F p' + W p' • g p' - (F p + W p • g p)‖ := by
  set LF := fderivWithin ℝ F K (0, p.2) with hLF
  set Lg := fderivWithin ℝ g K (0, p.2) with hLg
  set g₁ := Lg (1, 0) with hg₁
  set e := p' - p with he
  have he1 : e.1 = p'.1 - p.1 := rfl
  have hx0 : 0 ≤ e.1 := by rw [he1]; linarith
  have hpK : p ∈ K := hZK hp
  have hs0 : 0 ≤ p.1 := hK0 p hpK
  have hsσ : p.1 ≤ σ := hσ p hp
  have hvec : ∀ v : ℝ × G, v = v.1 • ((1 : ℝ), (0 : G)) + ((0 : ℝ), v.2) := by
    intro v; ext <;> simp
  have hLgv : ∀ v : ℝ × G, Lg v = v.1 • g₁ := by
    intro v
    conv_lhs => rw [hvec v]
    rw [map_add, map_smul, hedge, add_zero]
  have h1 := norm_sub_sub_le_of_fderivWithin hF hZK hZ hFδ hp hp'
  have h2 := norm_sub_sub_le_of_fderivWithin hg hZK hZ hgδ hp hp'
  have h3 := norm_sub_sub_le_of_fderivWithin hg hZK hZ hgδ hp0 hp
  have hp0sub : p - ((0 : ℝ), p.2) = (p.1, (0 : G)) := by ext <;> simp
  have hn0 : ‖((p.1, (0 : G)) : ℝ × G)‖ = p.1 := by
    rw [Prod.norm_def]; simp [abs_of_nonneg hs0, hs0]
  rw [hg0, sub_zero, hp0sub, hn0, hLgv] at h3
  rw [← he, hLgv] at h2
  rw [← he] at h1
  -- the mean value theorem for the profile along the segment
  obtain ⟨c, hcZ, hc1, hWc⟩ : ∃ c ∈ Z, p.1 ≤ c.1 ∧ W p' - W p = fderivWithin ℝ W K c e := by
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + τ • e ∈ Z := fun τ hτ => hZ.add_smul_sub_mem hp hp' hτ
    have hℓ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => p + τ • e) e τ := fun τ => by
      simpa using ((hasDerivAt_id τ).smul_const e).const_add p
    have hderiv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => W (p + τ • e))
        (fderivWithin ℝ W K (p + τ • e) e) τ := by
      intro τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
      have := (hW _ (hZK (hseg τ hτ'))).hasFDerivWithinAt.comp_hasDerivWithinAt τ
        (hℓ τ).hasDerivWithinAt (fun τ' hτ' => hZK (hseg τ' hτ'))
      exact this.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hcont : ContinuousOn (fun τ : ℝ => W (p + τ • e)) (Icc 0 1) :=
      hW.continuousOn.comp (by fun_prop) fun τ hτ => hZK (hseg τ hτ)
    obtain ⟨τ, hτ, hτe⟩ := exists_hasDerivAt_eq_slope (fun τ : ℝ => W (p + τ • e))
      (fun τ => fderivWithin ℝ W K (p + τ • e) e) zero_lt_one hcont hderiv
    refine ⟨p + τ • e, hseg τ (Ioo_subset_Icc_self hτ), ?_, ?_⟩
    · have : (p + τ • e).1 = p.1 + τ * e.1 := rfl
      rw [this]
      nlinarith [hτ.1]
    · rw [hτe]
      simp [he]
  set d := fderivWithin ℝ W K c (1, 0) with hd
  set dq := fderivWithin ℝ W K c (0, e.2) with hdq
  have hWe : fderivWithin ℝ W K c e = e.1 * d + dq := by
    conv_lhs => rw [hvec e]
    rw [map_add, map_smul, smul_eq_mul]
  have hcK := hZK hcZ
  obtain ⟨hθ1, hθ2⟩ : -η ≤ p.1 * d ∧ p.1 * d ≤ 0 := by
    obtain ⟨a1, a2⟩ := hWs c hcK
    rw [← hd] at a1 a2
    rcases (hK0 c hcK).eq_or_lt with h | h
    · have hp1 : p.1 = 0 := le_antisymm (h ▸ hc1) hs0
      simp [hp1, hη]
    · have hd0 : d ≤ 0 := by
        by_contra hh
        push Not at hh
        nlinarith [mul_pos h hh]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 hd0)]
      · nlinarith [mul_nonneg hs0 (neg_nonneg.2 hd0)]
  obtain ⟨hW0, hW1⟩ := hW01 p' (hZK hp')
  have hbmem : W p' + p.1 * d ∈ Icc (-η) 1 := ⟨by linarith, by linarith⟩
  have hWp : W p = W p' - (e.1 * d + dq) := by linarith [hWc, hWe]
  have key : F p' + W p' • g p' - (F p + W p • g p) =
      (LF e + (W p' + p.1 * d) • (e.1 • g₁)) + ((F p' - F p - LF e) +
        W p' • (g p' - g p - e.1 • g₁) + (e.1 * d) • (g p - p.1 • g₁) + dq • g p) := by
    rw [hWp]
    module
  have hlow := hm _ hbmem e
  rw [hLgv] at hlow
  have hen : 0 ≤ ‖e‖ := norm_nonneg e
  have he1n : |e.1| ≤ ‖e‖ := norm_fst_le e
  have he2n : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hb2 : ‖W p' • (g p' - g p - e.1 • g₁)‖ ≤ δ * ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hW0]
    calc W p' * ‖g p' - g p - e.1 • g₁‖ ≤ 1 * (δ * ‖e‖) := by gcongr
      _ = δ * ‖e‖ := one_mul _
  have hb3 : ‖(e.1 * d) • (g p - p.1 • g₁)‖ ≤ η * δ * ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hpd : |p.1 * d| ≤ η := abs_le.2 ⟨hθ1, by linarith⟩
    rw [abs_mul, abs_of_nonneg hs0] at hpd
    calc |e.1| * |d| * ‖g p - p.1 • g₁‖ ≤ |e.1| * |d| * (δ * p.1) := by gcongr
      _ = |e.1| * δ * (p.1 * |d|) := by ring
      _ ≤ ‖e‖ * δ * η := by gcongr
      _ = η * δ * ‖e‖ := by ring
  have hgp : ‖g p‖ ≤ σ * (M + δ) := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    have : g p = p.1 • g₁ + (g p - p.1 • g₁) := by abel
    rw [this]
    calc ‖p.1 • g₁ + (g p - p.1 • g₁)‖ ≤ ‖p.1 • g₁‖ + ‖g p - p.1 • g₁‖ := norm_add_le _ _
      _ ≤ p.1 * M + δ * p.1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        gcongr
      _ = p.1 * (M + δ) := by ring
      _ ≤ σ * (M + δ) := by gcongr
  have hb4 : ‖dq • g p‖ ≤ σ * X * (M + δ) * ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdq' : |dq| ≤ X * ‖e‖ := (hWq c hcK e.2).trans (by gcongr)
    have hσ0 : 0 ≤ σ * (M + δ) := (norm_nonneg _).trans hgp
    calc |dq| * ‖g p‖ ≤ X * ‖e‖ * (σ * (M + δ)) := by gcongr
      _ = σ * X * (M + δ) * ‖e‖ := by ring
  have hR : ‖(F p' - F p - LF e) + W p' • (g p' - g p - e.1 • g₁) +
      (e.1 * d) • (g p - p.1 • g₁) + dq • g p‖ ≤
      δ * ‖e‖ + δ * ‖e‖ + η * δ * ‖e‖ + σ * X * (M + δ) * ‖e‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hb2)) hb3)) hb4)
  rw [key]
  have htri := norm_sub_le_norm_add (LF e + (W p' + p.1 * d) • (e.1 • g₁))
    ((F p' - F p - LF e) + W p' • (g p' - g p - e.1 • g₁) + (e.1 * d) • (g p - p.1 • g₁) +
      dq • g p)
  have hring : (m - (2 + η) * δ - σ * X * (M + δ)) * ‖e‖ =
      m * ‖e‖ - (δ * ‖e‖ + δ * ‖e‖ + η * δ * ‖e‖ + σ * X * (M + δ) * ‖e‖) := by ring
  rw [hring]
  linarith [htri, hR, hlow]

/-- **The hybrid of two bands with a common edge.**  Let `F` and `N` be maps of class `C¹` on the
product `K` of `[0, s₁]` with a compact convex set `Q` with nonempty interior, which agree on the
edge `s = 0`.  Let `F` be injective on `K` with injective derivative, and let every convex
combination of the derivatives of `F` and `N` at a point of the edge be injective.  Then there are
`η > 0` and `s₂ > 0` such that for every profile `W` of class `C¹` on `K` with values in
`[0, 1]`, which vanishes where `s ≥ s₂`, with `-η ≤ s * ∂W/∂s ≤ 0` and with `∂W/∂q` bounded by
`X`, the hybrid `F + W • (N - F)` is injective on `K` with injective derivative.  The hybrid is
`N` where `W = 1` and `F` where `W = 0`. -/
theorem exists_forall_injOn_hybrid [FiniteDimensional ℝ G] {Q : Set G} (hQc : IsCompact Q)
    (hQv : Convex ℝ Q) (hQi : (interior Q).Nonempty) {s₁ : ℝ} (hs₁ : 0 < s₁)
    {F N : ℝ × G → E} (hF : ContDiffOn ℝ 1 F (Icc 0 s₁ ×ˢ Q))
    (hN : ContDiffOn ℝ 1 N (Icc 0 s₁ ×ˢ Q)) (h0 : ∀ q ∈ Q, N (0, q) = F (0, q))
    (hFinj : InjOn F (Icc 0 s₁ ×ˢ Q))
    (hFd : ∀ p ∈ Icc 0 s₁ ×ˢ Q, Injective (fderivWithin ℝ F (Icc 0 s₁ ×ˢ Q) p))
    (hconv : ∀ q ∈ Q, ∀ b ∈ Icc (0 : ℝ) 1, Injective
      ((1 - b) • fderivWithin ℝ F (Icc 0 s₁ ×ˢ Q) (0, q) +
        b • fderivWithin ℝ N (Icc 0 s₁ ×ˢ Q) (0, q)))
    (X : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ s₂ : ℝ, 0 < s₂ ∧ s₂ ≤ s₁ ∧ ∀ W : ℝ × G → ℝ,
      ContDiffOn ℝ 1 W (Icc 0 s₁ ×ˢ Q) →
      (∀ p ∈ Icc 0 s₁ ×ˢ Q, 0 ≤ W p ∧ W p ≤ 1) →
      (∀ p ∈ Icc 0 s₁ ×ˢ Q, s₂ ≤ p.1 → W p = 0) →
      (∀ p ∈ Icc 0 s₁ ×ˢ Q, -η ≤ p.1 * fderivWithin ℝ W (Icc 0 s₁ ×ˢ Q) p (1, 0) ∧
        p.1 * fderivWithin ℝ W (Icc 0 s₁ ×ˢ Q) p (1, 0) ≤ 0) →
      (∀ p ∈ Icc 0 s₁ ×ˢ Q, ∀ y : G, |fderivWithin ℝ W (Icc 0 s₁ ×ˢ Q) p (0, y)| ≤ X * ‖y‖) →
      InjOn (fun p => F p + W p • (N p - F p)) (Icc 0 s₁ ×ˢ Q) ∧
      ∀ p ∈ Icc 0 s₁ ×ˢ Q, Injective
        (fderivWithin ℝ (fun p => F p + W p • (N p - F p)) (Icc 0 s₁ ×ˢ Q) p) := by
  set K : Set (ℝ × G) := Icc 0 s₁ ×ˢ Q with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod hQc
  have hKv : Convex ℝ K := (convex_Icc 0 s₁).prod hQv
  have hKi : (interior K).Nonempty := by
    rw [hKdef, interior_prod_eq, interior_Icc]
    exact (nonempty_Ioo.2 hs₁).prod hQi
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKv hKi
  have hQu : UniqueDiffOn ℝ Q := uniqueDiffOn_convex hQv hQi
  have hK0 : ∀ x ∈ K, 0 ≤ x.1 := fun x hx => hx.1.1
  have hedgeK : ∀ q ∈ Q, ((0 : ℝ), q) ∈ K := fun q hq => ⟨⟨le_rfl, hs₁.le⟩, hq⟩
  have hedgeK' : ∀ x ∈ K, ((0 : ℝ), x.2) ∈ K := fun x hx => hedgeK x.2 hx.2
  set g : ℝ × G → E := fun p => N p - F p with hgdef
  have hgC : ContDiffOn ℝ 1 g K := hN.sub hF
  have hFdiff : DifferentiableOn ℝ F K := hF.differentiableOn one_ne_zero
  have hNdiff : DifferentiableOn ℝ N K := hN.differentiableOn one_ne_zero
  have hgdiff : DifferentiableOn ℝ g K := hgC.differentiableOn one_ne_zero
  have hDg : ∀ x ∈ K, fderivWithin ℝ g K x = fderivWithin ℝ N K x - fderivWithin ℝ F K x :=
    fun x hx => fderivWithin_fun_sub (hKu x hx) (hNdiff x hx) (hFdiff x hx)
  have hDFc : ContinuousOn (fun x => fderivWithin ℝ F K x) K :=
    hF.continuousOn_fderivWithin hKu le_rfl
  have hDgc : ContinuousOn (fun x => fderivWithin ℝ g K x) K :=
    hgC.continuousOn_fderivWithin hKu le_rfl
  have hg0 : ∀ q ∈ Q, g (0, q) = 0 := fun q hq => by simp [hgdef, h0 q hq]
  have hedge : ∀ q ∈ Q, ∀ y : G, fderivWithin ℝ g K (0, q) (0, y) = 0 := fun q hq y =>
    fderivWithin_edge_apply_eq_zero hs₁.le hQu hq (hgdiff _ (hedgeK q hq)) hg0 y
  -- bounds on the derivatives
  obtain ⟨MF, hMF⟩ := hKc.exists_bound_of_continuousOn hDFc
  obtain ⟨Mg, hMg⟩ := hKc.exists_bound_of_continuousOn hDgc
  set MF' : ℝ := max MF 0 with hMF'
  set M : ℝ := max Mg 0 + 1 with hMdef
  have hMF0 : 0 ≤ MF' := le_max_right _ _
  have hM1 : 1 ≤ M := by rw [hMdef]; linarith [le_max_right Mg 0]
  have hMF'le : ∀ x ∈ K, ‖fderivWithin ℝ F K x‖ ≤ MF' := fun x hx =>
    (hMF x hx).trans (le_max_left _ _)
  have hMle : ∀ x ∈ K, ‖fderivWithin ℝ g K x‖ ≤ M := fun x hx =>
    (hMg x hx).trans (by rw [hMdef]; linarith [le_max_left Mg 0])
  -- the uniform lower bound on the edge
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_norm_apply (T := Q ×ˢ Icc (0 : ℝ) 1)
    (hQc.prod isCompact_Icc)
    (L := fun z : G × ℝ => fderivWithin ℝ F K (0, z.1) + z.2 • fderivWithin ℝ g K (0, z.1))
    (by
      have hι : ContinuousOn (fun z : G × ℝ => ((0 : ℝ), z.1)) (Q ×ˢ Icc (0 : ℝ) 1) := by
        fun_prop
      have hmaps : MapsTo (fun z : G × ℝ => ((0 : ℝ), z.1)) (Q ×ˢ Icc (0 : ℝ) 1) K :=
        fun z hz => hedgeK z.1 hz.1
      exact (hDFc.comp hι hmaps).add (continuousOn_snd.smul (hDgc.comp hι hmaps)))
    (by
      intro z hz
      have := hconv z.1 hz.1 z.2 hz.2
      have e : (1 - z.2) • fderivWithin ℝ F K (0, z.1) + z.2 • fderivWithin ℝ N K (0, z.1) =
          fderivWithin ℝ F K (0, z.1) + z.2 • fderivWithin ℝ g K (0, z.1) := by
        rw [hDg _ (hedgeK z.1 hz.1)]; module
      rwa [e] at this)
  -- the constants
  set η : ℝ := m₀ / (2 * M) with hηdef
  have hη : 0 < η := by positivity
  set m : ℝ := m₀ / 2 with hmdef
  have hm : 0 < m := by positivity
  have hmle : ∀ q ∈ Q, ∀ b ∈ Icc (-η) 1, ∀ v : ℝ × G,
      m * ‖v‖ ≤ ‖fderivWithin ℝ F K (0, q) v + b • fderivWithin ℝ g K (0, q) v‖ := by
    intro q hq b hb v
    rcases le_total 0 b with hb0 | hb0
    · have := hm₀le (q, b) ⟨hq, hb0, hb.2⟩ v
      simp only [add_apply, smul_apply] at this
      refine le_trans ?_ this
      rw [hmdef]; nlinarith [norm_nonneg v]
    · have h1 := hm₀le (q, 0) ⟨hq, le_rfl, zero_le_one⟩ v
      simp only [zero_smul, add_zero] at h1
      have h2 : ‖b • fderivWithin ℝ g K (0, q) v‖ ≤ η * (M * ‖v‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hb0]
        have hbη : -b ≤ η := by linarith [hb.1]
        have := (fderivWithin ℝ g K (0, q)).le_of_opNorm_le (hMle _ (hedgeK q hq)) v
        gcongr
      have h3 : η * (M * ‖v‖) = m * ‖v‖ := by
        rw [hηdef, hmdef]; field_simp
      have h4 := norm_sub_le_norm_add (fderivWithin ℝ F K (0, q) v)
        (b • fderivWithin ℝ g K (0, q) v)
      rw [hmdef] at h3 ⊢
      linarith
  set δ : ℝ := m / (4 * (2 + η)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδeq : (2 + η) * δ = m / 4 := by rw [hδdef]; field_simp
  set X' : ℝ := max X 0 with hX'
  have hX0 : 0 ≤ X' := le_max_right _ _
  -- uniform continuity of the derivatives
  obtain ⟨ρF, hρF, hρF'⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hDFc) δ hδ
  obtain ⟨ρg, hρg, hρg'⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hDgc) δ hδ
  set ρ₁ : ℝ := min ρF ρg with hρ₁
  have hρ₁pos : 0 < ρ₁ := lt_min hρF hρg
  set ρ : ℝ := ρ₁ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set σ : ℝ := min (min (ρ₁ / 2) s₁) (m / (4 * (X' + 1) * (M + δ))) with hσdef
  have hσ : 0 < σ := by
    refine lt_min (lt_min (by positivity) hs₁) (by positivity)
  have hσρ : σ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hσX : σ * X' * (M + δ) ≤ m / 4 := by
    have h1 : σ ≤ m / (4 * (X' + 1) * (M + δ)) := min_le_right _ _
    have hMδ : 0 < M + δ := by linarith
    calc σ * X' * (M + δ) ≤ m / (4 * (X' + 1) * (M + δ)) * X' * (M + δ) := by gcongr
      _ = m / 4 * (X' / (X' + 1)) := by field_simp
      _ ≤ m / 4 * 1 := by
        gcongr
        rw [div_le_one (by linarith)]; linarith
      _ = m / 4 := mul_one _
  -- pairs of points that `F` keeps apart
  set T : Set ((ℝ × G) × (ℝ × G)) :=
    (K ×ˢ K) ∩ {z | z.1.1 = 0 ∧ (σ ≤ z.2.1 ∨ ρ ≤ dist z.1.2 z.2.2)} with hTdef
  have hTc : IsCompact T := by
    refine (hKc.prod hKc).inter_right ?_
    have c1 : Continuous fun z : (ℝ × G) × (ℝ × G) => z.1.1 := by fun_prop
    have c2 : Continuous fun z : (ℝ × G) × (ℝ × G) => z.2.1 := by fun_prop
    have c3 : Continuous fun z : (ℝ × G) × (ℝ × G) => dist z.1.2 z.2.2 := by fun_prop
    exact (isClosed_eq c1 continuous_const).inter
      ((isClosed_le continuous_const c2).union (isClosed_le continuous_const c3))
  obtain ⟨d, hd, hdle⟩ := exists_pos_forall_le (f := fun z : (ℝ × G) × (ℝ × G) =>
      ‖F z.1 - F z.2‖) hTc
    (((hF.continuousOn.comp continuousOn_fst fun z hz => hz.1.1).sub
      (hF.continuousOn.comp continuousOn_snd fun z hz => hz.1.2)).norm)
    (by
      intro z hz
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have hzz := hFinj hz.1.1 hz.1.2 h
      rcases hz.2.2 with h2 | h2
      · have : z.1.1 = z.2.1 := by rw [hzz]
        linarith [hz.2.1]
      · rw [hzz, dist_self] at h2
        linarith)
  set s₂ : ℝ := min (σ / 2) (d / (4 * (MF' + M))) with hs₂def
  have hs₂ : 0 < s₂ := lt_min (by positivity) (by positivity)
  have hs₂σ : s₂ < σ := (min_le_left _ _).trans_lt (by linarith)
  have hs₂d : s₂ * (MF' + M) ≤ d / 4 := by
    have h1 : s₂ ≤ d / (4 * (MF' + M)) := min_le_right _ _
    have hpos : 0 < MF' + M := by linarith
    calc s₂ * (MF' + M) ≤ d / (4 * (MF' + M)) * (MF' + M) := by gcongr
      _ = d / 4 := by field_simp
  refine ⟨η, hη, s₂, hs₂, hs₂σ.le.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
  intro W hW hW01 hWsupp hWs hWq
  have hWdiff : DifferentiableOn ℝ W K := hW.differentiableOn one_ne_zero
  have hWq' : ∀ x ∈ K, ∀ y : G, |fderivWithin ℝ W K x (0, y)| ≤ X' * ‖y‖ := fun x hx y =>
    (hWq x hx y).trans (by gcongr; exact le_max_left _ _)
  -- the two-point estimate
  have TP : ∀ x ∈ K, ∀ y ∈ K, x.1 ≤ σ → y.1 ≤ σ → dist y.2 x.2 ≤ ρ →
      m / 2 * ‖y - x‖ ≤ ‖F y + W y • g y - (F x + W x • g x)‖ := by
    intro x hx y hy hxσ hyσ hxy
    wlog hle : x.1 ≤ y.1 generalizing x y
    · have := this y hy x hx hyσ hxσ (by rwa [dist_comm]) (le_of_not_ge hle)
      rwa [norm_sub_rev, norm_sub_rev (F x + W x • g x)] at this
    set Z : Set (ℝ × G) := K ∩ (Iic σ ×ˢ Metric.closedBall x.2 ρ) with hZdef
    have hZK : Z ⊆ K := inter_subset_left
    have hZv : Convex ℝ Z := hKv.inter ((convex_Iic σ).prod (convex_closedBall x.2 ρ))
    have hxZ : x ∈ Z := ⟨hx, hxσ, by simp [hρ.le]⟩
    have hyZ : y ∈ Z := ⟨hy, hyσ, hxy⟩
    have hx0Z : ((0 : ℝ), x.2) ∈ Z := ⟨hedgeK' x hx, hσ.le, by simp [hρ.le]⟩
    have hdist : ∀ z ∈ Z, dist z ((0 : ℝ), x.2) < ρ₁ := by
      intro z hz
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hK0 z hz.1)]
        have : z.1 ≤ σ := hz.2.1
        linarith
      · have : dist z.2 x.2 ≤ ρ := hz.2.2
        rw [hρdef] at this
        linarith
    have hFδ : ∀ z ∈ Z, ‖fderivWithin ℝ F K z - fderivWithin ℝ F K (0, x.2)‖ ≤ δ :=
      fun z hz => by
        rw [← dist_eq_norm]
        exact (hρF' z hz.1 _ (hedgeK' x hx) ((hdist z hz).trans_le (min_le_left _ _))).le
    have hgδ : ∀ z ∈ Z, ‖fderivWithin ℝ g K z - fderivWithin ℝ g K (0, x.2)‖ ≤ δ :=
      fun z hz => by
        rw [← dist_eq_norm]
        exact (hρg' z hz.1 _ (hedgeK' x hx) ((hdist z hz).trans_le (min_le_right _ _))).le
    have hM' : ‖fderivWithin ℝ g K (0, x.2) (1, 0)‖ ≤ M := by
      have := (fderivWithin ℝ g K (0, x.2)).le_of_opNorm_le (hMle _ (hedgeK' x hx)) (1, 0)
      have h1 : ‖(((1 : ℝ), (0 : G)) : ℝ × G)‖ = 1 := by simp [Prod.norm_def]
      rwa [h1, mul_one] at this
    have key := le_norm_hybrid_sub (F := F) (g := g) (W := W) hK0 hFdiff hgdiff hWdiff hZK hZv
      hxZ hyZ hx0Z hle hδ.le hX0 hη.le (fun z hz => hz.2.1) hFδ hgδ (hg0 x.2 hx.2)
      (hedge x.2 hx.2) hM' hW01 hWs hWq' (hmle x.2 hx.2)
    refine le_trans ?_ key
    gcongr
    linarith
  -- closeness to the edge
  have hclose : ∀ x ∈ K, ‖F x + W x • g x - F (0, x.2)‖ ≤ x.1 * (MF' + M) := by
    intro x hx
    have hsub : x - ((0 : ℝ), x.2) = (x.1, (0 : G)) := by ext <;> simp
    have hn : ‖x - ((0 : ℝ), x.2)‖ = x.1 := by
      rw [hsub, Prod.norm_def]; simp [abs_of_nonneg (hK0 x hx), hK0 x hx]
    have h1 := hKv.norm_image_sub_le_of_norm_fderivWithin_le hFdiff hMF'le (hedgeK' x hx) hx
    have h2 := hKv.norm_image_sub_le_of_norm_fderivWithin_le hgdiff hMle (hedgeK' x hx) hx
    rw [hn] at h1 h2
    rw [hg0 x.2 hx.2, sub_zero] at h2
    have h3 : ‖W x • g x‖ ≤ M * x.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW01 x hx).1]
      calc W x * ‖g x‖ ≤ 1 * (M * x.1) := by
            gcongr
            exact (hW01 x hx).2
        _ = M * x.1 := one_mul _
    have e : F x + W x • g x - F (0, x.2) = (F x - F (0, x.2)) + W x • g x := by abel
    rw [e]
    calc ‖(F x - F (0, x.2)) + W x • g x‖ ≤ ‖F x - F (0, x.2)‖ + ‖W x • g x‖ := norm_add_le _ _
      _ ≤ MF' * x.1 + M * x.1 := add_le_add h1 h3
      _ = x.1 * (MF' + M) := by ring
  have hclose' : ∀ x ∈ K, x.1 < s₂ → ‖F x + W x • g x - F (0, x.2)‖ ≤ d / 4 := by
    intro x hx hxs
    refine (hclose x hx).trans (le_trans ?_ hs₂d)
    have : 0 ≤ MF' + M := by linarith
    gcongr
  constructor
  · -- injectivity
    intro p hp p' hp' hH
    change F p + W p • g p = F p' + W p' • g p' at hH
    wlog hle : p.1 ≤ p'.1 generalizing p p'
    · exact (this hp' hp hH.symm (le_of_not_ge hle)).symm
    by_cases hA : p'.1 ≤ σ ∧ dist p'.2 p.2 ≤ ρ
    · have := TP p hp p' hp' (hle.trans hA.1) hA.1 hA.2
      rw [hH, sub_self, norm_zero] at this
      have h0 : ‖p' - p‖ ≤ 0 := by
        by_contra hh
        push Not at hh
        nlinarith
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
    by_cases hB : s₂ ≤ p.1
    · rw [hWsupp p hp hB, hWsupp p' hp' (hB.trans hle), zero_smul, zero_smul, add_zero,
        add_zero] at hH
      exact hFinj hp hp' hH
    push Not at hB
    have hcp := hclose' p hp hB
    by_cases hC : s₂ ≤ p'.1
    · have hHp' : F p' + W p' • g p' = F p' := by rw [hWsupp p' hp' hC, zero_smul, add_zero]
      have hT : (((0 : ℝ), p.2), p') ∈ T := by
        refine ⟨⟨hedgeK' p hp, hp'⟩, rfl, ?_⟩
        by_contra hh
        push Not at hh
        exact hA ⟨hh.1.le, by rw [dist_comm]; exact hh.2.le⟩
      have := hdle _ hT
      rw [hH, hHp', norm_sub_rev] at hcp
      linarith
    · push Not at hC
      have hcp' := hclose' p' hp' hC
      have hT : (((0 : ℝ), p.2), ((0 : ℝ), p'.2)) ∈ T := by
        refine ⟨⟨hedgeK' p hp, hedgeK' p' hp'⟩, rfl, Or.inr ?_⟩
        by_contra hh
        push Not at hh
        exact hA ⟨by linarith, by rw [dist_comm]; exact hh.le⟩
      have h1 := hdle _ hT
      have h2 : ‖F (0, p.2) - F (0, p'.2)‖ ≤
          ‖F p + W p • g p - F (0, p.2)‖ + ‖F p' + W p' • g p' - F (0, p'.2)‖ := by
        have e : F (0, p.2) - F (0, p'.2) =
            -(F p + W p • g p - F (0, p.2)) + (F p' + W p' • g p' - F (0, p'.2)) := by
          rw [hH]; abel
        rw [e]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
  · -- the derivative is injective
    intro p hp
    have hHdiff : DifferentiableWithinAt ℝ (fun p => F p + W p • (N p - F p)) K p :=
      (hFdiff p hp).add ((hWdiff p hp).smul (hgdiff p hp))
    by_cases hpσ : p.1 < σ
    · refine injective_fderivWithin_of_le_norm_sub hKv hKi hp hHdiff (c := m / 2) (by positivity)
        (U := {x | x.1 < σ ∧ dist x.2 p.2 < ρ / 2}) ?_ ?_
      · refine IsOpen.mem_nhds ?_ ⟨hpσ, by simp [hρ]⟩
        have c1 : Continuous fun x : ℝ × G => dist x.2 p.2 := by fun_prop
        exact (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt c1 continuous_const)
      · intro x hx y hy
        refine TP x hx.1 y hy.1 hx.2.1.le hy.2.1.le ?_
        have h1 : dist y.2 p.2 < ρ / 2 := hy.2.2
        have h2 : dist x.2 p.2 < ρ / 2 := hx.2.2
        have := dist_triangle_right y.2 x.2 p.2
        linarith
    · push Not at hpσ
      have heq : (fun p => F p + W p • (N p - F p)) =ᶠ[𝓝[K] p] F := by
        have hU : {x : ℝ × G | s₂ < x.1} ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds (hs₂σ.trans_le hpσ)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with x hx hxK
        simp only [hWsupp x hxK (le_of_lt hx), zero_smul, add_zero]
      have hpe : F p + W p • (N p - F p) = F p := by
        simp only [hWsupp p hp (hs₂σ.le.trans hpσ), zero_smul, add_zero]
      rw [heq.fderivWithin_eq hpe]
      exact hFd p hp

end HybridBand
