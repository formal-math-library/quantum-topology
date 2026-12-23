/-
The zero of a function on a strip that increases along the segments across the strip.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The zero across a strip

A smooth function on the strip `ℝ × [a, b]` that is negative on one edge, positive on the other
and has positive derivative across the strip vanishes at exactly one point of every segment
`{θ} × [a, b]`, and this point depends smoothly on `θ`.

## Main result

* `exists_contDiff_strip_zero`.
-/

open scoped ContDiff Topology
open Set Filter

/-- **A zero across a strip.** A smooth function that is negative at `a`, positive at `b` and has
positive derivative in between has for every parameter exactly one zero on `[a, b]`, depending
smoothly on the parameter. -/
theorem exists_contDiff_strip_zero {h h' : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hd : ∀ θ, ∀ s ∈ Icc a b, HasDerivAt (h θ) (h' θ s) s)
    (hpos : ∀ θ, ∀ s ∈ Icc a b, 0 < h' θ s) (ha : ∀ θ, h θ a < 0) (hb : ∀ θ, 0 < h θ b) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ θ, S θ ∈ Ioo a b ∧ h θ (S θ) = 0) ∧
      ∀ θ, ∀ s ∈ Icc a b, h θ s = 0 → s = S θ := by
  have hcont : ∀ θ, ContinuousOn (h θ) (Icc a b) :=
    fun θ s hs => (hd θ s hs).continuousAt.continuousWithinAt
  have hmono : ∀ θ, StrictMonoOn (h θ) (Icc a b) := fun θ =>
    strictMonoOn_of_deriv_pos (convex_Icc a b) (hcont θ) fun s hs => by
      rw [interior_Icc] at hs
      rw [(hd θ s (Ioo_subset_Icc_self hs)).deriv]
      exact hpos θ s (Ioo_subset_Icc_self hs)
  have hex : ∀ θ, ∃ s ∈ Ioo a b, h θ s = 0 := fun θ =>
    intermediate_value_Ioo hab.le (hcont θ) ⟨ha θ, hb θ⟩
  choose S hS hS0 using hex
  have huniq : ∀ θ, ∀ s ∈ Icc a b, h θ s = 0 → s = S θ := fun θ s hs h0 =>
    (hmono θ).injOn hs (Ioo_subset_Icc_self (hS θ)) (h0.trans (hS0 θ).symm)
  refine ⟨S, ?_, fun θ => ⟨hS θ, hS0 θ⟩, huniq⟩
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, h p.1 p.2) with hG
  set q : ℝ × ℝ := (θ₀, S θ₀) with hq
  set D := fderiv ℝ (fun p : ℝ × ℝ => h p.1 p.2) q
  have hD : HasFDerivAt (fun p : ℝ × ℝ => h p.1 p.2) D q :=
    (hh.differentiable (by simp) q).hasFDerivAt
  have hD1 : D (0, 1) = h' θ₀ (S θ₀) := by
    have h1 : HasDerivAt (fun s => (θ₀, s)) ((0 : ℝ), (1 : ℝ)) (S θ₀) :=
      (hasDerivAt_const _ θ₀).prodMk (hasDerivAt_id _)
    exact (hD.comp_hasDerivAt (f := fun s => (θ₀, s)) (S θ₀) h1).unique
      (hd θ₀ _ (Ioo_subset_Icc_self (hS θ₀)))
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
    obtain ⟨u, v⟩ := p
    simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
      at hp
    obtain ⟨rfl, hp⟩ := hp
    have hv : ((0 : ℝ), v) = v • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv, map_smul, hD1, smul_eq_mul, mul_eq_zero] at hp
    exact Prod.ext rfl (hp.resolve_right (hpos θ₀ _ (Ioo_subset_Icc_self (hS θ₀))).ne')
  let L' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hLinj).toContinuousLinearEquiv
  have hGd : HasFDerivAt G (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := by
    have hL : (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L := by ext <;> rfl
    rw [hL]
    exact hasFDerivAt_fst.prodMk hD
  have hGc : ContDiffAt ℝ ∞ G q := (contDiff_fst.prodMk hh).contDiffAt
  set φ := hGc.toOpenPartialHomeomorph G hGd (by simp)
  have hφ : ∀ p, φ p = G p := fun p => rfl
  have htgt : (θ₀, (0 : ℝ)) ∈ φ.target := by
    have h1 := hGc.image_mem_toOpenPartialHomeomorph_target hGd (by simp)
    simpa [hG, hq, hS0] using h1
  have hsym : ContDiffAt ℝ ∞ φ.symm (θ₀, 0) := by
    have h1 := hGc.to_localInverse hGd (by simp)
    simpa [hG, hq, hS0, ContDiffAt.localInverse, φ] using! h1
  have hinv : φ.symm (θ₀, 0) = q := by
    have h1 := φ.left_inv (hGc.mem_toOpenPartialHomeomorph_source hGd (by simp))
    rwa [hφ, show G q = (θ₀, 0) by simp [hG, hq, hS0]] at h1
  have hkey : ContDiffAt ℝ ∞ (fun θ => (φ.symm (θ, 0)).2) θ₀ :=
    contDiffAt_snd.comp θ₀ (hsym.comp θ₀ (contDiffAt_id.prodMk contDiffAt_const))
  refine hkey.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ θ in 𝓝 θ₀, (θ, (0 : ℝ)) ∈ φ.target :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (φ.open_target.mem_nhds htgt)
  have hIoo : ∀ᶠ θ in 𝓝 θ₀, (φ.symm (θ, 0)).2 ∈ Ioo a b :=
    hkey.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp only [hinv]; exact hS θ₀))
  filter_upwards [hmem, hIoo] with θ hθ hθs
  have h1 := φ.right_inv hθ
  rw [hφ, Prod.ext_iff] at h1
  obtain ⟨h1a, h1b⟩ := h1
  simp only [hG] at h1a h1b
  rw [h1a] at h1b
  exact (huniq θ _ (Ioo_subset_Icc_self hθs) h1b).symm
