/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcRim
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcSweep
import Canon.Bridge.Proofs.MullerSkein.Shift.InteriorDisc
import Canon.Lemmas.Manifold.PushInterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sweeping an arc through a disc with rim in the tube of a knot

The middle `[tb, 1 - tb]` of an arc `γ` is closed to a knot by a short way back inside an open
set `U`; the knot has a tube, which the rest of `γ` meets only behind the short way back, and
bounds a disc off `X` and off `γ` whose rim lies in the tube.  Then an interior diffeotopy fixing
`X` moves all of `γ` into `U`.

Route: the knot is reparametrised so that the middle of `γ` is its first half.  The disc is
changed to one spanning a smooth parallel (`exists_parallelDisc`), pushed into the interior
(`ModelWithCorners.exists_push_interior`) and thickened (`exists_tubeDisc_interior`); the sweep of the thick disc
(`exists_isInteriorDiffeotopy_sweep`) is supported off the rest of `γ` and off `X`.

## Main results

* `Skein.exists_circle_reparam`: the reparametrisation of the circle.
* `Skein.exists_isInteriorDiffeotopy_of_rim`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Canon.Smoothing Function

noncomputable section

namespace Skein

/-- The circle has an orientation-preserving diffeomorphism which takes the two halves to the
arcs between two given symmetric points. -/
theorem exists_circle_reparam {a : ℝ} (ha : 0 < a) (ha1 : a < 1 / 4) :
    ∃ φ : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧ StrictMono φ ∧
      (∀ (t : ℝ) (k : ℤ), φ (t + k) = φ t + k) ∧ φ 0 = a ∧ φ (1 / 2) = 1 - a := by
  set r : ℝ := Real.tan (π * (1 / 4 - a))
  have hang : π * (1 / 4 - a) ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have hr : |r| < 1 := by
    rw [abs_lt, show (-1 : ℝ) = Real.tan (-(π / 4)) by rw [Real.tan_neg, Real.tan_pi_div_four],
      show (1 : ℝ) = Real.tan (π / 4) from Real.tan_pi_div_four.symm]
    have h1 : -(π / 4) ∈ Ioo (-(π / 2)) (π / 2) := by constructor <;> linarith [Real.pi_pos]
    have h2 : π / 4 ∈ Ioo (-(π / 2)) (π / 2) := by constructor <;> linarith [Real.pi_pos]
    exact ⟨Real.strictMonoOn_tan h1 hang (by nlinarith [Real.pi_pos]),
      Real.strictMonoOn_tan hang h2 (by nlinarith [Real.pi_pos])⟩
  have hden : ∀ x, 0 < 1 - r * Real.cos x := fun x => by
    have : |r * Real.cos x| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one x)
    linarith [le_abs_self (r * Real.cos x)]
  set g : ℝ → ℝ := fun x => Real.arctan (r * Real.sin x / (1 - r * Real.cos x))
  have hgd : ∀ x, HasDerivAt g
      ((r * Real.cos x - r ^ 2) / (1 - 2 * r * Real.cos x + r ^ 2)) x := fun x => by
    refine (((Real.hasDerivAt_sin x).const_mul r).div
      (((Real.hasDerivAt_cos x).const_mul r).const_sub 1) (hden x).ne').arctan.congr_deriv ?_
    have := hden x
    have h2 : 0 < 1 - 2 * r * Real.cos x + r ^ 2 := by
      nlinarith [sq_nonneg (r * Real.sin x), Real.sin_sq_add_cos_sq x]
    have e : 1 + (r * Real.sin x / (1 - r * Real.cos x)) ^ 2 =
        (1 - 2 * r * Real.cos x + r ^ 2) / (1 - r * Real.cos x) ^ 2 := by
      field_simp
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq x
    rw [Pi.div_apply, e]
    generalize 1 - 2 * r * Real.cos x + r ^ 2 = D at h2 ⊢
    field_simp
    linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq x
  set φ : ℝ → ℝ := fun t => t + 1 / 4 + g (2 * π * (t - 1 / 4)) / π
  have hφd : ∀ t, ∃ d, 0 < d ∧ HasDerivAt φ d t := fun t => by
    set x := 2 * π * (t - 1 / 4)
    have h2 : 0 < 1 - 2 * r * Real.cos x + r ^ 2 := by
      nlinarith [sq_nonneg (r * Real.sin x), Real.sin_sq_add_cos_sq x, hden x]
    refine ⟨(1 - r ^ 2) / (1 - 2 * r * Real.cos x + r ^ 2),
      div_pos (by nlinarith [abs_lt.1 hr]) h2, ?_⟩
    have h1 : HasDerivAt (fun t => 2 * π * (t - 1 / 4)) (2 * π) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (1 / 4 : ℝ)).const_mul (2 * π)
    refine (((hasDerivAt_id t).add_const (1 / 4)).add
      (((hgd x).comp t h1).div_const π)).congr_deriv ?_
    generalize hD : 1 - 2 * r * Real.cos x + r ^ 2 = D at h2 ⊢
    field_simp
    linear_combination (-1 : ℝ) * hD
  have hsm : ContDiff ℝ ∞ φ := by
    refine (contDiff_id.add contDiff_const).add ((Real.contDiff_arctan.comp
      ((contDiff_const.mul Real.contDiff_sin).div
        (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)) fun x => (hden x).ne')).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)) |>.div_const π)
  have hper : Periodic (fun t => φ t - t) 1 := fun t => by
    simp only [φ, g]
    rw [show 2 * π * (t + 1 - 1 / 4) = 2 * π * (t - 1 / 4) + 2 * π by ring, Real.sin_add_two_pi,
      Real.cos_add_two_pi]
    ring
  have hint : ∀ (t : ℝ) (k : ℤ), φ (t + k) = φ t + k := fun t k => by
    have h := hper.int_mul k t
    simp only [mul_one] at h
    linarith
  have hv : Real.arctan r = π * (1 / 4 - a) := Real.arctan_tan hang.1 hang.2
  have h0 : φ 0 = a := by
    simp only [φ, g]
    rw [show 2 * π * (0 - 1 / 4) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      Real.cos_neg, Real.cos_pi_div_two, show r * -1 / (1 - r * 0) = -r by ring, Real.arctan_neg,
      hv]
    field_simp
    ring
  have h12 : φ (1 / 2) = 1 - a := by
    simp only [φ, g]
    rw [show 2 * π * (1 / 2 - 1 / 4) = π / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two, show r * 1 / (1 - r * 0) = r by ring, hv]
    field_simp
    ring
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, hφ⟩ := hφd t
    rwa [hφ.deriv]
  have hsurj : Surjective φ := fun y => by
    have h1 := hint 0 ⌊y - a⌋
    have h2 := hint 0 (⌊y - a⌋ + 1)
    rw [zero_add, h0] at h1 h2
    push_cast at h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (by linarith : (⌊y - a⌋ : ℝ) ≤ ⌊y - a⌋ + 1) hsm.continuous.continuousOn
      (show y ∈ Icc (φ ⌊y - a⌋) (φ (⌊y - a⌋ + 1)) by
        rw [h1, h2]
        constructor <;> linarith [Int.floor_le (y - a), Int.lt_floor_add_one (y - a)])
    exact ⟨t, ht⟩
  choose d hd hφ using hφd
  exact ⟨(hmono.orderIsoOfSurjective φ hsurj).toHomeomorph, hsm,
    Homeomorph.contDiff_symm_deriv _ (fun t => (hd t).ne') hφ hsm, hmono, hint, h0, h12⟩

/-- **From a tube and a rim to the diffeotopy.**  The middle of the arc `γ` runs along a knot
with tube `Ψ` whose other part lies in `U`, the rest of `γ` meets the tube only behind this part,
and the knot bounds a disc off `X` and `γ` with rim in the tube.  Then an interior diffeotopy
fixing `X` carries `γ` into `U`. -/
theorem exists_isInteriorDiffeotopy_of_rim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [SecondCountableTopology M] (hE : Module.finrank ℝ E = 3) {Ψ : ℝ × ℂ → M}
    (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ p)
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    {X : Set M} (hX : IsClosed X) (hΨX : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → Ψ p ∉ X)
    {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {tb : ℝ} (htb : 0 < tb) (htb1 : tb < 1 / 4)
    (hmid : ∀ t ∈ Icc tb (1 - tb), Ψ (t, 0) = γ t)
    (hlegs : ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < 1 → Ψ (t, ζ) ∈ γ '' (Ico 0 tb ∪ Ioc (1 - tb) 1) →
      (∃ k : ℤ, t + k ∈ Icc (1 - tb) (1 + tb)) ∧ ζ.im = 0 ∧ ζ.re < 0)
    {U : Set M} (hU : IsOpen U) (hUknot : ∀ t ∈ Icc (1 - tb) (1 + tb), Ψ (t, 0) ∈ U)
    (hUlegs : ∀ t ∈ Ico 0 tb ∪ Ioc (1 - tb) 1, γ t ∈ U)
    {α β : ℝ} (hα : α < 1 - tb) (hβ : 1 + tb < β) (hαβ : β < α + 1)
    {F : ℂ → M} (hF : ContinuousOn F (closedBall 0 1))
    (hFX : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∉ X ∧ F z ∉ γ '' Icc 0 1 ∧ ∀ t, F z ≠ Ψ (t, 0))
    {T : ℝ → ℝ} {w : ℝ → ℂ} (hT : Continuous T) (hw : Continuous w)
    (hT1 : ∀ θ, T (θ + 1) = T θ + 1) (hwper : Periodic w 1) (hw1 : ∀ θ, ‖w θ‖ < 1)
    (hrim : ∀ θ, F (turnPoint θ) = Ψ (T θ, w θ)) {p q : ℝ} (hpq : p ≤ q) (hqp : q ≤ p + 1)
    (hreal : ∀ θ ∈ Icc p q, (w θ).im = 0 ∧ 0 < (w θ).re)
    (hone : ∀ θ ∈ Icc p q, T θ ∈ Ioo (β - 1) (α + 1))
    (hout : ∀ θ ∈ Icc q (p + 1), ∀ k : ℤ, T θ + k ∉ Ioo α β) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy J Φ ∧ (∀ u, ∀ x ∈ X, Φ u x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Φ 1 (γ t) ∈ U := by
  -- the reparametrised tube
  obtain ⟨φ, hφ, hφs, hmono, hφk, hφ0, hφ2⟩ := exists_circle_reparam htb htb1
  have hφs1 : ∀ (t : ℝ) (k : ℤ), φ.symm (t + k) = φ.symm t + k := fun t k =>
    φ.symm_apply_eq.2 (by rw [hφk, φ.apply_symm_apply])
  have hφ1 : φ 1 = 1 + tb := by
    have h := hφk 0 1
    rw [Int.cast_one, zero_add, hφ0] at h
    linarith
  set Ψ' : ℝ × ℂ → M := fun x => Ψ (φ x.1, x.2) with hΨ'
  let D : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
    { toEquiv := φ.toEquiv.prodCongr (Equiv.refl ℂ)
      contMDiff_toFun := (hφ.prodMap contDiff_id).contMDiff
      contMDiff_invFun := (hφs.prodMap contDiff_id).contMDiff }
  have hd' : ∀ x : ℝ × ℂ, ‖x.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ' x := fun x hx =>
    IsLocalDiffeomorphAt.comp J M (D.isLocalDiffeomorph x) (hΨd (φ x.1, x.2) hx)
  have hper' : ∀ t v, Ψ' (t + 1, v) = Ψ' (t, v) := fun t v => by
    have h := hφk t 1
    rw [Int.cast_one] at h
    simp only [hΨ', h, hper]
  have hi' : ∀ (t t' : ℝ) (v v' : ℂ), ‖v‖ < 1 → ‖v'‖ < 1 → Ψ' (t, v) = Ψ' (t', v') →
      v = v' ∧ ∃ k : ℤ, t = t' + k := fun t t' v v' hv hv' h => by
    obtain ⟨h1, k, hk⟩ := hΨi _ _ _ _ hv hv' h
    exact ⟨h1, k, φ.injective (by rw [hφk]; exact hk)⟩
  have hc' : ContinuousOn Ψ' {x | ‖x.2‖ < 1} := fun x hx =>
    (hd' x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hlow : ∀ t ∈ Icc (1 / 2 : ℝ) 1, φ t ∈ Icc (1 - tb) (1 + tb) := fun t ht =>
    ⟨hφ2 ▸ hmono.monotone ht.1, hφ1 ▸ hmono.monotone ht.2⟩
  have hj0 : γ tb = Ψ' (0, 0) := by
    rw [← hmid tb ⟨le_rfl, by linarith⟩]
    simp only [hΨ', hφ0]
  have hj2 : γ (1 - tb) = Ψ' (1 / 2, 0) := by
    rw [← hmid _ ⟨by linarith, le_rfl⟩]
    simp only [hΨ', hφ2]
  -- the closed set to be avoided
  set L : Set M := γ '' (Icc 0 tb ∪ Icc (1 - tb) 1) with hL
  have hLsub : Icc 0 tb ∪ Icc (1 - tb) 1 ⊆ Icc (0 : ℝ) 1 :=
    union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))
  have hLc : IsClosed (X ∪ L) :=
    hX.union ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hγ.mono hLsub)).isClosed
  have hLt : ∀ t ζ, ‖ζ‖ < 1 → Ψ' (t, ζ) ∈ X ∪ L →
      (ζ = 0 ∧ ∃ k : ℤ, t + k = 1 / 2 ∨ t + k = 1) ∨
      (∃ k : ℤ, t + k ∈ Icc (1 / 2 : ℝ) 1) ∧ ζ.im = 0 ∧ ζ.re < 0 := by
    intro t ζ hζ h
    rcases h with h | ⟨u, hu, he⟩
    · exact absurd h (hΨX _ hζ)
    · by_cases hleg : u ∈ Ico 0 tb ∪ Ioc (1 - tb) 1
      · obtain ⟨⟨k, hk⟩, h1, h2⟩ := hlegs (φ t) ζ hζ ⟨u, hleg, he⟩
        refine .inr ⟨⟨k, ?_⟩, h1, h2⟩
        rw [← hφk, ← hφ2, ← hφ1] at hk
        exact ⟨hmono.le_iff_le.1 hk.1, hmono.le_iff_le.1 hk.2⟩
      · have : u = tb ∨ u = 1 - tb := by
          rcases hu with hu | hu
          · exact .inl (le_antisymm hu.2 (not_lt.1 fun h' => hleg (.inl ⟨hu.1, h'⟩)))
          · exact .inr (le_antisymm (not_lt.1 fun h' => hleg (.inr ⟨h', hu.2⟩)) hu.1)
        rcases this with rfl | rfl
        · obtain ⟨h0, k, hk⟩ := hi' t 0 ζ 0 hζ (by simp) (he.symm.trans hj0)
          exact .inl ⟨h0, -k + 1, .inr (by push_cast; linarith)⟩
        · obtain ⟨h0, k, hk⟩ := hi' t (1 / 2) ζ 0 hζ (by simp) (he.symm.trans hj2)
          exact .inl ⟨h0, -k, .inl (by push_cast; linarith)⟩
  have hcore : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → t ≠ 1 / 2 → t ≠ 1 → Ψ' (t, 0) ∉ X ∪ L := by
    intro t ht h0 h2 h1 h
    rcases hLt t 0 (by simp) h with ⟨-, k, hk⟩ | ⟨-, -, h3⟩
    · rcases hk with hk | hk
      · obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by
          have h4 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by
            rcases eq_or_lt_of_le ht.2 with e | e
            · exact absurd e h1
            · linarith, by linarith [ht.1]⟩
          exact_mod_cast h4)
        exact h2 (by simpa using hk)
      · have h4 : (0 : ℝ) < k ∧ (k : ℝ) < 1 :=
          ⟨by linarith [lt_of_le_of_ne ht.2 h1], by linarith [lt_of_le_of_ne ht.1 (Ne.symm h0)]⟩
        have h5 : (0 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
        omega
    · simp at h3
  have hFL : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∉ (X ∪ L) ∪ range fun t => Ψ' (t, 0) := by
    rintro z hz ((h | ⟨u, hu, h⟩) | ⟨t, ht⟩)
    · exact (hFX z hz).1 h
    · exact (hFX z hz).2.1 ⟨u, hLsub hu, h⟩
    · exact (hFX z hz).2.2 (φ t) ht.symm
  -- a disc spanning a smooth parallel
  obtain ⟨n, G, hn, hnper, hn1, hside, hG, hGrim, hGX⟩ := exists_parallelDisc
    (X := X ∪ L) (α := φ.symm α) (α' := 1 / 2) (β' := 1) (β := φ.symm β)
    (T := fun θ => φ.symm (T θ)) hper' hc' hi'
    (hmono.lt_iff_lt.1 (by rwa [φ.apply_symm_apply, hφ2])) (by norm_num)
    (hmono.lt_iff_lt.1 (by rwa [φ.apply_symm_apply, hφ1]))
    (hmono.lt_iff_lt.1 (by
      have h := hφk (φ.symm α) 1
      rw [Int.cast_one] at h
      rw [h, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hαβ))
    (fun t ζ hζ h => by
      rcases hLt t ζ hζ h with ⟨rfl, k, hk⟩ | ⟨h1, h2, h3⟩
      · refine ⟨⟨k, ?_⟩, by simp, by simp⟩
        rcases hk with hk | hk <;> rw [hk] <;> norm_num
      · exact ⟨h1, h2, h3.le⟩)
    hF hFL (φ.symm.continuous.comp hT) hw
    (fun θ => by
      have h := hφs1 (T θ) 1
      rw [Int.cast_one] at h
      rw [hT1, h])
    hwper hw1 (fun θ => by simp only [hΨ', φ.apply_symm_apply, hrim]) hpq hqp hreal
    (fun θ hθ => by
      have h1 := hφs1 β (-1)
      have h2 := hφs1 α 1
      push_cast at h1 h2
      constructor
      · rw [show φ.symm β - 1 = φ.symm (β + -1) by linarith, ← hmono.lt_iff_lt,
          φ.apply_symm_apply, φ.apply_symm_apply]
        linarith [(hone θ hθ).1]
      · rw [← h2, ← hmono.lt_iff_lt, φ.apply_symm_apply, φ.apply_symm_apply]
        exact (hone θ hθ).2)
    (fun θ hθ k hk => hout θ hθ k (by
      rw [← hφs1] at hk
      obtain ⟨hk1, hk2⟩ := hk
      rw [← hmono.lt_iff_lt, φ.apply_symm_apply, φ.apply_symm_apply] at hk1 hk2
      exact ⟨hk1, hk2⟩))
  -- push it into the interior
  set K : Set M := range fun t => Ψ' (t, 0)
  have hKc : IsCompact K := by
    have h : Periodic (fun t => Ψ' (t, 0)) 1 := fun t => hper' t 0
    exact h.compact_of_continuous one_ne_zero
      (hc'.comp_continuous (by fun_prop) fun t => by simp)
  have hsph : IsCompact (G '' sphere (0 : ℂ) 1) :=
    (isCompact_sphere _ _).image_of_continuousOn (hG.mono sphere_subset_closedBall)
  have hn2 : ∀ t, ‖((1 / 2 : ℝ) : ℂ) * n t‖ < 1 := fun t => by
    rw [norm_mul, hn1, Complex.norm_real]
    norm_num
  have hint : ∀ x : ℝ × ℂ, ‖x.2‖ < 1 → J.IsInteriorPoint (Ψ' x) := fun x hx =>
    ((hd' x hx).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hsphere : ∀ z ∈ sphere (0 : ℂ) 1, z = turnPoint (turnAngle z) := fun z hz => by
    conv_lhs => rw [← norm_smul_turnPoint_turnAngle z]
    rw [mem_sphere_zero_iff_norm.1 hz, one_smul]
  obtain ⟨P, hPc, hPU, hPint⟩ := ModelWithCorners.exists_push_interior (J := J)
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hG)
    ((hLc.union (hKc.union hsph).isClosed).isOpen_compl) (fun x ⟨⟨z, hz, hzx⟩, hb⟩ h => by
      subst hzx
      rcases h with h | h | ⟨y, hy, he⟩
      · exact (hGX z hz).1 (.inl h)
      · exact (hGX z hz).1 (.inr h)
      · rw [← ModelWithCorners.compl_interior] at hb
        refine hb ?_
        rw [← he, hsphere y hy, hGrim]
        exact hint _ (hn2 _))
  obtain ⟨κ, μ, τ, e, -, -, -, hτ, -, he, hinj, hein, hetube⟩ :=
    exists_tubeDisc_interior (J := J) hE hper' hd' hi' hn hnper hn1 (hLc.union hKc.isClosed)
      hside (hPc.comp_continuousOn hG) (fun z hz => hPint _ (mem_image_of_mem G hz))
      (fun t => by
        rcases hPU (G (turnPoint t)) with h | ⟨h, -⟩
        · rw [comp_apply, h, hGrim]
        · exact absurd (Or.inr (Or.inr ⟨turnPoint t,
            mem_sphere_zero_iff_norm.2 (norm_turnPoint t), rfl⟩)) h)
      (fun z hz h => by
        rcases hPU (G z) with h' | ⟨-, h'⟩
        · rw [comp_apply, h'] at h
          exact (hGX z hz).1 h
        · exact h' (h.elim .inl fun h => .inr (.inl h)))
  have hrimE : ∀ t, e (turnPoint t, 0) = Ψ' (t, 0) := fun t => by
    have h := hetube t 1 0 (by norm_num) (by norm_num) ⟨by linarith, hτ⟩
    rw [one_smul] at h
    rw [h, sub_self, mul_zero, mul_zero]
    exact congrArg (fun v => Ψ' (t, v)) (zero_mul _)
  set W := ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ
  have hec : ContinuousOn e W := fun x hx => (he x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hW0 : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ W := fun z hz =>
    ⟨closedBall_subset_ball (by norm_num) hz, by linarith, hτ⟩
  have hone0 : turnPoint 0 = 1 := by simp [turnPoint]
  have htwo : turnPoint (1 / 2) = -1 := by
    rw [turnPoint, show ((2 * π * (1 / 2) : ℝ) : ℂ) = π by push_cast; ring, Complex.exp_pi_mul_I]
  -- the caps
  obtain ⟨ξ, hξ, hξ1, hcap⟩ : ∃ ξ, 0 < ξ ∧ ξ < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ξ ≤ |z.re| → e (z, 0) ∈ U := by
    have hcont : ContinuousOn (fun z : ℂ => e (z, 0)) (closedBall 0 1) :=
      hec.comp (by fun_prop) hW0
    set B : Set ℂ := closedBall 0 1 ∩ (fun z : ℂ => e (z, 0)) ⁻¹' Uᶜ
    have hB : IsCompact B := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closedBall hU.isClosed_compl) inter_subset_left
    have hlt : ∀ z ∈ B, |z.re| < 1 := by
      intro z hz
      have hn := mem_closedBall_zero_iff.1 hz.1
      refine lt_of_le_of_ne ((Complex.abs_re_le_norm z).trans hn) fun h => hz.2 ?_
      have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg z]
      have him : z.im = 0 := by nlinarith [abs_mul_abs_self z.re]
      rcases eq_or_eq_neg_of_abs_eq h with h' | h'
      · show e (z, 0) ∈ U
        rw [show z = turnPoint 0 from hone0 ▸ Complex.ext (by simp [h']) (by simp [him]), hrimE,
          ← hper', zero_add]
        exact hUknot _ (hlow 1 ⟨by norm_num, le_rfl⟩)
      · show e (z, 0) ∈ U
        rw [show z = turnPoint (1 / 2) from htwo ▸ Complex.ext (by simp [h']) (by simp [him]),
          hrimE]
        exact hUknot _ (hlow _ ⟨le_rfl, by norm_num⟩)
    obtain hBe | hne := B.eq_empty_or_nonempty
    · exact ⟨1 / 2, by norm_num, by norm_num, fun z hz _ => not_not.1 fun h =>
        (eq_empty_iff_forall_notMem.1 hBe z) ⟨hz, h⟩⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hB.exists_isMaxOn hne
        (continuous_abs.comp Complex.continuous_re).continuousOn
      refine ⟨(1 + |z₀.re|) / 2, by positivity, by linarith [hlt z₀ hz₀], fun z hz hle => ?_⟩
      by_contra h
      have h1 : |z.re| ≤ |z₀.re| := hmax (⟨hz, h⟩ : z ∈ B)
      linarith [hlt z₀ hz₀]
  -- the margin of the support
  set A : Set (ℂ × ℝ) := (sphere (0 : ℂ) 1 ∩ {z | |z.re| ≤ (1 + ξ) / 2}) ×ˢ ({0} : Set ℝ)
  have hA : IsCompact A := ((isCompact_sphere (0 : ℂ) 1).inter_right
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)).prod
    isCompact_singleton
  have hO : IsOpen (W ∩ e ⁻¹' (X ∪ L)ᶜ) :=
    hec.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo) hLc.isOpen_compl
  have hAO : A ⊆ W ∩ e ⁻¹' (X ∪ L)ᶜ := by
    rintro ⟨z, s⟩ ⟨⟨hz, hre⟩, rfl⟩
    refine ⟨hW0 z (sphere_subset_closedBall hz), ?_⟩
    set t := Int.fract (turnAngle z)
    have hzt : z = turnPoint t := (hsphere z hz).trans
      (turnPoint_eq_iff.2 ⟨⌊turnAngle z⌋, (Int.fract_add_floor _).symm⟩)
    have hne : ∀ t' : ℝ, |(turnPoint t').re| = 1 → t ≠ t' := fun t' h1 h2 => by
      have h3 : |(turnPoint t').re| ≤ (1 + ξ) / 2 := by rw [← h2, ← hzt]; exact hre
      linarith
    show e (z, 0) ∉ X ∪ L
    rw [hzt, hrimE]
    exact hcore t ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (hne 0 (by simp [hone0]))
      (hne _ (by rw [htwo]; simp)) (Int.fract_lt_one _).ne
  obtain ⟨ν, hν, hνO⟩ := hA.exists_cthickening_subset_open hO hAO
  obtain ⟨Φ, hΦ, hfix, hmove⟩ := exists_isInteriorDiffeotopy_sweep (J := J) hτ he hinj
    (O := U) hξ hξ1 hν (fun t ht => by rw [hrimE]; exact hUknot _ (hlow t ht)) hcap
  have hfix' : ∀ u, ∀ x ∈ X ∪ L, Φ u x = x := by
    intro u x hx
    refine hfix u x ?_
    rintro ⟨⟨z, s⟩, ⟨hzW, hz1, hz2, hz3⟩, rfl⟩
    rcases lt_or_ge ‖z‖ 1 with hlt | hge
    · exact hein (z, s) ⟨mem_ball_zero_iff.2 hlt, hzW.2⟩ (.inl hx)
    · have hpos : 0 < ‖z‖ := by linarith
      have hu1 : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      refine (hνO (mem_cthickening_of_dist_le (z, s) (‖z‖⁻¹ • z, 0) ν A
        ⟨⟨mem_sphere_zero_iff_norm.2 hu1, ?_⟩, rfl⟩ ?_)).2 hx
      · rw [mem_ofPred_eq, Complex.real_smul, Complex.re_ofReal_mul, abs_mul, abs_inv, abs_norm]
        exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hge)).trans hz2.le
      · rw [Prod.dist_eq]
        refine max_le ?_ (by simpa [Real.dist_eq] using hz3.le)
        rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hge)), sub_mul,
          one_mul, inv_mul_cancel₀ hpos.ne']
        change ‖z‖ < 1 + ν at hz1
        linarith
  refine ⟨Φ, hΦ, fun u x hx => hfix' u x (.inl hx), fun t ht => ?_⟩
  by_cases hleg : t ∈ Ico 0 tb ∪ Ioc (1 - tb) 1
  · rw [hfix' 1 (γ t) (.inr ⟨t, hleg.imp (fun h => ⟨h.1, h.2.le⟩) fun h => ⟨h.1.le, h.2⟩, rfl⟩)]
    exact hUlegs t hleg
  · have h1 : tb ≤ t := not_lt.1 fun h => hleg (.inl ⟨ht.1, h⟩)
    have h2 : t ≤ 1 - tb := not_lt.1 fun h => hleg (.inr ⟨h, ht.2⟩)
    have key := hmove (φ.symm t)
      ⟨hmono.le_iff_le.1 (by rwa [hφ0, φ.apply_symm_apply]),
        hmono.le_iff_le.1 (by rwa [hφ2, φ.apply_symm_apply])⟩
    simp only [hrimE, hΨ', φ.apply_symm_apply] at key
    rwa [hmid t ⟨h1, h2⟩] at key

end Skein

end
