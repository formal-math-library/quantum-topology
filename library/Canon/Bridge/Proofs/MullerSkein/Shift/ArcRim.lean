/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Manifold.KnotTube
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# The rim of a disc in the tube of a knot

A loop near the core of a tube, with a given approximation of its angle, has continuous tube
coordinates.  A disc whose rim lies in the tube, off the core, is extended by a collar in the tube
to a disc spanning a smooth parallel, which is `1` over the interval where the avoided set `X`
meets the tube.

Route: the coordinates are the ones of nearest angle, unique and hence continuous.  For the disc,
the direction of the rim is lifted to an angle `A`; a first annulus turns it, at fixed tube
angle, to `k σ` for a smooth step function `σ` and the number `k` of turns of `A`; a second one
moves the tube angle to that of the parameter and the radius to one half.

## Main results

* `Skein.exists_tubeLift`
* `Skein.exists_parallelDisc`
-/

open scoped ContDiff Topology Real
open Set Metric Filter Canon.Smoothing Function

noncomputable section

namespace Skein

/-- A continuous real function with integer values is constant on a preconnected set. -/
private theorem eq_of_forall_mem_int {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {f : α → ℝ} (hf : ContinuousOn f s)
    (hint : ∀ x ∈ s, ∃ k : ℤ, f x = k) {a b : α} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  suffices h : ∀ {a b}, a ∈ s → b ∈ s → ¬ f a < f b from
    le_antisymm (not_lt.1 (h hb ha)) (not_lt.1 (h ha hb))
  intro a b ha hb hlt
  obtain ⟨i, hi⟩ := hint a ha
  obtain ⟨j, hj⟩ := hint b hb
  rw [hi, hj] at hlt
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i < j by exact_mod_cast hlt)
  obtain ⟨x, hx, hfx⟩ := hs.intermediate_value ha hb hf
    (show (i : ℝ) + 1 / 2 ∈ Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
  obtain ⟨m, hm⟩ := hint x hx
  rw [hm] at hfx
  have h1 : i < m := by exact_mod_cast (show (i : ℝ) < m by linarith)
  have h2 : (m : ℝ) < i + 1 := by linarith
  norm_cast at h2
  omega

/-- A function of degree one commutes with whole turns. -/
private theorem degreeOne_add_int {f : ℝ → ℝ} (hf : ∀ t, f (t + 1) = f t + 1) (t : ℝ) (j : ℤ) :
    f (t + j) = f t + j := by
  have h : Periodic (fun t => f t - t) 1 := fun t => by simp only [hf]; ring
  have h1 := (h.int_mul j) t
  simp only [mul_one] at h1
  linarith

/-- A smooth function of degree one that vanishes on an interval shorter than a turn. -/
private theorem exists_step {a b : ℝ} (hab : a ≤ b) (hb : b < a + 1) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ (t + 1) = σ t + 1) ∧ ∀ t ∈ Icc a b, σ t = 0 := by
  set d := b - a
  have hd : 0 ≤ d ∧ d < 1 := ⟨by simp only [d]; linarith, by simp only [d]; linarith⟩
  let S : ℝ → ℝ := fun x => Real.smoothTransition ((x - (d + (1 - d) / 3)) / ((1 - d) / 3))
  have hS : ContDiff ℝ ∞ S :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hS0 : ∀ x, x ≤ d + (1 - d) / 3 → S x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith [hd.2]))
  have hS1 : ∀ x, d + 2 * (1 - d) / 3 ≤ x → S x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [hd.2])).2 (by linarith))
  let σ : ℝ → ℝ := fun t => ⌊t - a⌋ + S (Int.fract (t - a))
  have hfl : ∀ (t : ℝ) (m : ℤ), (m : ℝ) ≤ t - a → t - a < m + 1 →
      σ t = m + S (t - a - m) := fun t m h1 h2 => by
    have h : ⌊t - a⌋ = m := Int.floor_eq_iff.2 ⟨h1, h2⟩
    simp only [σ, Int.fract, h]
  refine ⟨σ, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · set m := ⌊t - a⌋
    have h1 := Int.floor_le (t - a)
    have h2 := Int.lt_floor_add_one (t - a)
    rcases h1.eq_or_lt with he | hlt
    · refine (contDiffAt_const (c := (m : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show t - (1 - d) / 3 < t by linarith [hd.2])
        (show t < t + (1 - d) / 3 by linarith [hd.2])] with x hx
      rcases lt_or_ge (x - a) m with h | h
      · rw [hfl x (m - 1) (by push_cast; linarith [hx.1, hd.1]) (by push_cast; linarith),
          hS1 _ (by push_cast; linarith [hx.1])]
        push_cast
        ring
      · rw [hfl x m h (by linarith [hx.2, hd.1, hd.2]), hS0 _ (by linarith [hx.2, hd.1]), add_zero]
    · refine ((contDiff_const (c := (m : ℝ))).add (hS.comp ((contDiff_id.sub
          (contDiff_const (c := a))).sub (contDiff_const (c := (m : ℝ)))))).contDiffAt
          |>.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show a + m < t by linarith) (show t < a + (m + 1) by linarith)]
        with x hx
      exact hfl x m (by linarith [hx.1]) (by linarith [hx.2])
  · simp only [σ, show t + 1 - a = t - a + 1 by ring, Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring
  · rw [hfl t 0 (by simpa using ht.1) (by push_cast; linarith [ht.2]), Int.cast_zero, sub_zero,
      zero_add, hS0 _ (by simp only [d]; linarith [ht.2, hd.2])]

/-- A loop in the punctured plane has a continuous angle, which gains whole turns in a period. -/
private theorem exists_turnLift {w : ℝ → ℂ} (hw : Continuous w) (hper : Periodic w 1)
    (hw0 : ∀ θ, w θ ≠ 0) :
    ∃ (A : ℝ → ℝ) (k : ℤ), Continuous A ∧ (∀ θ, ‖w θ‖ • turnPoint (A θ) = w θ) ∧
      ∀ θ, A (θ + 1) = A θ + k := by
  let f : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun θ => ⟨w θ, hw0 θ⟩, hw.subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Complex.isAddQuotientCoveringMap_exp.isCoveringMap.existsUnique_continuousMap_lifts f 0
      (Complex.log (w 0)) (Subtype.ext (Complex.exp_log (hw0 0)))
  have hexp : ∀ θ, Complex.exp (L θ) = w θ := fun θ => congrArg Subtype.val (congrFun hL θ)
  let A : ℝ → ℝ := fun θ => (L θ).im / (2 * π)
  have hAc : Continuous A := (Complex.continuous_im.comp L.continuous).div_const _
  have hA : ∀ θ, ‖w θ‖ • turnPoint (A θ) = w θ := fun θ => by
    rw [← hexp θ, Complex.norm_exp, turnPoint, Complex.real_smul, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    conv_rhs => rw [← Complex.re_add_im (L θ)]
    rw [mul_div_cancel₀ _ (by positivity)]
  have hint : ∀ θ ∈ (univ : Set ℝ), ∃ k : ℤ, A (θ + 1) - A θ = k := fun θ _ => by
    have h := hA (θ + 1)
    rw [hper θ] at h
    obtain ⟨k, hk⟩ := turnPoint_eq_iff.1
      (smul_right_injective ℂ (norm_ne_zero_iff.2 (hw0 θ)) (h.trans (hA θ).symm))
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hint 0 trivial
  refine ⟨A, k, hAc, hA, fun θ => ?_⟩
  have hc : Continuous fun θ => A (θ + 1) - A θ := by fun_prop
  have := eq_of_forall_mem_int isPreconnected_univ hc.continuousOn hint (mem_univ θ) (mem_univ 0)
  linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] {Ψ : ℝ × ℂ → M}

/-- A loop in a tube has continuous coordinates next to a given angle. -/
theorem exists_tubeLift (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨc : ContinuousOn Ψ {p | ‖p.2‖ < 1})
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    {γ : ℝ → M} (hγ : Continuous γ) (hγper : Periodic γ 1) {T₀ : ℝ → ℝ} (hT₀ : Continuous T₀)
    (hT₀1 : ∀ θ, T₀ (θ + 1) = T₀ θ + 1) {r : ℝ} (hr : r < 1)
    (hnear : ∀ θ, ∃ t w, |t - T₀ θ| < 1 / 4 ∧ ‖w‖ ≤ r ∧ Ψ (t, w) = γ θ) :
    ∃ (T : ℝ → ℝ) (w : ℝ → ℂ), Continuous T ∧ Continuous w ∧ (∀ θ, T (θ + 1) = T θ + 1) ∧
      Periodic w 1 ∧ ∀ θ, |T θ - T₀ θ| < 1 / 4 ∧ ‖w θ‖ ≤ r ∧ Ψ (T θ, w θ) = γ θ := by
  choose T w hT hw hTw using hnear
  have huniq : ∀ θ t v, |t - T θ| < 1 → ‖v‖ ≤ r → Ψ (t, v) = γ θ → (t, v) = (T θ, w θ) := by
    intro θ t v ht hv h
    obtain ⟨rfl, k, rfl⟩ := hΨi _ _ _ _ (hv.trans_lt hr) ((hw θ).trans_lt hr)
      (h.trans (hTw θ).symm)
    rw [add_sub_cancel_left, ← Int.cast_abs] at ht
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht)
    rw [Int.cast_zero, add_zero]
  have hcont : Continuous fun θ => (T θ, w θ) := continuous_iff_continuousAt.2 fun θ => by
    refine (((isCompact_closedBall (T₀ θ) (3 / 8)).prod (isCompact_closedBall (0 : ℂ) r))
      ).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · filter_upwards [(hT₀.tendsto θ).eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8))]
        with θ' hθ'
      refine ⟨mem_closedBall.2 ?_, mem_closedBall_zero_iff.2 (hw θ')⟩
      rw [Real.dist_eq] at hθ' ⊢
      have := abs_sub_le (T θ') (T₀ θ') (T₀ θ)
      linarith [hT θ']
    · rintro ⟨t, v⟩ ⟨ht, hv⟩ hclu
      rw [mem_closedBall, Real.dist_eq] at ht
      rw [mem_closedBall_zero_iff] at hv
      refine huniq θ t v ?_ hv ?_
      · have := abs_sub_le t (T₀ θ) (T θ)
        have h' := hT θ
        rw [abs_sub_comm] at h'
        linarith
      · have hΨat : ContinuousAt Ψ (t, v) := hΨc.continuousAt
          ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
            (hv.trans_lt hr))
        have h := hclu.continuousAt_comp hΨat
        rw [show Ψ ∘ (fun θ => (T θ, w θ)) = γ from funext hTw] at h
        exact eq_of_nhds_neBot ((ClusterPt.mono h (hγ.tendsto θ)).neBot)
  have hshift : ∀ θ, (T (θ + 1), w (θ + 1)) = (T θ + 1, w θ) := fun θ => by
    refine (huniq (θ + 1) _ _ ?_ (hw θ) ((hper _ _).trans ((hTw θ).trans (hγper θ).symm))).symm
    have h1 := hT θ
    have h2 := hT (θ + 1)
    rw [hT₀1] at h2
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  exact ⟨T, w, continuous_fst.comp hcont, continuous_snd.comp hcont,
    fun θ => congrArg Prod.fst (hshift θ), fun θ => congrArg Prod.snd (hshift θ),
    fun θ => ⟨hT θ, hw θ, hTw θ⟩⟩

omit [T2Space M] in
/-- A disc with rim in a tube, off the core and off `X`, extends to a disc spanning a smooth
parallel which is on the far side of `X`. -/
theorem exists_parallelDisc (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨc : ContinuousOn Ψ {p | ‖p.2‖ < 1})
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    {X : Set M} {α α' β' β : ℝ} (hα : α < α') (hαβ : α' ≤ β') (hβ : β' < β) (hαβ1 : β < α + 1)
    (hX : ∀ t ζ, ‖ζ‖ < 1 → Ψ (t, ζ) ∈ X →
      (∃ k : ℤ, t + k ∈ Icc α' β') ∧ ζ.im = 0 ∧ ζ.re ≤ 0)
    {F : ℂ → M} (hF : ContinuousOn F (closedBall 0 1))
    (hFX : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∉ X ∪ range fun t => Ψ (t, 0))
    {T : ℝ → ℝ} {w : ℝ → ℂ} (hT : Continuous T) (hw : Continuous w)
    (hT1 : ∀ θ, T (θ + 1) = T θ + 1) (hwper : Periodic w 1) (hw1 : ∀ θ, ‖w θ‖ < 1)
    (hrim : ∀ θ, F (turnPoint θ) = Ψ (T θ, w θ)) {p q : ℝ} (hpq : p ≤ q) (_hqp : q ≤ p + 1)
    (hreal : ∀ θ ∈ Icc p q, (w θ).im = 0 ∧ 0 < (w θ).re)
    (hone : ∀ θ ∈ Icc p q, T θ ∈ Ioo (β - 1) (α + 1))
    (hout : ∀ θ ∈ Icc q (p + 1), ∀ k : ℤ, T θ + k ∉ Ioo α β) :
    ∃ (n : ℝ → ℂ) (G : ℂ → M), ContDiff ℝ ∞ n ∧ Periodic n 1 ∧ (∀ t, ‖n t‖ = 1) ∧
      (∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < 1 → Ψ (t, ζ * n t) ∈ X → ζ.re ≤ 0) ∧
      ContinuousOn G (closedBall 0 1) ∧
      (∀ t, G (turnPoint t) = Ψ (t, ((1 / 2 : ℝ) : ℂ) * n t)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, G z ∉ X ∪ range (fun t => Ψ (t, 0)) ∧
        ((∃ y ∈ closedBall (0 : ℂ) 1, G z = F y) ∨ ∃ t ζ, ‖ζ‖ < 1 ∧ G z = Ψ (t, ζ)) := by
  have hmem : ∀ θ, turnPoint θ ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (norm_turnPoint θ).le
  have hw0 : ∀ θ, w θ ≠ 0 := fun θ h => hFX _ (hmem θ)
    (Or.inr ⟨T θ, by simp only [hrim, h]⟩)
  obtain ⟨A₀, k, hA₀c, hA₀w, hA₀1⟩ := exists_turnLift hw hwper hw0
  have hA₀int : ∀ θ ∈ Icc p q, ∃ m : ℤ, A₀ θ = m := fun θ hθ => by
    obtain ⟨him, hre⟩ := hreal θ hθ
    have hww : w θ = ‖w θ‖ • (1 : ℂ) := by
      have : w θ = ((w θ).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [this, Complex.norm_real, Real.norm_of_nonneg hre.le]
      simp
    have h1 : turnPoint (A₀ θ) = turnPoint 0 := by
      refine smul_right_injective ℂ (norm_ne_zero_iff.2 (hw0 θ)) ((hA₀w θ).trans (hww.trans ?_))
      simp [turnPoint]
    obtain ⟨m, hm⟩ := turnPoint_eq_iff.1 h1
    exact ⟨m, by rw [hm, zero_add]⟩
  obtain ⟨m₀, hm₀⟩ := hA₀int p (left_mem_Icc.2 hpq)
  set A : ℝ → ℝ := fun θ => A₀ θ - m₀ with hAdef
  have hAc : Continuous A := hA₀c.sub continuous_const
  have hA : ∀ θ (j : ℤ), A (θ + j) = A θ + j * k := fun θ j => by
    have h : Periodic (fun θ => A₀ θ - k * θ) 1 := fun θ => by simp only [hA₀1]; ring
    have h1 := (h.int_mul j) θ
    simp only [mul_one] at h1
    simp only [hAdef]
    linarith
  have hAw : ∀ θ, ‖w θ‖ • turnPoint (A θ) = w θ := fun θ => by
    rw [show turnPoint (A θ) = turnPoint (A₀ θ) from
      turnPoint_eq_iff.2 ⟨-m₀, by simp only [hAdef]; push_cast; ring⟩]
    exact hA₀w θ
  have hA0 : ∀ θ ∈ Icc p q, A θ = 0 := fun θ hθ => by
    have := eq_of_forall_mem_int isPreconnected_Icc hA₀c.continuousOn hA₀int hθ
      (left_mem_Icc.2 hpq)
    simp only [hAdef, this, hm₀, sub_self]
  obtain ⟨σ, hσ, hσ1, hσ0⟩ := exists_step hαβ (show β' < α' + 1 by linarith)
  have hσI : ∀ (t : ℝ) (j : ℤ), t + j ∈ Icc α' β' → σ t = -j := fun t j ht => by
    have := hσ0 _ ht
    rw [degreeOne_add_int hσ1] at this
    linarith
  have hper' : ∀ (t : ℝ) (j : ℤ) v, Ψ (t + j, v) = Ψ (t, v) := fun t j v => by
    simpa using ((show Periodic (fun s => Ψ (s, v)) 1 from fun s => hper s v).int_mul j) t
  let n : ℝ → ℂ := fun t => turnPoint (k * σ t)
  let s₁ : ℝ → ℝ := fun ρ => min 1 (3 * ρ - 1)
  let s₂ : ℝ → ℝ := fun ρ => max 0 (3 * ρ - 2)
  let τ : ℝ × ℝ → ℝ := fun x => (1 - s₂ x.1) * T x.2 + s₂ x.1 * x.2
  let rad : ℝ × ℝ → ℝ := fun x => (1 - s₂ x.1) * ‖w x.2‖ + s₂ x.1 / 2
  let ang : ℝ × ℝ → ℝ := fun x => (1 - s₁ x.1) * A x.2 + s₁ x.1 * (k * σ (τ x))
  let ζ : ℝ × ℝ → ℂ := fun x => rad x • turnPoint (ang x)
  let P : ℝ × ℝ → M := fun x => Ψ (τ x, ζ x)
  let G : ℂ → M := fun z => if ‖z‖ ≤ 1 / 3 then F ((3 : ℝ) • z) else P (‖z‖, turnAngle z)
  have hPper : ∀ ρ (θ : ℝ) (j : ℤ), P (ρ, θ + j) = P (ρ, θ) := fun ρ θ j => by
    have hτj : τ (ρ, θ + j) = τ (ρ, θ) + j := by
      simp only [τ, degreeOne_add_int hT1]
      ring
    have hwj : w (θ + j) = w θ := by simpa using (hwper.int_mul j) θ
    have hang : turnPoint (ang (ρ, θ + j)) = turnPoint (ang (ρ, θ)) := by
      refine turnPoint_eq_iff.2 ⟨j * k, ?_⟩
      simp only [ang, hτj, hA, degreeOne_add_int hσ1]
      push_cast
      ring
    simp only [P, ζ, rad, hang, hwj, hτj, hper']
  have hs₂ : ∀ ρ ≤ (1 : ℝ), 0 ≤ s₂ ρ ∧ s₂ ρ ≤ 1 := fun ρ hρ =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hrad : ∀ ρ ≤ (1 : ℝ), ∀ θ, 0 < rad (ρ, θ) ∧ rad (ρ, θ) < 1 := fun ρ hρ θ => by
    obtain ⟨h0, h1⟩ := hs₂ ρ hρ
    have h2 := norm_pos_iff.2 (hw0 θ)
    have h3 := hw1 θ
    simp only [rad]
    rcases h1.eq_or_lt with h | h
    · rw [h]; norm_num
    · constructor
      · nlinarith
      · nlinarith
  have hζ : ∀ ρ ≤ (1 : ℝ), ∀ θ, ‖ζ (ρ, θ)‖ < 1 ∧ ζ (ρ, θ) ≠ 0 := fun ρ hρ θ => by
    obtain ⟨h0, h1⟩ := hrad ρ hρ θ
    have he : ‖ζ (ρ, θ)‖ = rad (ρ, θ) := by
      simp only [ζ, norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg h0.le]
    exact ⟨he ▸ h1, fun h => by rw [h, norm_zero] at he; linarith⟩
  have hPX : ∀ ρ ≤ (1 : ℝ), ∀ θ, P (ρ, θ) ∉ X ∪ range fun t => Ψ (t, 0) := by
    rintro ρ hρ θ (h | ⟨t, ht⟩)
    · obtain ⟨⟨j, hj⟩, him, hre⟩ := hX _ _ (hζ ρ hρ θ).1 h
      have hang : ang (ρ, θ) = ((-j * k : ℤ) : ℝ) := by
        push_cast
        rcases le_or_gt 2 (3 * ρ) with hc | hc
        · have h1 : s₁ ρ = 1 := min_eq_left (by linarith)
          simp only [ang, h1, hσI _ j hj]
          ring
        · have h2 : τ (ρ, θ) = T θ := by
            simp only [τ, s₂, max_eq_left (show 3 * ρ - 2 ≤ 0 by linarith)]
            ring
          rw [h2] at hj
          set i : ℤ := -⌊θ - p⌋ with hi
          have hip : θ + i ∈ Icc p (p + 1) := by
            constructor <;> simp only [hi] <;> push_cast <;>
              linarith [Int.floor_le (θ - p), Int.lt_floor_add_one (θ - p)]
          have hTi : T (θ + i) + ((j - i : ℤ) : ℝ) = T θ + j := by
            rw [degreeOne_add_int hT1]; push_cast; ring
          rcases le_total q (θ + i) with hq | hq
          · exact absurd (show T (θ + i) + ((j - i : ℤ) : ℝ) ∈ Ioo α β from
              hTi ▸ ⟨by linarith [hj.1], by linarith [hj.2]⟩) (hout _ ⟨hq, hip.2⟩ _)
          · have hA' := hA0 _ ⟨hip.1, hq⟩
            rw [hA] at hA'
            have hT' := hone _ ⟨hip.1, hq⟩
            have hji : j - i = 0 := by
              have h1 : ((j - i : ℤ) : ℝ) < 1 := by linarith [hT'.1, hj.2]
              have h2 : ((-1 : ℤ) : ℝ) < ((j - i : ℤ) : ℝ) := by
                rw [Int.cast_neg, Int.cast_one]; linarith [hT'.2, hj.1]
              norm_cast at h1 h2
              omega
            obtain rfl : j = i := by omega
            simp only [ang, h2, hσI _ i hj, show A θ = -(i : ℝ) * k by linarith]
            ring
      have hone' : turnPoint (ang (ρ, θ)) = 1 := by
        rw [hang, turnPoint_eq_iff.2 ⟨-j * k, (zero_add _).symm⟩]
        simp [turnPoint]
      simp only [ζ, hone', Complex.real_smul, mul_one, Complex.ofReal_re] at hre
      linarith [(hrad ρ hρ θ).1]
    · exact (hζ ρ hρ θ).2 (hΨi _ _ _ _ (by simp) (hζ ρ hρ θ).1 ht).1.symm
  refine ⟨n, G, contDiff_turnPoint.comp (contDiff_const.mul hσ),
    fun t => turnPoint_eq_iff.2 ⟨k, by rw [hσ1]; ring⟩, fun t => norm_turnPoint _,
    fun t v hv h => ?_, ?_, fun t => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨j, hj⟩, -, hre⟩ := hX _ _
      (by rw [norm_mul, norm_turnPoint, mul_one]; exact hv) h
    have : n t = 1 := by
      show turnPoint (k * σ t) = 1
      rw [hσI t j hj, turnPoint_eq_iff.2 ⟨-(j * k), show (k : ℝ) * -j = 0 + _ by push_cast; ring⟩]
      simp [turnPoint]
    rwa [this, mul_one] at hre
  · refine continuousOn_closedBall_of_polar ?_
    have hPc : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      have hσc := hσ.continuous
      have htp := contDiff_turnPoint.continuous
      have hs₁c : Continuous s₁ := by simp only [s₁]; fun_prop
      have hs₂c : Continuous s₂ := by simp only [s₂]; fun_prop
      refine hΨc.comp (Continuous.continuousOn ?_) fun x hx => (hζ x.1 hx.1.2 x.2).1
      simp only [τ, ζ, rad, ang]
      fun_prop
    have heq : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G (x.1 • turnPoint x.2) =
        if x.1 ≤ 1 / 3 then F ((3 * x.1) • turnPoint x.2) else P x := by
      rintro ⟨ρ, θ⟩ ⟨⟨hρ0, -⟩, -⟩
      have hn : ‖ρ • turnPoint θ‖ = ρ := by
        rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hρ0]
      simp only [G, hn, smul_smul]
      split_ifs with h
      · rfl
      · obtain ⟨j, hj⟩ := turnAngle_smul_turnPoint (show 0 < ρ by linarith) θ
        rw [hj, hPper]
    refine ContinuousOn.congr (ContinuousOn.if ?_ ?_ ?_) heq
    · rintro ⟨ρ, θ⟩ ⟨-, hx⟩
      have hρ : ρ = 1 / 3 := frontier_le_subset_eq continuous_fst continuous_const hx
      subst hρ
      norm_num [P, ζ, τ, rad, ang, s₁, s₂, hrim]
      rw [← Complex.real_smul, hAw]
    · refine hF.comp (Continuous.continuousOn ?_) fun x hx => ?_
      · exact (continuous_const.mul continuous_fst).smul
          (contDiff_turnPoint.continuous.comp continuous_snd)
      · have h2 : x.1 ≤ 1 / 3 := (isClosed_le continuous_fst continuous_const).closure_eq.subset
            hx.2
        rw [mem_closedBall_zero_iff, norm_smul, norm_turnPoint, mul_one,
          Real.norm_of_nonneg (by linarith [hx.1.1.1])]
        linarith
    · exact hPc.mono inter_subset_left
  · have hn1 : ¬ ‖turnPoint t‖ ≤ 1 / 3 := by rw [norm_turnPoint]; norm_num
    obtain ⟨j, hj⟩ := turnAngle_smul_turnPoint one_pos t
    rw [one_smul] at hj
    simp only [G, if_neg hn1, norm_turnPoint, hj, hPper]
    norm_num [P, ζ, τ, rad, ang, s₁, s₂, n, Complex.real_smul]
  · have hz1 := mem_closedBall_zero_iff.1 hz
    by_cases h : ‖z‖ ≤ 1 / 3
    · have hy : (3 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul]
        norm_num
        linarith
      simp only [G, if_pos h]
      exact ⟨hFX _ hy, Or.inl ⟨_, hy, rfl⟩⟩
    · simp only [G, if_neg h]
      exact ⟨hPX _ hz1 _, Or.inr ⟨_, _, (hζ _ hz1 _).1, rfl⟩⟩

end Skein
