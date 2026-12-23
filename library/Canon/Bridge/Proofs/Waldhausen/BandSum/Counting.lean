/-
Crossings of a band beside arcs.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Pieces
import Canon.Bridge.Proofs.Waldhausen.BandSum.Sides
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Crossings of a band beside arcs

A band that runs along a parallel and is elsewhere off a core crosses that core as the parallel
does; the crossings of two cores are counted on a period.

## Main results

* `WaldhausenSphere.Band.isTransverse_and_ncard`: the crossings of such a band.
* `WaldhausenSphere.Band.ncard_inter_core`: counting on a period.
* `WaldhausenSphere.Band.Tube.deriv_radial_eq`: slopes in the tubes of a band turned around.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere.Band

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- Points of one parallel with parameters less than a period apart differ. -/
theorem eq_of_strip_eq (a : Band h) {e y y' : ℝ} (he : |e| < Real.log 2)
    (h : a.strip (e, y) = a.strip (e, y')) (h₁ : y - 1 < y') (h₂ : y' < y + 1) : y = y' := by
  obtain ⟨-, n, hn⟩ := (a.strip_eq_strip_iff (p := (e, y)) (q := (e, y')) he he).1 h
  dsimp only at hn
  have b1 : (n : ℝ) < 1 := by linarith
  have b2 : (-1 : ℝ) < n := by linarith
  have b1' : n < 1 := by exact_mod_cast b1
  have b2' : -1 < n := by exact_mod_cast b2
  rw [hn, show n = 0 by omega, Int.cast_zero, add_zero]

/-- The crossings of a core with another are counted on a period. -/
theorem ncard_inter_core (a k : Band h) (y₀ : ℝ) {S : Set ℝ} (hS : S ⊆ Ico y₀ (y₀ + 1))
    (hk : ∀ y ∈ Ico y₀ (y₀ + 1), a.strip (0, y) ∈ k.core ↔ y ∈ S) :
    (k.core ∩ a.core).ncard = S.ncard := by
  have hl : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have he : k.core ∩ a.core = (fun y => a.strip (0, y)) '' S := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨y, rfl⟩ : x ∈ range fun y : ℝ => a.strip (0, y) := a.range_strip_zero ▸ hx.2
      have hy : y₀ + Int.fract (y - y₀) ∈ Ico y₀ (y₀ + 1) :=
        ⟨by linarith [Int.fract_nonneg (y - y₀)], by linarith [Int.fract_lt_one (y - y₀)]⟩
      have heq : a.strip (0, y) = a.strip (0, y₀ + Int.fract (y - y₀)) := by
        have := a.strip_add_int 0 (y₀ + Int.fract (y - y₀)) ⌊y - y₀⌋
        rwa [add_assoc, Int.fract_add_floor, add_sub_cancel] at this
      exact ⟨_, (hk _ hy).1 (heq ▸ hx.1), heq.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hk y (hS hy)).2 hy, a.range_strip_zero ▸ mem_range_self y⟩
  rw [he, InjOn.ncard_image]
  exact fun y hy y' hy' h => a.eq_of_strip_eq hl h (by linarith [(hS hy).2, (hS hy').1])
    (by linarith [(hS hy).1, (hS hy').2])

/-- **Crossings of a band beside arcs.** If the core of `l` consists of a stretch of a parallel of
the core of `a`, which crosses that of `k` transversely, and of points off the latter, then it
crosses that of `k` transversely and as often as the stretch does. -/
theorem isTransverse_and_ncard [IsManifold (𝓡 3) ∞ N] (a k l : Band h) (T : k.Tube) {e u v : ℝ}
    (huv : v < u + 1) (he : |e| < Real.log 2) {R : Set N} (hR : Disjoint R k.core)
    (hsub : (fun y => a.strip (e, y)) '' Icc u v ⊆ l.core)
    (hcore : l.core ⊆ (fun y => a.strip (e, y)) '' Icc u v ∪ R)
    (hvel : ∀ y ∈ Icc u v, ∀ t, l.strip (0, t) = a.strip (e, y) → ∃ κ : ℝ, κ ≠ 0 ∧
      curveVelocity (fun s => l.strip (0, s)) t = κ • curveVelocity (fun s => a.strip (e, s)) y)
    (hlev : ∀ y ∈ Icc u v, a.strip (e, y) ∈ k.core →
      a.strip (e, y) ∈ T.dom ∧ deriv (fun s => T.radial (a.strip (e, s))) y ≠ 0) :
    k.IsTransverse l ∧
      (k.core ∩ l.core).ncard = {y ∈ Icc u v | a.strip (e, y) ∈ k.core}.ncard := by
  refine ⟨isTransverse_iff_strip.2 fun s t heq => ?_, ?_⟩
  · have hk : k.strip (0, s) ∈ k.core := k.range_strip_zero ▸ mem_range_self s
    have hl : k.strip (0, s) ∈ l.core := heq ▸ l.range_strip_zero ▸ mem_range_self t
    rcases hcore hl with ⟨y, hy, hye⟩ | h
    swap
    · exact absurd hk (Set.disjoint_left.1 hR h)
    obtain ⟨hd, hne⟩ := hlev y hy (by rw [show a.strip (e, y) = _ from hye]; exact hk)
    obtain ⟨κ, hκ, hκv⟩ := hvel y hy t (heq.symm.trans hye.symm)
    have hw : |((0 : ℝ), s).1| < T.width := by simpa using T.width_pos
    have hc₂ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => a.strip (e, s)) y :=
      a.contMDiffAt_strip_line he (g := fun s => s) contDiffAt_id
    have hli := linearIndependent_of_mfderiv (F := T.radial) (v₁ := 0)
      (v₂ := deriv (fun s => T.radial (a.strip (e, s))) y)
      ((k.contMDiffAt_strip_line (T.abs_lt_log hw) (g := fun s => s) (t := s)
        contDiffAt_id).mdifferentiableAt (by simp))
      (hc₂.mdifferentiableAt (by simp)) hye.symm
      ((T.contMDiffAt_radial (T.strip_mem hw).1).mdifferentiableAt (by simp))
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun u =>
        (T.strip_mem (p := (0, u)) (by simpa using T.width_pos)).2))
      ((T.contDiffAt_radial_strip he (g := fun s => s) contDiffAt_id hd).differentiableAt
        (by simp)).hasDerivAt rfl hne
      (k.curveVelocity_strip_ne_zero (p := (0, s)) (T.abs_lt_log hw))
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro x z hxz
    rw [hκv, smul_smul] at hxz
    obtain ⟨h1, h2⟩ := hli x (z * κ) hxz
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hκ⟩
  · have hset : k.core ∩ l.core =
        (fun y => a.strip (e, y)) '' {y ∈ Icc u v | a.strip (e, y) ∈ k.core} := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · rcases hcore hx.2 with ⟨y, hy, rfl⟩ | h
        · exact ⟨y, ⟨hy, hx.1⟩, rfl⟩
        · exact absurd hx.1 (Set.disjoint_left.1 hR h)
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨hy.2, hsub ⟨y, hy.1, rfl⟩⟩
    rw [hset, InjOn.ncard_image]
    exact fun y hy y' hy' h => a.eq_of_strip_eq he h (by linarith [hy.1.2, hy'.1.1])
      (by linarith [hy.1.1, hy'.1.2])

namespace Tube

/-- Slopes in the tubes of a band and of it turned around agree up to the sign of the turn. -/
theorem deriv_radial_eq {a g g' : Band h} (T : g.Tube) (T' : g'.Tube) {σ τ : ℝ}
    (hg : ∀ p : ℝ × ℝ, g'.strip (σ * p.1, τ * p.2) = g.strip p) {y : ℝ}
    (hy : a.strip (0, y) ∈ g.core) :
    a.strip (0, y) ∈ T'.dom ∧ deriv (fun u => T'.radial (a.strip (0, u))) y =
      σ * deriv (fun u => T.radial (a.strip (0, u))) y := by
  have hl : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hev := (a.contMDiffAt_strip_line hl (g := fun u => u) (t := y)
    contDiffAt_id).continuousAt.eventually (T.eventually_radial_eq T' hg hy)
  have hev' : (fun u => T'.radial (a.strip (0, u))) =ᶠ[𝓝 y]
      fun u => σ * T.radial (a.strip (0, u)) :=
    hev.mono fun u hu => (hu (a.map_strip (p := (0, u)) hl)).2
  exact ⟨(hev.self_of_nhds (a.map_strip (p := (0, y)) hl)).1, by
    rw [hev'.deriv_eq, deriv_const_mul_field]⟩

/-- A crossing passed from or to the positive side has the corresponding slope. -/
theorem slope_of_eventually_posSide [IsManifold (𝓡 3) ∞ N] {a g : Band h} (T : a.Tube)
    (hag : a.IsTransverse g) {y v : ℝ} (heq : a.strip (0, y) = g.strip (0, v)) :
    ((∀ᶠ u in 𝓝[>] v, g.strip (0, u) ∈ a.posSide) →
        0 < deriv (fun u => T.radial (g.strip (0, u))) v) ∧
      ((∀ᶠ u in 𝓝[<] v, g.strip (0, u) ∈ a.posSide) →
        deriv (fun u => T.radial (g.strip (0, u))) v < 0) := by
  have hl : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  obtain ⟨hdiff, hne⟩ := T.deriv_radial_ne_zero hag heq
  have hd : g.strip (0, v) ∈ T.dom ∧ T.radial (g.strip (0, v)) = 0 :=
    heq ▸ T.strip_mem (p := (0, y)) (by simpa using T.width_pos)
  have hdom : ∀ᶠ u in 𝓝 v, g.strip (0, u) ∈ T.dom :=
    (g.contMDiffAt_strip_line hl (g := fun u => u) (t := v)
      contDiffAt_id).continuousAt.eventually_mem (T.isOpen_dom.mem_nhds hd.1)
  have hpos : ∀ u, g.strip (0, u) ∈ T.dom → g.strip (0, u) ∈ a.posSide →
      0 < T.radial (g.strip (0, u)) := fun u h1 h2 =>
    (T.mem_posSide_iff h1 (g.map_strip (p := (0, u)) hl)).1 h2
  constructor <;> intro hside <;> refine lt_of_le_of_ne ?_ (by first | exact hne.symm | exact hne)
  · by_contra hlt
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := ((eventually_nhdsWithin_sign_eq_of_deriv_neg
      (lt_of_not_ge hlt) hd.2).filter_mono nhdsWithin_le_nhds |>.and (hside.and
        ((hdom.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    rw [sign_pos (hpos u hu3 hu2), sign_neg (sub_neg.2 hu4)] at hu1
    exact absurd hu1 (by decide)
  · by_contra hlt
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := ((eventually_nhdsWithin_sign_eq_of_deriv_pos
      (lt_of_not_ge hlt) hd.2).filter_mono nhdsWithin_le_nhds |>.and (hside.and
        ((hdom.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    rw [sign_pos (hpos u hu3 hu2), sign_neg (sub_neg.2 hu4)] at hu1
    exact absurd hu1 (by decide)

end Tube

end WaldhausenSphere.Band
