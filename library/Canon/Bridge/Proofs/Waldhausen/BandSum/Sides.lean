/-
The sides of the core of a band.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Persistence
import Canon.Bridge.Proofs.Waldhausen.BandSum.Symmetry

/-!
# Sides of a core

Near its core the two sides of a band are where the radius of a tube is positive or negative.

## Main definitions

* `WaldhausenSphere.Band.posSide`: the side of positive radius.

## Main results

* `WaldhausenSphere.Band.Tube.eventually_radial_eq`: radii of a band and of it turned around.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere.Band

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The side of the core on which the radius is positive. -/
def posSide (a : Band h) : Set N := a.toFun '' {z | ‖z‖ ∈ Ioo (1 : ℝ) 2}

/-- A parallel at a positive level is on the positive side. -/
theorem strip_mem_posSide (a : Band h) {p : ℝ × ℝ} (hp : 0 < p.1) (hp' : p.1 < Real.log 2) :
    a.strip p ∈ a.posSide := by
  refine ⟨_, ?_, rfl⟩
  show ‖Complex.exp (stripCoord p)‖ ∈ Ioo (1 : ℝ) 2
  rw [Complex.norm_exp, stripCoord_re]
  exact ⟨Real.one_lt_exp_iff.2 hp, (Real.exp_lt_exp.2 hp').trans_eq (Real.exp_log two_pos)⟩

/-- A point of the positive side is off the core. -/
theorem disjoint_posSide_core (a : Band h) : Disjoint a.posSide a.core := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have hw' := mem_sphere_zero_iff_norm.1 hw
  have := a.injOn (norm_mem hw') ⟨lt_trans (by norm_num) hz.1, hz.2⟩ hwz
  rw [this] at hw'
  exact hz.1.ne' hw'

/-- The positive sides of a band and of it turned inside out are disjoint. -/
theorem disjoint_posSide_flip (a : Band h) : Disjoint a.posSide a.flip.posSide := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have hw1 : 1 < ‖w‖ := hw.1
  have hn : ‖(starRingEnd ℂ w)⁻¹‖ = ‖w‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
  have := a.injOn (x₁ := (starRingEnd ℂ w)⁻¹) (by
    show ‖(starRingEnd ℂ w)⁻¹‖ ∈ Ioo (1 / 2 : ℝ) 2
    rw [hn, one_div]
    exact ⟨(inv_lt_inv₀ two_pos (by linarith)).2 hw.2,
      lt_trans (inv_lt_one_of_one_lt₀ hw1) one_lt_two⟩)
    ⟨lt_trans (by norm_num) hz.1, hz.2⟩ hwz
  rw [← this] at hz
  exact (hz.1.trans_eq hn).not_ge (inv_le_one_of_one_le₀ hw1.le)

/-- Reversing the direction keeps the positive side. -/
theorem posSide_reverse (a : Band h) : a.reverse.posSide = a.posSide := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨z, hz, rfl⟩ <;>
    refine ⟨starRingEnd ℂ z, show ‖starRingEnd ℂ z‖ ∈ Ioo (1 : ℝ) 2 by rwa [Complex.norm_conj], ?_⟩
  · rfl
  · show a.toFun (starRingEnd ℂ (starRingEnd ℂ z)) = a.toFun z
    rw [Complex.conj_conj]

namespace Tube

variable {a : Band h} (T : a.Tube)

/-- In a tube the positive side is where the radius is positive. -/
theorem mem_posSide_iff {x : N} (hx : x ∈ T.dom) (h0 : h x = 0) :
    x ∈ a.posSide ↔ 0 < T.radial x := by
  have hr := (T.abs_radial_lt hx).2
  refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun hpos => ?_⟩
  · rw [← T.strip_angle hx h0 0] at hzx
    have := a.injOn (x₂ := Complex.exp (stripCoord (T.radial x, T.angle 0 x)))
      ⟨lt_trans (by norm_num) hz.1, hz.2⟩ (Band.exp_stripCoord_mem (T.abs_lt_log hr)) hzx
    rw [this] at hz
    have h1 : 1 < ‖Complex.exp (stripCoord (T.radial x, T.angle 0 x))‖ := hz.1
    rwa [Complex.norm_exp, stripCoord_re, Real.one_lt_exp_iff] at h1
  · rw [← T.strip_angle hx h0 0]
    exact a.strip_mem_posSide hpos ((le_abs_self _).trans_lt (T.abs_lt_log hr))

/-- Tubes of a band and of it turned around read radii alike near the core, up to the sign of the
turn. -/
theorem eventually_radial_eq {b : Band h} (T' : b.Tube) {σ τ : ℝ}
    (hb : ∀ p : ℝ × ℝ, b.strip (σ * p.1, τ * p.2) = a.strip p) {x : N} (hx : x ∈ a.core) :
    ∀ᶠ y in 𝓝 x, h y = 0 → y ∈ T'.dom ∧ T'.radial y = σ * T.radial y := by
  obtain ⟨hd, hr⟩ := (T.mem_core_iff (a.core_subset hx)).1 hx
  have ht : Tendsto (fun y => |σ * T.radial y|) (𝓝 x) (𝓝 0) := by
    simpa [hr] using (((T.contMDiffAt_radial hd).continuousAt.tendsto).const_mul σ).abs
  filter_upwards [T.isOpen_dom.mem_nhds hd, ht.eventually_lt_const T'.width_pos] with y hy hy' h0
  have h1 := T'.strip_mem (p := (σ * T.radial y, τ * T.angle 0 y)) hy'
  rwa [hb (T.radial y, T.angle 0 y), T.strip_angle hy h0 0] at h1

end Tube

end WaldhausenSphere.Band
