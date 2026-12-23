/-
Comparing sides across a hyperplane in a chart.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Comparing sides across a hyperplane in a chart

In a chart whose first coordinate is `g` the complement of the zero set of `g` near a point has
two pieces, so a function without zeros there has the sign of `g` near the point as soon as it has
it near zeros of `g` arbitrarily close to the point.

## Main results

* `FieldTheoryResults.RTDefect.Agree.of_frequently`.
-/

open Set Filter Topology

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {X : Type*} [TopologicalSpace X]

/-- Near `x` the function `f` is positive exactly where `g` is, off the zero set of `g`. -/
def Agree (f g : X → ℝ) (x : X) : Prop :=
  ∀ᶠ w in 𝓝 x, g w ≠ 0 → (0 < f w ↔ 0 < g w)

/-- Agreement holds at all nearby points. -/
theorem Agree.eventually {f g : X → ℝ} {x : X} (h : Agree f g x) : ∀ᶠ p in 𝓝 x, Agree f g p :=
  eventually_eventually_nhds.2 h

theorem Agree.refl (g : X → ℝ) (x : X) : Agree g g x :=
  Eventually.of_forall fun _ _ => Iff.rfl

variable {n : ℕ} [NeZero n] {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} {g : X → ℝ}

/-- Near every zero of the first coordinate there are points on either side. -/
theorem exists_side_near (hg : ∀ w ∈ φ.source, φ w 0 = g w) {p : X} (hp : p ∈ φ.source)
    (h0 : g p = 0) {s : Set X} (hs : s ∈ 𝓝 p) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ w ∈ s ∩ φ.source, 0 < σ * g w := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), φ p + (σ * ε) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
      φ.target ∧ φ.symm (φ p + (σ * ε) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) ∈ s := by
    have hc : Tendsto (fun ε : ℝ => φ p + (σ * ε) • EuclideanSpace.single (0 : Fin n) (1 : ℝ))
        (𝓝 0) (𝓝 (φ p)) := by
      have : Continuous fun ε : ℝ => φ p + (σ * ε) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
        fun_prop
      simpa using this.tendsto 0
    refine (hc.eventually (φ.open_target.mem_nhds (φ.map_source hp))).and
      ((φ.continuousAt_symm (φ.map_source hp)).tendsto.comp hc ?_)
    rwa [φ.left_inv hp]
  obtain ⟨ε, ⟨hεt, hεs⟩, hε⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  refine ⟨_, ⟨hεs, φ.map_target hεt⟩, ?_⟩
  rw [← hg _ (φ.map_target hεt), φ.right_inv hεt]
  have h0' : φ p 0 = 0 := (hg p hp).trans h0
  have hε' : (0 : ℝ) < ε := hε
  rcases hσ with rfl | rfl <;> simp [h0', hε']

/-- A function without zeros off the hyperplane that has the sign of the first coordinate near
zeros arbitrarily close to a point has it near the point. -/
theorem Agree.of_frequently (hg : ∀ w ∈ φ.source, φ w 0 = g w) {x : X} (hx : x ∈ φ.source)
    {f : X → ℝ} {V : Set X} (hV : V ∈ 𝓝 x) (hf : ContinuousOn f V)
    (hne : ∀ w ∈ V, g w ≠ 0 → f w ≠ 0) (hfr : ∃ᶠ p in 𝓝 x, g p = 0 ∧ Agree f g p) :
    Agree f g x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds
    (φ.map_source hx)) ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
      (by rw [φ.left_inv hx]; exact hV)))
  set B := Metric.ball (φ x) ε
  have hB : φ.source ∩ φ ⁻¹' B ∈ 𝓝 x :=
    inter_mem (φ.open_source.mem_nhds hx) ((φ.continuousAt hx).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hε))
  have hsign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ w ∈ φ.source, φ w ∈ B → 0 < σ * g w → 0 < σ * f w := by
    intro σ hσ w hw hwB hwg
    obtain ⟨p, ⟨hp0, hpa⟩, hps, hpB⟩ := (hfr.and_eventually hB).exists
    have hBp : φ.source ∩ φ ⁻¹' B ∈ 𝓝 p :=
      (φ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hps, hpB⟩
    obtain ⟨w₀, ⟨⟨hw₀B, hw₀⟩, hw₀s⟩, hw₀g⟩ := exists_side_near hg hps hp0
      (inter_mem hBp hpa) σ hσ
    have hf₀ : 0 < σ * f w₀ := by
      have hv : w₀ ∈ V := by
        have := (hball hw₀B.2).2
        rwa [mem_preimage, φ.left_inv hw₀B.1] at this
      have hgne : g w₀ ≠ 0 := fun h => by simp [h] at hw₀g
      have hiff := hw₀ hgne
      rcases hσ with rfl | rfl
      · simpa using hiff.2 (by simpa using hw₀g)
      · have : ¬0 < f w₀ := fun h => by
          have := hiff.1 h
          linarith
        have := hne w₀ hv hgne
        simp only [neg_mul, one_mul, neg_pos]
        exact lt_of_le_of_ne (not_lt.1 ‹¬0 < f w₀›) this
    set H := {v : EuclideanSpace ℝ (Fin n) | v ∈ B ∧ 0 < σ * v 0}
    have hH : IsPreconnected H :=
      ((convex_ball (φ x) ε).inter (convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin n) =>
        σ * v 0) ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩ 0)).isPreconnected
    have hmaps : MapsTo φ.symm H V := fun v hv => (hball hv.1).2
    have hcont : ContinuousOn (fun v => σ * f (φ.symm v)) H :=
      continuousOn_const.mul (hf.comp (φ.continuousOn_symm.mono fun v hv => (hball hv.1).1) hmaps)
    have hnz : ∀ v ∈ H, σ * f (φ.symm v) ≠ 0 := fun v hv => by
      refine mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (hne _ (hmaps hv) fun h => ?_)
      have := hv.2
      rw [← φ.right_inv (hball hv.1).1, hg _ (φ.map_target (hball hv.1).1), h, mul_zero] at this
      exact lt_irrefl _ this
    have h₁ : φ w ∈ H := ⟨hwB, by rwa [hg w hw]⟩
    have h₀ : φ w₀ ∈ H := ⟨hw₀B.2, by rwa [hg w₀ hw₀B.1]⟩
    rw [← φ.left_inv hw]
    by_contra hneg
    obtain ⟨v, hv, hv0⟩ := hH.intermediate_value h₁ h₀ hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hneg, by rw [φ.left_inv hw₀B.1]; exact hf₀.le⟩)
    exact hnz v hv hv0
  filter_upwards [hB] with w ⟨hw, hwB⟩ hgw
  rcases lt_or_gt_of_ne hgw with h | h
  · have := hsign (-1) (.inr rfl) w hw hwB (by linarith)
    exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' h.asymm⟩
  · have := hsign 1 (.inl rfl) w hw hwB (by linarith)
    exact iff_of_true (by linarith) h

end FieldTheoryResults.RTDefect
