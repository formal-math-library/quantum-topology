import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Stretching a gap over the real line

The gap between two intervals of the real line, which move with a parameter, is squeezed into a
bounded interval by the arctangent. Here its inverse there, the tangent, is continued smoothly to
the whole line, with values in the two intervals outside the gap.

## Main results

* `HigherBord.DualPoint.exists_stretch`: the continuation.
-/

open Filter Topology Set Real
open scoped ContDiff Manifold

namespace HigherBord.DualPoint

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {a₀ b₀ a₁ b₁ : W → ℝ} {S : Set W}

/-- **Stretching a gap.** For two intervals `(a₀, b₀)` and `(a₁, b₁)`, the first not behind the
second, that depend on a parameter in a closed set, a smooth function of a real number `v` and the
parameter is the tangent of `v` as long as that lies between `b₀` and `a₁`, and has values in the
first interval before and in the second one afterwards. -/
theorem exists_stretch (hS : IsClosed S) (ca₀ : Continuous a₀) (cb₀ : Continuous b₀)
    (ca₁ : Continuous a₁) (cb₁ : Continuous b₁) (h₀ : ∀ s ∈ S, a₀ s < b₀ s)
    (h₁ : ∀ s ∈ S, a₁ s < b₁ s) (ha : ∀ s ∈ S, a₀ s ≤ a₁ s) (hb : ∀ s ∈ S, b₀ s ≤ b₁ s) :
    ∃ κ : ℝ × W → ℝ, ContDiff ℝ ∞ κ ∧ ∀ v, ∀ s ∈ S,
      (v < arctan (b₀ s) → κ (v, s) ∈ Ioo (a₀ s) (b₀ s)) ∧
      (arctan (a₁ s) < v → κ (v, s) ∈ Ioo (a₁ s) (b₁ s)) ∧
      (arctan (b₀ s) ≤ v → v ≤ arctan (a₁ s) → κ (v, s) = tan v) := by
  let t : ℝ × W → Set ℝ := fun q => {x | q.2 ∈ S →
    (q.1 < arctan (b₀ q.2) → x ∈ Ioo (a₀ q.2) (b₀ q.2)) ∧
    (arctan (a₁ q.2) < q.1 → x ∈ Ioo (a₁ q.2) (b₁ q.2)) ∧
    (arctan (b₀ q.2) ≤ q.1 → q.1 ≤ arctan (a₁ q.2) → x = tan q.1)}
  have ht : ∀ q, Convex ℝ (t q) := fun q => Set.OrdConnected.convex
    ⟨fun x hx y hy z hz hq => ⟨fun h => ordConnected_Ioo.out ((hx hq).1 h) ((hy hq).1 h) hz,
      fun h => ordConnected_Ioo.out ((hx hq).2.1 h) ((hy hq).2.1 h) hz, fun h h' =>
        le_antisymm (hz.2.trans ((hy hq).2.2 h h').le) (((hx hq).2.2 h h').ge.trans hz.1)⟩⟩
  have lt : ∀ {f g : W → ℝ} {q : ℝ × W}, Continuous f → Continuous g → f q.2 < g q.2 →
      ∀ᶠ p in 𝓝 q, f p.2 < g p.2 := fun hf hg h =>
    (hf.comp continuous_snd).continuousAt.eventually_lt (hg.comp continuous_snd).continuousAt h
  have left : ∀ {f : W → ℝ} {q : ℝ × W}, Continuous f → q.1 < arctan (f q.2) →
      ∀ᶠ p in 𝓝 q, p.1 < arctan (f p.2) := fun hf h =>
    continuous_fst.continuousAt.eventually_lt
      (continuous_arctan.comp (hf.comp continuous_snd)).continuousAt h
  have right : ∀ {f : W → ℝ} {q : ℝ × W}, Continuous f → arctan (f q.2) < q.1 →
      ∀ᶠ p in 𝓝 q, arctan (f p.2) < p.1 := fun hf h =>
    (continuous_arctan.comp (hf.comp continuous_snd)).continuousAt.eventually_lt
      continuous_fst.continuousAt h
  suffices key : ∀ q, ∃ U ∈ 𝓝 q, ∃ g : ℝ × W → ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × W) 𝓘(ℝ, ℝ) ∞ g U ∧ ∀ p ∈ U, g p ∈ t p by
    obtain ⟨κ, hκ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, ℝ × W) ht key
    exact ⟨κ, κ.contMDiff.contDiff, fun v s hs => hκ (v, s) hs⟩
  intro q
  have const : (∃ x, ∀ᶠ p in 𝓝 q, x ∈ t p) → ∃ U ∈ 𝓝 q, ∃ g : ℝ × W → ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × W) 𝓘(ℝ, ℝ) ∞ g U ∧ ∀ p ∈ U, g p ∈ t p := fun ⟨x, hx⟩ =>
    ⟨_, hx, fun _ => x, contMDiffOn_const, fun _ => id⟩
  by_cases hq : q.2 ∈ S
  swap
  · exact const ⟨0, (continuous_snd.continuousAt.eventually (hS.isOpen_compl.mem_nhds hq)).mono
      fun p hp h => absurd h hp⟩
  by_cases h : a₁ q.2 < b₀ q.2
  · obtain ⟨x, hx₁, hx₂⟩ := exists_between h
    refine const ⟨x, ?_⟩
    filter_upwards [lt ca₁ continuous_const hx₁, lt continuous_const cb₀ hx₂] with p h₁ h₂ hp
    refine ⟨fun _ => ⟨(ha _ hp).trans_lt h₁, h₂⟩, fun _ => ⟨h₁, h₂.trans_le (hb _ hp)⟩,
      fun h₃ h₄ => ?_⟩
    exact absurd (h₃.trans h₄) (not_le.2 (arctan_strictMono (h₁.trans h₂)))
  rw [not_lt] at h
  by_cases hl : q.1 < arctan (b₀ q.2)
  · obtain ⟨x, hx₁, hx₂⟩ := exists_between (h₀ _ hq)
    refine const ⟨x, ?_⟩
    filter_upwards [lt ca₀ continuous_const hx₁, lt continuous_const cb₀ hx₂, left cb₀ hl,
      left ca₁ (hl.trans_le (arctan_strictMono.monotone h))] with p h₁ h₂ h₃ h₄ hp
    exact ⟨fun _ => ⟨h₁, h₂⟩, fun h₅ => absurd h₅ h₄.not_gt, fun h₅ => absurd h₃ h₅.not_gt⟩
  by_cases hr : arctan (a₁ q.2) < q.1
  · obtain ⟨x, hx₁, hx₂⟩ := exists_between (h₁ _ hq)
    refine const ⟨x, ?_⟩
    filter_upwards [lt ca₁ continuous_const hx₁, lt continuous_const cb₁ hx₂, right ca₁ hr,
      right cb₀ ((arctan_strictMono.monotone h).trans_lt hr)] with p h₁ h₂ h₃ h₄ hp
    exact ⟨fun h₅ => absurd h₅ h₄.not_gt, fun _ => ⟨h₁, h₂⟩, fun _ h₅ => absurd h₃ h₅.not_gt⟩
  rw [not_lt] at hl hr
  refine ⟨_, (right ca₀ ((arctan_strictMono (h₀ _ hq)).trans_le hl)).and
    (left cb₁ (hr.trans_lt (arctan_strictMono (h₁ _ hq)))), fun p => tan p.1, ?_, ?_⟩
  · refine contMDiffOn_iff_contDiffOn.2 fun p hp => ContDiffAt.contDiffWithinAt ?_
    refine (contDiffAt_tan.2 (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne').comp p contDiffAt_fst
    · exact (neg_pi_div_two_lt_arctan _).trans hp.1
    · exact hp.2.trans (arctan_lt_pi_div_two _)
  · rintro p ⟨h₃, h₄⟩ hp
    have hp' : arctan (tan p.1) = p.1 := arctan_tan ((neg_pi_div_two_lt_arctan _).trans h₃)
      (h₄.trans (arctan_lt_pi_div_two _))
    have h₅ : a₀ p.2 < tan p.1 := arctan_strictMono.lt_iff_lt.1 (hp'.symm ▸ h₃)
    have h₆ : tan p.1 < b₁ p.2 := arctan_strictMono.lt_iff_lt.1 (hp'.symm ▸ h₄)
    exact ⟨fun h => ⟨h₅, arctan_strictMono.lt_iff_lt.1 (hp'.symm ▸ h)⟩,
      fun h => ⟨arctan_strictMono.lt_iff_lt.1 (hp'.symm ▸ h), h₆⟩, fun _ _ => rfl⟩

end HigherBord.DualPoint
