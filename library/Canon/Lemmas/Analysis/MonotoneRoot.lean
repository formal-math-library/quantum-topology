/-
The root of a family of strictly increasing functions.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Roots of increasing families

A family of functions of a real variable that increase strictly on an interval, negative at one
end and positive at the other, has one root in the interval.  The root is continuous in the
parameter, and smooth where the family is smooth and has positive derivative at it.

## Main results

* `MonotoneRoot.exists_continuousOn_root`
* `MonotoneRoot.contDiffAt_of_root`
-/

open Set Filter
open scoped ContDiff Manifold Topology

namespace MonotoneRoot

/-- The root of a strictly increasing family is continuous. -/
theorem exists_continuousOn_root {X : Type*} [TopologicalSpace X] {P : Set X} {a b : ℝ}
    (hab : a < b) {f : X → ℝ → ℝ}
    (hcont : ContinuousOn (fun q : X × ℝ => f q.1 q.2) (P ×ˢ Icc a b))
    (hmono : ∀ p ∈ P, StrictMonoOn (f p) (Icc a b))
    (ha : ∀ p ∈ P, f p a < 0) (hb : ∀ p ∈ P, 0 < f p b) :
    ∃ τ : X → ℝ, ContinuousOn τ P ∧
      ∀ p ∈ P, τ p ∈ Ioo a b ∧ ∀ t ∈ Icc a b, f p t = 0 ↔ t = τ p := by
  classical
  have hsec : ∀ p ∈ P, ContinuousOn (f p) (Icc a b) := fun p hp =>
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hp, ht⟩
  have hex : ∀ p, ∃ t, p ∈ P → t ∈ Ioo a b ∧ f p t = 0 := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hab.le (hsec p hp)
        (show (0 : ℝ) ∈ Ioo (f p a) (f p b) from ⟨ha p hp, hb p hp⟩)
      exact ⟨t, fun _ => ⟨ht, ht0⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose τ hτ using hex
  refine ⟨τ, fun p hp => ?_, fun p hp => ⟨(hτ p hp).1, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    obtain ⟨⟨hat, htb⟩, h0⟩ := hτ p hp
    set u := max a (τ p - ε / 2)
    set v := min b (τ p + ε / 2)
    have hu : u ∈ Icc a b := ⟨le_max_left _ _, (max_lt hab (by linarith)).le⟩
    have hv : v ∈ Icc a b := ⟨(lt_min hab (by linarith)).le, min_le_left _ _⟩
    have hfu : f p u < 0 :=
      h0 ▸ hmono p hp hu ⟨hat.le, htb.le⟩ (max_lt hat (by linarith))
    have hfv : 0 < f p v :=
      h0 ▸ hmono p hp ⟨hat.le, htb.le⟩ hv (lt_min htb (by linarith))
    have hl : ∀ {w}, w ∈ Icc a b → ContinuousWithinAt (fun q => f q w) P p := fun {w} hw =>
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun q hq => ⟨hq, hw⟩) p hp
    filter_upwards [(hl hu).eventually (Iio_mem_nhds hfu), (hl hv).eventually (Ioi_mem_nhds hfv),
      self_mem_nhdsWithin] with q hqu hqv hq
    obtain ⟨hqab, hq0⟩ := hτ q hq
    have hq' : τ q ∈ Icc a b := ⟨hqab.1.le, hqab.2.le⟩
    have h1 : u < τ q := (hmono q hq).lt_iff_lt hu hq' |>.1 (hq0 ▸ hqu)
    have h2 : τ q < v := (hmono q hq).lt_iff_lt hq' hv |>.1 (hq0 ▸ hqv)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right a (τ p - ε / 2), min_le_right b (τ p + ε / 2)]
  · exact (hmono p hp).injOn ht ⟨(hτ p hp).1.1.le, (hτ p hp).1.2.le⟩ (h.trans (hτ p hp).2.symm)
  · exact h ▸ (hτ p hp).2

/-- A continuous root is smooth where the family is smooth with derivative not zero. -/
theorem contDiffAt_of_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E × ℝ → ℝ} {τ : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ ∞ f (p, τ p)) (hd : fderiv ℝ f (p, τ p) (0, 1) ≠ 0)
    (hτ : ContinuousAt τ p) (hroot : ∀ᶠ q in 𝓝 p, f (q, τ q) = 0) : ContDiffAt ℝ ∞ τ p := by
  rw [← contMDiffAt_iff_contDiffAt]
  refine Manifold.contMDiffAt_root (F := fun t q => f (q, t)) ?_ ?_ hd hτ hroot
  · have h : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℝ) ∞ (fun q : ℝ × E => (q.2, q.1))
        (τ p, p) := contMDiffAt_snd.prodMk_space contMDiffAt_fst
    exact ContMDiffAt.comp (τ p, p) (g := f) hf.contMDiffAt h
  · exact (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (τ p)
      ((hasDerivAt_const (τ p) p).prodMk (hasDerivAt_id (τ p)))

end MonotoneRoot
