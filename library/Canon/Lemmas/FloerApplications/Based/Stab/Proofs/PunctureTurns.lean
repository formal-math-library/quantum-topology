/-
Lemmas only: a map to the circle of a punctured surface that turns once along a circle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SideRatio
import Canon.Lemmas.KnotFloer.GenusDetection.PunctureJoin
import Canon.Lemmas.Topology.CircleDegree

/-!
# A map to the circle that turns once along a circle

The argument of the ratio of the forms of two points beside a circle turns once along it.  If every
point off the circle is joined off it to one of finitely many punctures, the two points can be
pushed into punctures without changing the map on the circle.

## Main results

* `FarFloer.Based.OneCircle.exists_circleMap_turn`: the map.
-/

open Set Filter Topology Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based.OneCircle

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A map that turns once.**  Off punctures that meet every part of the complement of a circle
some map to the circle has degree one on it. -/
theorem exists_circleMap_turn {c : Circle → S} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ))
    (hv : velocity c (Circle.exp 0) ≠ 0) {P : Set S} (hcont : Continuous c)
    (hcP : ∀ z, c z ∈ Pᶜ)
    (hjoin : ∀ q ∉ range c, ∃ o ∈ P, o ∈ connectedComponentIn (range c)ᶜ q) :
    ∃ u : C(↥Pᶜ, Circle),
      Circle.degree (u.comp ⟨fun z => ⟨c z, hcP z⟩, hcont.subtype_mk _⟩) = 1 := by
  classical
  obtain ⟨ε, hε⟩ := (eventually_sideRatio hinj hc 0 hv isClosed_empty (notMem_empty _)).exists
  set p := c (Circle.exp 0)
  set κ : ℂ := ε * (I * velocity c (Circle.exp 0))
  obtain ⟨hne, -, hlift⟩ := hε κ rfl
  set R := pencilRatio p κ
  set q₁ := pencilPoint p κ
  set q₂ := pencilPoint p (-κ)
  have hq₁ : q₁ ∉ range c := fun h =>
    (hne q₁ (Or.inr h)).1 ((pencilForm_eq_zero_iff p κ).2 rfl)
  have hq₂ : q₂ ∉ range c := fun h =>
    (hne q₂ (Or.inr h)).2 ((pencilForm_eq_zero_iff p (-κ)).2 rfl)
  have hR : ∀ s ∈ ((({q₁, q₂} : Finset S) : Set S))ᶜ,
      R s ≠ 0 ∧ ContinuousAt R s := fun s hs => by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_compl_iff, mem_insert_iff,
      mem_singleton_iff, not_or] at hs
    have h₁ : pencilForm p κ s ≠ 0 := fun h => hs.1 ((pencilForm_eq_zero_iff p κ).1 h)
    have h₂ : pencilForm p (-κ) s ≠ 0 := fun h => hs.2 ((pencilForm_eq_zero_iff p (-κ)).1 h)
    exact ⟨div_ne_zero h₁ h₂, continuousAt_pencilRatio h₂⟩
  let f : S → Circle := fun s => Circle.exp (R s).arg
  have hf : ∀ s, R s ≠ 0 → (f s : ℂ) = R s / ‖R s‖ := fun s h => by
    rw [Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)), mul_comm,
      norm_mul_exp_arg_mul_I]
  have hfc : ContinuousOn f ((({q₁, q₂} : Finset S) : Set S))ᶜ := fun s hs => by
    refine ContinuousAt.continuousWithinAt (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    refine ((hR s hs).2.div (Complex.continuous_ofReal.continuousAt.comp (hR s hs).2.norm)
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hR s hs).1))).congr ?_
    filter_upwards [(hR s hs).2.eventually_ne (hR s hs).1] with s' h
    exact (hf s' h).symm
  obtain ⟨o₁, ho₁, hj₁⟩ := hjoin q₁ hq₁
  obtain ⟨o₂, ho₂, hj₂⟩ := hjoin q₂ hq₂
  obtain ⟨g, hg, hgf⟩ := GenusDetection.exists_agree_of_joined
    (isCompact_range hcont).isClosed.isOpen_compl (w := o₁) (z := o₂) (Q := {q₁, q₂})
    (fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | h
      · exact ⟨_, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _,
          mem_connectedComponentIn hq₁, Or.inl hj₁⟩
      · obtain rfl := Finset.mem_singleton.1 h
        exact ⟨_, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _,
          mem_connectedComponentIn hq₂, Or.inr hj₂⟩) hfc
  let u : C(↥Pᶜ, Circle) := ⟨fun s => g s, hg.comp_continuous continuous_subtype_val fun s h =>
    s.2 (h.elim (fun e => e ▸ ho₁) fun e => (mem_singleton_iff.1 e) ▸ ho₂)⟩
  refine ⟨u, ?_⟩
  have hval : ∀ φ : ℝ, Circle.exp ((R (c (Circle.exp φ))).arg +
      2 * π * ((⌈(φ - 0) / (2 * π)⌉ - 1 : ℤ) : ℝ)) = g (c (Circle.exp φ)) := fun φ => by
    rw [hgf (not_not.2 (mem_range_self _))]
    exact Circle.exp_eq_exp.2 ⟨⌈(φ - 0) / (2 * π)⌉ - 1, by ring⟩
  have h := Circle.lift_add_two_pi
    (f := u.comp ⟨fun z => ⟨c z, hcP z⟩, hcont.subtype_mk _⟩) hlift hval 0
  rw [zero_add, Circle.exp_two_pi, ← Circle.exp_zero, add_assoc, add_right_inj] at h
  have h2 : ⌈(2 * π - 0) / (2 * π)⌉ = 1 := by
    rw [sub_zero, div_self (by positivity), Int.ceil_one]
  rw [h2, sub_zero (0 : ℝ), zero_div, Int.ceil_zero] at h
  refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
  push_cast at h ⊢
  linarith

end FarFloer.Based.OneCircle

end
