/-
A lift and the potential differ by a constant whole number of turns between crossings.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabel
import Mathlib.Topology.LocallyConstant.Basic

/-!
# A lift and the potential differ by a constant whole number of turns between crossings

## Main results

* `FloerAnalysis.Surgery.IsCutPotential`: the argument of `f` off the curves.
* `FloerAnalysis.Surgery.CrossesCut`: its sides at the crossings of a curve.
-/

open Set Function Filter Topology HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- `Φ` is an argument of `f`, continuous off the curves `a`. -/
structure IsCutPotential (f : C(S, Circle)) (a : Fin d → Circle → S) (Φ : S → ℝ) : Prop where
  continuousOn : ContinuousOn Φ (⋃ i, range (a i))ᶜ
  exp_eq : ∀ x ∈ (⋃ i, range (a i))ᶜ, Circle.exp (Φ x) = f x

/-- At its crossings with `a i` the closed curve `c` passes between `R i` and `R i + m i` turns
of `Φ`, in one of the two directions. -/
def CrossesCut (a : Fin d → Circle → S) (Φ : S → ℝ) (R m : Fin d → ℤ) (c : Circle → S) : Prop :=
  ∀ i θ, c (Circle.exp θ) ∈ range (a i) →
    (Tendsto (fun t => Φ (c (Circle.exp t))) (𝓝[<] θ) (𝓝 (R i * (2 * π))) ∧
        Tendsto (fun t => Φ (c (Circle.exp t))) (𝓝[>] θ) (𝓝 ((R i + m i : ℤ) * (2 * π)))) ∨
      (Tendsto (fun t => Φ (c (Circle.exp t))) (𝓝[<] θ) (𝓝 ((R i + m i : ℤ) * (2 * π))) ∧
        Tendsto (fun t => Φ (c (Circle.exp t))) (𝓝[>] θ) (𝓝 (R i * (2 * π))))

variable {f : C(S, Circle)} {a : Fin d → Circle → S} {Φ : S → ℝ} {R m : Fin d → ℤ}

/-- A lift and the potential differ by a constant whole number of turns between crossings. -/
theorem IsCutPotential.exists_sub_eq (hΦ : IsCutPotential f a Φ) {c : Circle → S}
    (hc : Continuous c) {H : ℝ → ℝ} (hH : IsCircleLift f c H) {s : Set ℝ} (hs : IsPreconnected s)
    (hmiss : ∀ t ∈ s, c (Circle.exp t) ∉ ⋃ i, range (a i)) :
    ∃ k : ℤ, ∀ t ∈ s, H t - Φ (c (Circle.exp t)) = k * (2 * π) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, by simp⟩
  have he : ∀ t ∈ s, Circle.exp (H t) = Circle.exp (Φ (c (Circle.exp t))) := fun t ht => by
    rw [hH.2, hΦ.exp_eq _ (hmiss t ht)]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (he t₀ ht₀)
  refine ⟨k, fun t ht => ?_⟩
  have := sub_eq_sub_of_exp_eq hs hH.1.continuousOn
    (hΦ.continuousOn.comp (hc.comp Circle.exp.continuous).continuousOn fun u hu => hmiss u hu)
    he ht₀ ht
  simp only [Function.comp_apply] at this
  linarith

end FloerAnalysis.Surgery
