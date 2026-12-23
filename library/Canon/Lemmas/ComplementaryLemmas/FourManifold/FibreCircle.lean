/-
Circles around the origin of a plane that is mapped into a space.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Circles around one centre

Let the closed annulus between two circles around `0` be mapped into the complement of a set `A`.
Then the images of the two circles are freely homotopic there, so they are represented by the same
elements of the fundamental group.

## Main results

* `ComplementaryLemmas.MeridianClass.exists_representsLoop_circle`
-/

open FundamentalGroup

namespace ComplementaryLemmas.MeridianClass

/-- If `f` maps the closed annulus between the circles of the radii `R` and `r` into the complement
of `A`, then an element of its fundamental group that represents the image of the first circle
represents that of the second one, too. -/
theorem exists_representsLoop_circle {M : Type*} [TopologicalSpace M] {A : Set M} {f : ℂ → M}
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hf : ContinuousOn f {v | min R r ≤ ‖v‖ ∧ ‖v‖ ≤ max R r})
    (hA : ∀ v, min R r ≤ ‖v‖ → ‖v‖ ≤ max R r → f v ∉ A) {c : C(Circle, ↥Aᶜ)}
    (hc : ∀ z : Circle, (c z : M) = f (R * z)) {p : ↥Aᶜ} {g : FundamentalGroup ↥Aᶜ p}
    (hg : RepresentsLoop g c) :
    ∃ c' : C(Circle, ↥Aᶜ), (∀ z : Circle, (c' z : M) = f (r * z)) ∧ RepresentsLoop g c' := by
  let ρ (s : unitInterval) : ℝ := (1 - s) * R + s * r
  have hρ (s : unitInterval) (z : Circle) :
      min R r ≤ ‖((ρ s : ℝ) : ℂ) * z‖ ∧ ‖((ρ s : ℝ) : ℂ) * z‖ ≤ max R r := by
    have h0 := s.2.1
    have h1 := sub_nonneg.2 s.2.2
    have hm : 0 < min R r := lt_min hR hr
    have h2 : min R r ≤ ρ s := by
      have := add_le_add (mul_le_mul_of_nonneg_left (min_le_left R r) h1)
        (mul_le_mul_of_nonneg_left (min_le_right R r) h0)
      linarith
    have h3 : ρ s ≤ max R r := by
      have := add_le_add (mul_le_mul_of_nonneg_left (le_max_left R r) h1)
        (mul_le_mul_of_nonneg_left (le_max_right R r) h0)
      linarith
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hm.trans_le h2).le]
    exact ⟨h2, h3⟩
  have hF : Continuous fun q : unitInterval × Circle => f (((ρ q.1 : ℝ) : ℂ) * q.2) :=
    hf.comp_continuous (by fun_prop) fun q => hρ q.1 q.2
  let H : C(unitInterval × Circle, ↥Aᶜ) :=
    ⟨fun q => ⟨_, hA _ (hρ q.1 q.2).1 (hρ q.1 q.2).2⟩, hF.subtype_mk _⟩
  refine ⟨H.comp ⟨fun z => (1, z), by fun_prop⟩, fun z => by simp [H, ρ],
    hg.of_homotopic ⟨⟨H, fun z => Subtype.ext ?_, fun z => rfl⟩⟩⟩
  simp [H, ρ, hc]

end ComplementaryLemmas.MeridianClass
