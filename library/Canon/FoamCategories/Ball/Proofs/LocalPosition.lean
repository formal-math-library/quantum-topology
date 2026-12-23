/-
A moving link without degenerations near its defects has none.
-/
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations

/-!
# General position of a moving link is a property near its defects

Each degeneration that general position excludes involves only parameters at cusps, at tangencies
and at triple points. So it is enough that the projection agrees, over a part of the plane that
contains all of these, with one without degenerations.

## Main results

* `FloerLinks.InsideShift.isNondegenerate_of_eqOn`.
-/

noncomputable section

open Set
open Canon (SameParam planeJet partialParam)
open Canon.CurveFamily

namespace FloerLinks.InsideShift

variable {m : ℕ} {f g : Fin m → ℝ × ℝ → ℝ × ℝ} {V : Set (ℝ × ℝ)}

/-- If at inner times the projection is immersed, transversal and without triple points off `V`,
and has over `V` the jets of one without degenerations, then it has no degenerations. -/
theorem isNondegenerate_of_eqOn (hg : IsNondegenerate g)
    (heq : ∀ i τ t, τ ∈ Ioo (0 : ℝ) 1 → f i (τ, t) ∈ V →
      planeJet (f i) (τ, t) = planeJet (g i) (τ, t))
    (himm : ∀ i τ t, τ ∈ Ioo (0 : ℝ) 1 → f i (τ, t) ∉ V → partialParam (f i) (τ, t) ≠ 0)
    (htr : ∀ (p q : Fin m × ℝ) τ, τ ∈ Ioo (0 : ℝ) 1 → ¬ SameParam p q →
      f p.1 (τ, p.2) = f q.1 (τ, q.2) → f p.1 (τ, p.2) ∉ V →
      Canon.Link.planeCross (partialParam (f p.1) (τ, p.2)) (partialParam (f q.1) (τ, q.2)) ≠ 0)
    (hthree : ∀ (p q r : Fin m × ℝ) τ, τ ∈ Ioo (0 : ℝ) 1 → ¬ SameParam p q → ¬ SameParam p r →
      ¬ SameParam q r → f p.1 (τ, p.2) = f q.1 (τ, q.2) → f p.1 (τ, p.2) = f r.1 (τ, r.2) →
      f p.1 (τ, p.2) ∈ V) :
    IsNondegenerate f := by
  -- the defects are over `V`
  have cusp : ∀ {p : Fin m × ℝ} {τ}, τ ∈ Ioo (0 : ℝ) 1 →
      planeJet (f p.1) (τ, p.2) 1 = 0 → f p.1 (τ, p.2) ∈ V := fun hτ h =>
    by_contra fun hV => himm _ _ _ hτ hV h
  have touch : ∀ {p q : Fin m × ℝ} {τ} {c : ℝ}, τ ∈ Ioo (0 : ℝ) 1 → ¬ SameParam p q →
      planeJet (f p.1) (τ, p.2) 0 - planeJet (f q.1) (τ, q.2) 0 = 0 →
      planeJet (f p.1) (τ, p.2) 1 - c • planeJet (f q.1) (τ, q.2) 1 = 0 →
      f p.1 (τ, p.2) ∈ V ∧ f q.1 (τ, q.2) ∈ V := fun {p q τ c} hτ hne h₀ h₁ => by
    have e : f p.1 (τ, p.2) = f q.1 (τ, q.2) := by simpa [planeJet, sub_eq_zero] using h₀
    have hV : f p.1 (τ, p.2) ∈ V := by_contra fun hV => htr p q τ hτ hne e hV (by
      have e₁ : partialParam (f p.1) (τ, p.2) = c • partialParam (f q.1) (τ, q.2) := by
        simpa [planeJet, sub_eq_zero] using h₁
      simp [e₁, Canon.Link.planeCross]
      exact sub_eq_zero.2 (mul_right_comm _ _ _))
    exact ⟨hV, e ▸ hV⟩
  have same : ∀ {p q : Fin m × ℝ} {τ : ℝ},
      planeJet (f p.1) (τ, p.2) 0 - planeJet (f q.1) (τ, q.2) 0 = 0 →
      f q.1 (τ, q.2) ∈ V → f p.1 (τ, p.2) ∈ V := fun {p q τ} h₀ hV => by
    rwa [show f p.1 (τ, p.2) = f q.1 (τ, q.2) by simpa [planeJet, sub_eq_zero] using h₀]
  have triple : ∀ {p q r : Fin m × ℝ} {τ}, τ ∈ Ioo (0 : ℝ) 1 → ¬ SameParam p q →
      ¬ SameParam p r → ¬ SameParam q r →
      planeJet (f q.1) (τ, q.2) 0 - planeJet (f p.1) (τ, p.2) 0 = 0 →
      planeJet (f r.1) (τ, r.2) 0 - planeJet (f p.1) (τ, p.2) 0 = 0 →
      f p.1 (τ, p.2) ∈ V ∧ f q.1 (τ, q.2) ∈ V ∧ f r.1 (τ, r.2) ∈ V :=
    fun {p q r τ} hτ n₁ n₂ n₃ h₁ h₂ => by
    have e₁ : f q.1 (τ, q.2) = f p.1 (τ, p.2) := by simpa [planeJet, sub_eq_zero] using h₁
    have e₂ : f r.1 (τ, r.2) = f p.1 (τ, p.2) := by simpa [planeJet, sub_eq_zero] using h₂
    have hV := hthree p q r τ hτ n₁ n₂ n₃ e₁.symm e₂.symm
    exact ⟨hV, same h₁ hV, same h₂ hV⟩
  have move : ∀ {k q n : ℕ} {E : Equations k q n}, Avoids g E →
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ pts : Fin k → Fin m × ℝ,
        (∀ l l', l < l' → ¬ SameParam (pts l) (pts l')) → ∀ μ : Fin q → ℝ,
        (∀ r, E μ r (fun l => planeJet (f (pts l).1) (τ, (pts l).2)) = 0) →
        ∀ l, f (pts l).1 (τ, (pts l).2) ∈ V) → Avoids f E :=
    fun hE hV τ hτ pts hne μ h => hE τ hτ pts hne μ fun r => by
      rw [← funext fun l => heq _ _ _ hτ (hV τ hτ pts hne μ h l)]
      exact h r
  refine ⟨move hg.flatCusp fun τ hτ p _ μ h => ?_, move hg.degenerateCusp fun τ hτ p _ μ h => ?_,
    move hg.slowCusp fun τ hτ p _ μ h => ?_, move hg.cuspOnBranch fun τ hτ p hne μ h => ?_,
    move hg.twoCusps fun τ hτ p hne μ h => ?_, move hg.cuspWithTangency fun τ hτ p hne μ h => ?_,
    move hg.cuspWithTriple fun τ hτ p hne μ h => ?_, move hg.osculation fun τ hτ p hne μ h => ?_,
    move hg.slowTangency fun τ hτ p hne μ h => ?_,
    move hg.tangencyOnBranch fun τ hτ p hne μ h => ?_,
    move hg.twoTangencies fun τ hτ p hne μ h => ?_,
    move hg.tangencyWithTriple fun τ hτ p hne μ h => ?_,
    move hg.quadruplePoint fun τ hτ p hne μ h => ?_,
    move hg.twoTriples fun τ hτ p hne μ h => ?_, move hg.slowTriple fun τ hτ p hne μ h => ?_⟩
  · exact Fin.forall_fin_one.2 (cusp hτ (h 0))
  · exact Fin.forall_fin_one.2 (cusp hτ (h 0))
  · exact Fin.forall_fin_one.2 (cusp hτ (h 0))
  · exact Fin.forall_fin_two.2 ⟨cusp hτ (h 0), same (h 1) (cusp hτ (h 0))⟩
  · exact Fin.forall_fin_two.2 ⟨cusp hτ (h 0), cusp hτ (h 1)⟩
  · obtain ⟨h₁, h₂⟩ := touch hτ (hne 1 2 (by decide)) (h 1) (h 2)
    intro l
    fin_cases l
    exacts [cusp hτ (h 0), h₁, h₂]
  · obtain ⟨h₁, h₂, h₃⟩ := triple hτ (hne 1 2 (by decide)) (hne 1 3 (by decide))
      (hne 2 3 (by decide)) (h 1) (h 2)
    intro l
    fin_cases l
    exacts [cusp hτ (h 0), h₁, h₂, h₃]
  · exact Fin.forall_fin_two.2 (touch hτ (hne 0 1 (by decide)) (h 0) (h 1))
  · exact Fin.forall_fin_two.2 (touch hτ (hne 0 1 (by decide)) (h 0) (h 1))
  · obtain ⟨h₁, h₂⟩ := touch hτ (hne 0 1 (by decide)) (h 0) (h 1)
    intro l
    fin_cases l
    exacts [h₁, h₂, same (h 2) h₂]
  · obtain ⟨h₁, h₂⟩ := touch hτ (hne 0 1 (by decide)) (h 0) (h 1)
    obtain ⟨h₃, h₄⟩ := touch hτ (hne 2 3 (by decide)) (h 2) (h 3)
    intro l
    fin_cases l
    exacts [h₁, h₂, h₃, h₄]
  · obtain ⟨h₁, h₂⟩ := touch hτ (hne 0 1 (by decide)) (h 0) (h 1)
    obtain ⟨h₃, h₄, h₅⟩ := triple hτ (hne 2 3 (by decide)) (hne 2 4 (by decide))
      (hne 3 4 (by decide)) (h 2) (h 3)
    intro l
    fin_cases l
    exacts [h₁, h₂, h₃, h₄, h₅]
  · obtain ⟨h₁, h₂, h₃⟩ := triple hτ (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide)) (h 0) (h 1)
    intro l
    fin_cases l
    exacts [h₁, h₂, h₃, same (h 2) h₁]
  · obtain ⟨h₁, h₂, h₃⟩ := triple hτ (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide)) (h 0) (h 1)
    obtain ⟨h₄, h₅, h₆⟩ := triple hτ (hne 3 4 (by decide)) (hne 3 5 (by decide))
      (hne 4 5 (by decide)) (h 2) (h 3)
    intro l
    fin_cases l
    exacts [h₁, h₂, h₃, h₄, h₅, h₆]
  · obtain ⟨h₁, h₂, h₃⟩ := triple hτ (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide)) (h 0) (h 1)
    intro l
    fin_cases l
    exacts [h₁, h₂, h₃]

end FloerLinks.InsideShift

end
