/-
Periodic domains count only on the Heegaard surface off the circles.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Periodic domains off the surface

A periodic domain of a Heegaard diagram is given as a function on the whole space.  Its values
elsewhere than on the surface off the circles do not matter: they change neither the notion nor the
pairing with the first Chern class.  So weak and strong admissibility may be read for the domains
that vanish there, and then they speak of values anywhere.

## Main statements

* `Checks.DomainSupport.isPeriodicDomain_congr`, `Checks.DomainSupport.hasChernPairing_congr`: only
  the values on the surface off the circles matter.
* `Checks.DomainSupport.isWeaklyAdmissible_iff`, `Checks.DomainSupport.isStronglyAdmissible_iff`:
  weak and strong admissibility.
-/

open HeegaardFloer Manifold3 Set
open scoped Manifold ContDiff

namespace Checks.DomainSupport

/-- A function that agrees with a periodic domain on the surface off the circles, and vanishes at
the basepoints, is a periodic domain. -/
theorem isPeriodicDomain_congr {M : Type*} [TopologicalSpace M] {S A B b : Set M} {φ ψ : M → ℤ}
    (h : EqOn φ ψ (S \ (A ∪ B))) (hb : ∀ y ∈ b, ψ y = 0) (hφ : IsPeriodicDomain S A B b φ) :
    IsPeriodicDomain S A B b ψ := by
  refine ⟨fun x hx y hy => ?_, hb, fun p hp c hc q hq => ?_⟩
  · rw [← h hx, ← h (connectedComponentIn_subset _ _ hy)]
    exact hφ.1 x hx y hy
  · rw [← hφ.2.2 p hp c hc q hq]
    exact Finset.sum_congr rfl fun j _ => by rw [h (hc.cornerSet_subset j (hq j))]

/-- A periodic domain may be made zero off the surface and on the circles. -/
theorem isPeriodicDomain_indicator {M : Type*} [TopologicalSpace M] {S A B b : Set M} {φ : M → ℤ}
    (hφ : IsPeriodicDomain S A B b φ) : IsPeriodicDomain S A B b ((S \ (A ∪ B)).indicator φ) := by
  refine isPeriodicDomain_congr (fun x hx => (indicator_of_mem hx φ).symm) (fun x hx => ?_) hφ
  by_cases hD : x ∈ S \ (A ∪ B)
  · rw [indicator_of_mem hD, hφ.2.1 x hx]
  · exact indicator_of_notMem hD φ

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The pairing with the first Chern class depends on a domain only on the surface off the
circles. -/
theorem hasChernPairing_congr {φ ψ : M → ℤ} {k : ℤ}
    (h : EqOn φ ψ ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)))
    (hφ : HasChernPairing o H₁ H₂ α β φ s k) : HasChernPairing o H₁ H₂ α β ψ s k := by
  obtain ⟨e, he, u, hu, θ, h₁, h₂, h₃, h₄, h₅, hd, hk⟩ := hφ
  obtain ⟨F₁, F₂, f₁, f₂, d₁, d₂, c₁, c₂, l₁, l₂, hd⟩ := hd
  exact ⟨e, he, u, hu, θ, h₁, h₂, h₃, h₄, h₅,
    ⟨F₁, F₂, f₁, f₂, d₁, d₂, c₁, c₂, l₁, l₂, fun y hy => by rw [hd y hy, h hy]⟩, hk⟩

/-- A diagram is weakly admissible exactly when every periodic domain other than zero that vanishes
off the surface and on the circles, and on which the first Chern class is zero, has a positive and a
negative value. -/
theorem isWeaklyAdmissible_iff {z : M} :
    IsWeaklyAdmissible o H₁ H₂ α β z s ↔
      ∀ φ : M → ℤ, (∀ y ∉ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = 0) →
        IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {z} φ → φ ≠ 0 →
        HasChernPairing o H₁ H₂ α β φ s 0 → (∃ y, 0 < φ y) ∧ ∃ y, φ y < 0 := by
  classical
  constructor
  · intro h φ h0 hφ hne hc
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
    obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := h φ hφ ⟨y, by_contra fun hn => hy (h0 y hn), hy⟩ hc
    exact ⟨⟨a, ha⟩, b, hb⟩
  · rintro h φ hφ ⟨y, hy, hy0⟩ hc
    set D := (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)
    have he : EqOn φ (D.indicator φ) D := fun x hx => (indicator_of_mem hx φ).symm
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h (D.indicator φ) (fun x hx => indicator_of_notMem hx φ)
      (isPeriodicDomain_indicator hφ) (fun h0 => hy0 (by rw [he hy, h0, Pi.zero_apply]))
      (hasChernPairing_congr he hc)
    have ha' : a ∈ D := mem_of_indicator_ne_zero ha.ne'
    have hb' : b ∈ D := mem_of_indicator_ne_zero hb.ne
    exact ⟨⟨a, ha', by rwa [he ha']⟩, b, hb', by rwa [he hb']⟩

/-- A diagram is strongly admissible exactly when every periodic domain other than zero that
vanishes off the surface and on the circles, and on which the first Chern class is `2 n ≥ 0`, has a
value greater than `n`. -/
theorem isStronglyAdmissible_iff {z : M} :
    IsStronglyAdmissible o H₁ H₂ α β z s ↔
      ∀ φ : M → ℤ, (∀ y ∉ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = 0) →
        IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {z} φ → φ ≠ 0 →
        ∀ n : ℕ, HasChernPairing o H₁ H₂ α β φ s (2 * n) → ∃ y, n < φ y := by
  constructor
  · intro h φ h0 hφ hne n hc
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
    obtain ⟨a, -, ha⟩ := h φ hφ ⟨y, by_contra fun hn => hy (h0 y hn), hy⟩ n hc
    exact ⟨a, ha⟩
  · rintro h φ hφ ⟨y, hy, hy0⟩ n hc
    set D := (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)
    have he : EqOn φ (D.indicator φ) D := fun x hx => (indicator_of_mem hx φ).symm
    obtain ⟨a, ha⟩ := h (D.indicator φ) (fun x hx => indicator_of_notMem hx φ)
      (isPeriodicDomain_indicator hφ) (fun h0 => hy0 (by rw [he hy, h0, Pi.zero_apply])) n
      (hasChernPairing_congr he hc)
    have ha' : a ∈ D := mem_of_indicator_ne_zero ((Int.natCast_nonneg n).trans_lt ha).ne'
    exact ⟨a, ha', by rwa [he ha']⟩

end Checks.DomainSupport
