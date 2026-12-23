/-
Admissibility of a diagram as positive areas of its regions, and weak admissibility for every
class of an admissible diagram.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.BalancedWeights

/-!
# Admissible diagrams and areas

Periodic domains form a group, so a diagram is admissible just when some positive areas of its
regions give every periodic domain area zero.  An admissible diagram is weakly admissible for
every `Spin^c` structure, as no periodic domain or its opposite is nonnegative.

## Main results

* `FloerAnalysis.SpinAdmissible.isAdmissibleDiagram_iff_exists_weights`: the areas.
* `FloerAnalysis.SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram`: weak admissibility.
-/

open scoped Manifold ContDiff
open Set Manifold HeegaardFloer
open Manifold3 (circleSet IsPeriodicDomain IsAdmissibleDiagram)

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M]

/-- The opposite of a periodic domain is periodic. -/
theorem isPeriodicDomain_neg {S A B b : Set M} {φ : M → ℤ}
    (h : IsPeriodicDomain S A B b φ) :
    IsPeriodicDomain S A B b fun y => -φ y := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun x hx y hy => by simp [h₁ x hx y hy], fun y hy => by simp [h₂ y hy],
    fun p hp c hc q hq => ?_⟩
  simp only [mul_neg, Finset.sum_neg_distrib, h₃ p hp c hc q hq, neg_zero]

end HeegaardFloer

noncomputable section

namespace FloerAnalysis.SpinAdmissible

section Regions

variable {M : Type} [TopologicalSpace M] {S A B b : Set M}

/-- Periodic domains form a group: the constant zero is one. -/
theorem isPeriodicDomain_zero : IsPeriodicDomain S A B b fun _ => 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩

/-- The sum of two periodic domains is periodic. -/
theorem isPeriodicDomain_add {φ ψ : M → ℤ} (h : IsPeriodicDomain S A B b φ)
    (h' : IsPeriodicDomain S A B b ψ) : IsPeriodicDomain S A B b fun y => φ y + ψ y :=
  ⟨fun x hx y hy => congrArg₂ (· + ·) (h.1 x hx y hy) (h'.1 x hx y hy),
    fun y hy => by simp [h.2.1 y hy, h'.2.1 y hy],
    fun p hp c hc q hq => by
      simp only [mul_add, Finset.sum_add_distrib, h.2.2 p hp c hc q hq, h'.2.2 p hp c hc q hq,
        add_zero]⟩

/-- A diagram with a point `p i` in every region is admissible just when the regions have positive
areas `w i` for which every periodic domain has signed area zero. -/
theorem isAdmissibleDiagram_iff_exists_weights {n : ℕ} {α β : Fin n → Circle → M}
    {ι : Type*} [Fintype ι] (p : ι → M) (hp : ∀ i, p i ∈ S \ (circleSet α ∪ circleSet β))
    (hcover : ∀ y ∈ S \ (circleSet α ∪ circleSet β),
      ∃ i, y ∈ connectedComponentIn (S \ (circleSet α ∪ circleSet β)) (p i)) :
    IsAdmissibleDiagram S α β b ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ φ : M → ℤ,
        IsPeriodicDomain S (circleSet α) (circleSet β) b φ → ∑ i, w i * (φ (p i) : ℝ) = 0 := by
  classical
  have hval : ∀ φ : M → ℤ, IsPeriodicDomain S (circleSet α) (circleSet β) b φ →
      (∀ i, φ (p i) = 0) → ∀ y ∈ S \ (circleSet α ∪ circleSet β), φ y = 0 := by
    intro φ hφ h0 y hy
    obtain ⟨i, hi⟩ := hcover y hy
    rw [hφ.1 _ (hp i) y hi, h0]
  constructor
  · intro h
    let L : AddSubgroup (ι → ℤ) :=
      { carrier := {v | ∃ φ : M → ℤ, IsPeriodicDomain S (circleSet α) (circleSet β) b φ ∧
          ∀ i, v i = φ (p i)}
        zero_mem' := ⟨_, isPeriodicDomain_zero, fun _ => rfl⟩
        add_mem' := by
          rintro v v' ⟨φ, hφ, hv⟩ ⟨ψ, hψ, hv'⟩
          exact ⟨_, isPeriodicDomain_add hφ hψ, fun i => by simp [hv i, hv' i]⟩
        neg_mem' := by
          rintro v ⟨φ, hφ, hv⟩
          exact ⟨_, isPeriodicDomain_neg hφ, fun i => by simp [hv i]⟩ }
    obtain ⟨ξ, hξ, h0⟩ := exists_pos_weights (L := L) fun v ⟨φ, hφ, hv⟩ hpos => by
      have := h φ hφ fun y hy => by
        obtain ⟨i, hi⟩ := hcover y hy
        rw [hφ.1 _ (hp i) y hi, ← hv]
        exact hpos i
      exact funext fun i => (hv i).trans (this _ (hp i))
    refine ⟨fun i => (ξ i : ℝ), fun i => Rat.cast_pos.2 (hξ i), fun φ hφ => ?_⟩
    have := congrArg (fun q : ℚ => (q : ℝ)) (h0 (fun i => φ (p i)) ⟨φ, hφ, fun _ => rfl⟩)
    simpa using this
  · rintro ⟨w, hw, h0⟩ φ hφ hpos
    refine hval φ hφ fun i => ?_
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hw j).le (by exact_mod_cast hpos _ (hp j) : (0 : ℝ) ≤ φ (p j))).1
        (h0 φ hφ) i (Finset.mem_univ i)
    exact_mod_cast (mul_eq_zero.1 hterm).resolve_left (hw i).ne'

end Regions

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- An admissible diagram is weakly admissible for every class. -/
theorem isWeaklyAdmissible_of_isAdmissibleDiagram {z : M}
    (h : IsAdmissibleDiagram (H₁ ∩ H₂) α β {z}) (s : VectorFieldClass (𝓡 3) M) :
    IsWeaklyAdmissible o H₁ H₂ α β z s := by
  intro φ hφ ⟨y, hy, hy'⟩ _
  constructor
  · by_contra hc
    push Not at hc
    exact hy' (neg_eq_zero.1
      (h _ (isPeriodicDomain_neg hφ) (fun q hq => neg_nonneg.2 (hc q hq)) y hy))
  · by_contra hc
    push Not at hc
    exact hy' (h φ hφ hc y hy)

end FloerAnalysis.SpinAdmissible

end
