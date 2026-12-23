/-
Interactions of order zero.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow

/-!
# Interactions of order zero

An interaction may consist of its part of order zero in `ħ` alone.

## Main results

* `BVTheory.isInteraction_single`: a sequence of functionals that is at least cubic is an
  interaction.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M}

/-- **Interactions of order zero.** -/
theorem isInteraction_single {J : Jet E} (hJ : ∀ k, IsDistribution (J k))
    (hs : ∀ k, IsSymmetric (J k)) (hd : ∀ k, IsOfDegree (J k) 0)
    (hp : ∀ k, HasProperSupport (J k)) (h3 : ∀ k < 3, J k = 0) :
    IsInteraction (Pi.single 0 J : Series E) := by
  have hz : ∀ k, (0 : Functional E k) ∈ observableTerms E k Set.univ 0 := fun k => zero_mem _
  have h {p : (k : ℕ) → Functional E k → Prop} (h₀ : ∀ k, p k (J k)) (h₁ : ∀ k, p k 0) :
      ∀ i k, p k ((Pi.single 0 J : Series E) i k)
    | 0, k => h₀ k
    | _ + 1, k => h₁ k
  exact {
    isDistribution := h hJ fun k => (hz k).1
    isSymmetric := h hs fun k => (hz k).2.2.1
    isOfDegree := h (p := fun _ F => IsOfDegree F 0) hd fun k => (hz k).2.2.2
    hasProperSupport := h hp fun k => (observableTerms_proper (hz k)).2
    apply_zero := fun
      | 0 => h3 0 (by norm_num)
      | _ + 1 => rfl
    apply_of_lt := h3 }

end BVTheory
