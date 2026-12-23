/-
The vector of a standard handlebody and the covector of the reversed one from their steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.Pairing
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Towers
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The values of the tower of handles

In a linear category let the levels of a tower have objects `S j`, the steps and the reversed
steps arrows, and the colourings by tuples and by classes of bundles vectors out of `one`. If
every step takes the vector of a tuple to one multiple of the sum over its extensions, the
composite of the steps is a multiple of the sum of the vectors of the classes weighted by their
masses. If every reversed step takes the vector of a tuple to one multiple of that of its
restriction and their composite takes the other classes to zero, it reads the classes of the
tuples, those which extend over the handlebody.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_eq_smul_finsum_classMass`: **the handlebody.**
* `FusionFieldTheory.Handles.Tower.exists_comp_eq_indicator`: **the reversed handlebody.**
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB

namespace FusionFieldTheory.Handles.Tower

variable {k : Type*} [Field k] {G : Type} [Group G] {C : Type*} [Category C] [Preadditive C]
  [Linear k C] {one : C} (n : ℕ) (S : ℕ → C)

/-- **The handlebody.** The composite of the steps of a tower is a multiple of the sum of the
vectors of the classes, weighted by their masses. -/
theorem exists_eq_smul_finsum_classMass [Fintype G] {X : Type} [TopologicalSpace X]
    (h : ∀ j, one ⟶ S j) (u : ∀ j, S j ⟶ S (j + 1))
    (b : ∀ j, (Fin j → G) → (one ⟶ S j)) (β : BundleClass G X → (one ⟶ S n))
    (σ : (Fin n → G) → BundleClass G X) (h₀ : ∃ c : k, h 0 = c • b 0 Fin.elim0)
    (hu : ∀ j < n, h (j + 1) = h j ≫ u j)
    (hstep : ∀ j < n, ∃ c : k, ∀ x, b j x ≫ u j = c • ∑ y, b (j + 1) (Fin.snoc x y))
    (hβ : ∀ x, b n x = β (σ x))
    (hσ : ∀ P ∈ Set.range σ,
      (Nat.card {x // σ x = P} : k) = (Nat.card G : k) * (classMass P : k)) :
    ∃ c : k, h n = c • ∑ᶠ P ∈ Set.range σ, (classMass P : k) • β P := by
  obtain ⟨c, hc⟩ := exists_eq_smul_sum_tuples (V := fun j => one ⟶ S j) n h
    (fun j => Linear.rightComp k one (u j)) b h₀ hu hstep
  refine ⟨c * Nat.card G, ?_⟩
  rw [hc, mul_smul, ← sum_comp_eq_smul_finsum σ β _ (fun P => (classMass P : k)) hσ]
  simp [hβ]

/-- **The reversed handlebody.** If every reversed step takes the vector of a tuple to one multiple
of that of its restriction and the composite of the reversed steps takes the classes outside those
of the tuples to zero, it takes the vector of a class to a multiple of whether it is one of
them. -/
theorem exists_comp_eq_indicator {X : Type} [TopologicalSpace X] (e : ∀ j, S j ⟶ one)
    (w : ∀ j, S (j + 1) ⟶ S j) (b : ∀ j, (Fin j → G) → (one ⟶ S j))
    (β : BundleClass G X → (one ⟶ S n)) (σ : (Fin n → G) → BundleClass G X)
    (h₀ : ∃ d : k, b 0 Fin.elim0 ≫ e 0 = d • 𝟙 one)
    (he : ∀ j < n, e (j + 1) = w j ≫ e j)
    (hstep : ∀ j < n, ∃ c : k, ∀ x, b (j + 1) x ≫ w j = c • b j (Fin.init x))
    (hβ : ∀ x, b n x = β (σ x)) (hzero : ∀ P, P ∉ Set.range σ → β P ≫ e n = 0) :
    ∃ d : k, ∀ P, β P ≫ e n = (Set.range σ).indicator (fun _ => d) P • 𝟙 one := by
  obtain ⟨d, hd⟩ := exists_apply_eq_smul (V := fun j => one ⟶ S j) (𝟙 one) n
    (fun j => Linear.rightComp k one (e j)) (fun j => Linear.rightComp k one (w j)) b h₀
    (fun j hj => LinearMap.ext fun f => by simp [Linear.rightComp, he j hj]) hstep
  refine ⟨d, fun P => ?_⟩
  by_cases hP : P ∈ Set.range σ
  · obtain ⟨x, rfl⟩ := hP
    rw [Set.indicator_of_mem (Set.mem_range_self x), ← hβ x]
    exact hd x
  · rw [Set.indicator_of_notMem hP, zero_smul, hzero P hP]

end FusionFieldTheory.Handles.Tower
