import Canon.Agreement.Braid.OrbitProjection
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Agreement.Braid.PermutationAction
import Canon.Lemmas.ConfigurationSpace.Covering

/-!
# Tests of the orbit projection

The projection agrees at the plane with the map of the library that forgets the order, two
tuples have one image exactly when a permutation carries one to the other, every configuration
is an image, and the target carries the quotient topology of it.
-/

namespace RefAgreement.Braid.OrbitProjectionTests

open Function

/-- At the plane it is the map that forgets the order of the points. -/
theorem eq_forgetOrder (n : ℕ) : orbitProjection (Fin n) ℂ = _root_.Braid.forgetOrder n :=
  rfl

/-- The base configuration goes to the unordered base configuration. -/
theorem apply_orderedBase (n : ℕ) :
    orbitProjection (Fin n) ℂ (_root_.Braid.orderedBase n) = _root_.Braid.planeBase n :=
  rfl

/-- Two tuples have the same image exactly when they differ by a permutation of the indices. -/
theorem eq_iff {I M : Type*} [TopologicalSpace M] (x y : TopCat.configurationSpace I M) :
    orbitProjection I M x = orbitProjection I M y ↔ ∃ σ : Equiv.Perm I, y.1 = x.1 ∘ σ :=
  UnorderedConfigurationSpace.mk_eq_mk_iff

/-- Every unordered configuration is the image of a tuple. -/
theorem surjective {I M : Type*} [TopologicalSpace M] :
    Surjective (orbitProjection I M) :=
  UnorderedConfigurationSpace.mk_surjective

/-- It is a quotient map. -/
theorem isQuotientMap {I M : Type*} [TopologicalSpace M] :
    Topology.IsQuotientMap (orbitProjection I M) :=
  UnorderedConfigurationSpace.isQuotientMap_mk

/-- The pairs `(1, 2)` and `(2, 1)` of points of the plane have one image. -/
theorem swap_pair :
    ∃ x y : TopCat.configurationSpace (Fin 2) ℂ, x.1 = ![1, 2] ∧ y.1 = ![2, 1] ∧
      orbitProjection (Fin 2) ℂ x = orbitProjection (Fin 2) ℂ y := by
  have h : Injective (![1, 2] : Fin 2 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have h' : Injective (![2, 1] : Fin 2 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨⟨_, h⟩, ⟨_, h'⟩, rfl, rfl,
    (eq_iff _ _).2 ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> simp⟩⟩

/-- Exchanging the first two of three points of the plane keeps the image. -/
theorem swap_triple :
    ∃ x y : TopCat.configurationSpace (Fin 3) ℂ, x.1 = ![1, 2, 3] ∧ y.1 = ![2, 1, 3] ∧
      orbitProjection (Fin 3) ℂ x = orbitProjection (Fin 3) ℂ y := by
  have h : Injective (![1, 2, 3] : Fin 3 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have h' : Injective (![2, 1, 3] : Fin 3 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨⟨_, h⟩, ⟨_, h'⟩, rfl, rfl,
    (eq_iff _ _).2 ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> simp [Equiv.swap_apply_def]⟩⟩

/-- The pairs `(1, 2)` and `(1, 3)` have different images. -/
theorem exists_ne :
    ∃ x y : TopCat.configurationSpace (Fin 2) ℂ,
      orbitProjection (Fin 2) ℂ x ≠ orbitProjection (Fin 2) ℂ y := by
  have h : Injective (![1, 2] : Fin 2 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have h' : Injective (![1, 3] : Fin 2 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨![1, 2], h⟩, ⟨![1, 3], h'⟩, fun he => ?_⟩
  obtain ⟨σ, hσ⟩ := (eq_iff _ _).1 he
  have h1 := congrFun hσ 1
  simp only [Function.comp_apply] at h1
  have h2 : ∀ k : Fin 2, (![1, 3] : Fin 2 → ℂ) 1 ≠ ![1, 2] k := fun k => by fin_cases k <;> norm_num
  exact h2 _ h1

/-- The permutations of the indices act freely on configurations. -/
theorem free {I M : Type*} [TopologicalSpace M] (x : TopCat.configurationSpace I M)
    (σ : Equiv.Perm I) (h : x.1 ∘ σ = x.1) : σ = 1 :=
  eq_one_of_comp_eq h

/-- Over `n` indices every fibre has `n!` points. -/
theorem card_fibre {M : Type*} [TopologicalSpace M] (n : ℕ)
    (c : UnorderedConfigurationSpace (Fin n) M) :
    Nat.card (orbitProjection (Fin n) M ⁻¹' {c}) = n.factorial :=
  (card_preimage_mk c).trans (by rw [Nat.card_fin])

/-- For a Hausdorff space and finitely many indices it is a covering map. -/
theorem isCoveringMap {I M : Type*} [TopologicalSpace M] [T2Space M] [Finite I] :
    IsCoveringMap (orbitProjection I M) :=
  UnorderedConfigurationSpace.isCoveringMap_mk

end RefAgreement.Braid.OrbitProjectionTests
