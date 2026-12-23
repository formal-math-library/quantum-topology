/-
The count of the strips of a family as a sum over classes.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The count of a family of structures over the strip

The continuation map sends `[x, i]` to the sum of `#M(φ) [y, i - n_z(φ)]` over the classes `φ` of
index zero.  So its coefficient in multiplicity `n` is the sum of the numbers `#M(φ)` over the
classes with `n_z(φ) = n`.

## Main results

* `FloerAnalysis.continuationCount_eq_finsum`: the coefficient is this sum.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **The count is the sum over the classes** `φ` of index zero and multiplicity `n` of the numbers
of strips in `M(φ)`, when there are finitely many strips in all of them together. -/
theorem continuationCount_eq_finsum (a b : Fin d → Set S) (z : S)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (x y : SymmetricProductSpace S d)
    (n : ℤ)
    (hfin : (⋃ φ ∈ {φ : WhitneyClass (torus a) (torus b) x y |
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n},
      continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ).Finite) :
    continuationCount a b z K x y n = ∑ᶠ φ ∈ {φ : WhitneyClass (torus a) (torus b) x y |
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n},
      ((continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ).ncard : ZMod 2) := by
  classical
  set M := fun φ : WhitneyClass (torus a) (torus b) x y =>
    continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ
  set C := {φ : WhitneyClass (torus a) (torus b) x y |
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
      ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n}
  -- a strip lies in one class
  have huniq : ∀ φ ψ u, u ∈ M φ → u ∈ M ψ → φ = ψ := by
    rintro φ ψ u ⟨-, h, rfl, -⟩ ⟨-, h', rfl, -⟩
    rfl
  have hC : (C ∩ {φ | (M φ).Nonempty}).Finite := by
    have := hfin.to_subtype
    refine Set.finite_coe_iff.1 (Finite.of_injective (fun φ : ↥(C ∩ {φ | (M φ).Nonempty}) =>
      (⟨φ.2.2.some, Set.mem_biUnion φ.2.1 φ.2.2.some_mem⟩ : ↥(⋃ φ ∈ C, M φ))) fun φ ψ h => ?_)
    have h : φ.2.2.some = ψ.2.2.some := congrArg Subtype.val h
    exact Subtype.ext (huniq _ _ _ φ.2.2.some_mem (h ▸ ψ.2.2.some_mem))
  have hset : {u | ∃ φ : WhitneyClass (torus a) (torus b) x y,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
      (∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n) ∧ u ∈ M φ} =
      ⋃ φ ∈ C ∩ {φ | (M φ).Nonempty}, M φ := by
    ext u
    simp only [Set.mem_iUnion₂, exists_prop]
    exact ⟨fun ⟨φ, h₁, h₂, hu⟩ => ⟨φ, ⟨⟨h₁, h₂⟩, u, hu⟩, hu⟩,
      fun ⟨φ, h, hu⟩ => ⟨φ, h.1.1, h.1.2, hu⟩⟩
  unfold continuationCount
  rw [hset, hC.ncard_biUnion (fun φ hφ => hfin.subset (Set.subset_biUnion_of_mem hφ.1))
    fun φ _ ψ _ hne => Set.disjoint_left.2 fun u hu hu' => hne (huniq φ ψ u hu hu'),
    Nat.cast_finsum_mem hC]
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun φ => ?_)
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  by_contra he
  have he : M φ = ∅ := Set.not_nonempty_iff_eq_empty.1 he
  exact h.2 ((congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) he).trans (by simp))

end FloerAnalysis
