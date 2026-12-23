/-
The rows of the completed Čech complex of the coefficients of observables are exact.
-/
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Mathlib.Topology.Sets.Opens

/-!
# Exact rows for a Weiss cover

For a Weiss cover the augmented Čech complex of the coefficients of one polynomial degree and
one cohomological degree is exact, in the form with integral boundaries that
`satisfiesWeissDescent_of_exact` asks for.

## Main results

* `Cech.boundary_restrictScalars`, `Cech.augmentation_restrictScalars`: the boundary and the
  augmentation do not depend on the scalars.
* `BVTheory.IsStablePiece.cech_exact`: the exactness.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Cech

variable {R ι V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The boundary over any ring is the integral one. -/
theorem boundary_restrictScalars (p : ℕ) (f : Chain ι V (p + 1)) :
    boundary R p f = boundary ℤ p f := by
  refine Finsupp.induction_linear f (by simp) (fun f g hf hg => by simp [map_add, hf, hg])
    fun J v => ?_
  rw [boundary_single, boundary_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (i : ℕ))]
  simp

/-- The augmentation over any ring is the integral one. -/
theorem augmentation_restrictScalars (f : Chain ι V 0) :
    augmentation R f = augmentation ℤ f := by
  simp [augmentation]

end Cech

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The rows are exact**: for a Weiss cover of `U` stable pieces of the coefficients of
polynomial degree `k` on `U`, such as all of them, are resolved by those on the finite
intersections of the members. -/
theorem IsStablePiece.cech_exact {E : FieldBundle n M} {k : ℕ} {q : ℤ}
    {P : Set M → Submodule ℝ (Functional E k)} (hP : IsStablePiece P q) {U : Opens M} {ι : Type u}
    {V : ι → Opens M} (hV : U.IsWeissCover V) :
    (∀ (p : ℕ) (f : Cech.Chain ι (Functional E k) (p + 1)),
        (∀ J, f J ∈ P (⨅ i, V (J i) : Opens M)) →
        Cech.boundary ℤ p f = 0 → ∃ g : Cech.Chain ι (Functional E k) (p + 2),
          (∀ J, g J ∈ P (⨅ i, V (J i) : Opens M)) ∧
            Cech.boundary ℤ (p + 1) g = f) ∧
      (∀ f : Cech.Chain ι (Functional E k) 0,
        (∀ J, f J ∈ P (⨅ i, V (J i) : Opens M)) →
        Cech.augmentation ℤ f = 0 → ∃ g : Cech.Chain ι (Functional E k) 1,
          (∀ J, g J ∈ P (⨅ i, V (J i) : Opens M)) ∧
            Cech.boundary ℤ 0 g = f) ∧
      ∀ y ∈ P (U : Set M), ∃ g : Cech.Chain ι (Functional E k) 0,
        (∀ J, g J ∈ P (⨅ i, V (J i) : Opens M)) ∧
          Cech.augmentation ℤ g = y := by
  have hc : ∀ s ⊆ (U : Set M), s.Finite → ∃ j, s ⊆ (V j : Set M) := fun s hs hf => by
    simpa using hV.2 hf.toFinset (by simpa using hs)
  have hW : ∀ j, IsOpen (V j : Set M) := fun j => (V j).2
  have hWU : ∀ j, (V j : Set M) ⊆ U := hV.1
  refine ⟨fun p f hf h0 => ?_, fun f hf h0 => ?_, fun y hy => ?_⟩
  · simp only [Opens.coe_iInf] at hf ⊢
    obtain ⟨g, hg, hgf⟩ := exists_boundary_eq (W := fun j => (V j : Set M)) hP hW hWU hc hf
      (by rwa [Cech.boundary_restrictScalars])
    exact ⟨g, hg, by rwa [Cech.boundary_restrictScalars] at hgf⟩
  · simp only [Opens.coe_iInf] at hf ⊢
    obtain ⟨g, hg, hgf⟩ := exists_boundary_eq_of_augmentation_eq_zero
      (W := fun j => (V j : Set M)) hP hW hWU hc hf (by rwa [Cech.augmentation_restrictScalars])
    exact ⟨g, hg, by rwa [Cech.boundary_restrictScalars] at hgf⟩
  · simp only [Opens.coe_iInf]
    obtain ⟨g, hg, hgy⟩ := exists_augmentation_eq (W := fun j => (V j : Set M)) hP hW hc hy
    exact ⟨g, hg, by rwa [Cech.augmentation_restrictScalars] at hgy⟩

end BVTheory
