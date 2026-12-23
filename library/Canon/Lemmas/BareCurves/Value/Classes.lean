/-
Functions that agree at the solutions have one value.
-/
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# Functions that agree at the solutions

The value of a function of curves depends only on its values at the solutions.

## Main results

* `BareCurves.IsListFor.exists_part`: a list of a part of the curves.
* `BareCurves.IsValue.eq_of_frequently`: functions that agree at the solutions have one value.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The members of a list that lie in a smaller set are a list of this set. -/
theorem IsListFor.exists_part {X : Type} [TopologicalSpace X] {L : Set X} {R R' : Set (BareMap L)}
    {m : ℕ} {u : Fin m → BareMap L} (hu : IsListFor R u) (hR : R' ⊆ R)
    (h : ∀ k, ∀ v ∈ R', v.IsIsomorphic (u k) → u k ∈ R') :
    ∃ (m' : ℕ) (e : Fin m' ≃ {k // u k ∈ R'}), IsListFor R' fun j => u (e j) := by
  obtain ⟨m', ⟨e⟩⟩ := Finite.exists_equiv_fin {k // u k ∈ R'}
  refine ⟨m', e.symm, fun j => (e.symm j).2, fun v hv => ?_⟩
  obtain ⟨k, hk, hk'⟩ := hu.2 v (hR hv)
  refine ⟨e ⟨k, h k v hv hk⟩, by simpa using hk, fun j hj => ?_⟩
  rw [← e.symm_apply_eq]
  exact Subtype.ext (hk' _ hj)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {V : Type*}
  [AddCommGroup V] [Module ℚ V] {f g : BareMap (range i) → V} {x y : V}

/-- Two functions that agree on the solutions of one small regular perturbation of each size have
the same value. -/
theorem IsValue.eq_of_frequently (hx : IsValue closes 𝒜 n σ J f x)
    (hy : IsValue closes 𝒜 n σ J g y) (h : ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i),
      Λ.IsSmall ε ∧ IsRegularFor closes 𝒜 n Λ ∧ ∀ u ∈ Λ.solutions 𝒜 n (), f u = g u) : x = y := by
  obtain ⟨ε, ⟨⟨-, hx⟩, -, hy⟩, hε⟩ := ((hx.and hy).and self_mem_nhdsWithin).exists
  obtain ⟨Λ, h1, h2, h3⟩ := h ε hε
  obtain ⟨⟨m, u, hu⟩, hx⟩ := hx Λ h1 h2
  choose w hw using fun k => (h2 (u k) (hu.1 k)).2
  rw [← hx m u w hu hw, ← (hy Λ h1 h2).2 m u w hu hw]
  exact Finset.sum_congr rfl fun k _ => by rw [h3 _ (hu.1 k)]

end BareCurves
