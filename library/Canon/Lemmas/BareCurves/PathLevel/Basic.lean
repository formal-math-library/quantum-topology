/-
Generic paths of perturbations whose clean solutions are regular or have labels.
-/
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.Exact.Basic

/-!
# Generic paths with labels

A path of perturbations becomes generic level by level, one for each Euler characteristic of the
curves.  On each level most of the clean solutions have labels that do not depend on the point of
the domain, and near the others the branches do not depend on the map.

## Main definitions

* `BareCurves.IsRegularAt`: regular solutions.
* `BareCurves.IsGenericTo`: generic paths with labels.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} (closes : C(Circle, OrientedFrameBundle o) → Prop)

/-- At the time `t` the solution `u` is clean and **regular**: near it the branches that it solves
are smooth paths of almost complex structures of `X`, equal to `J₀` on the threefold, and `u` has a
sign for each of them. -/
def IsRegularAt (Γ : Family σ J J₀ (range i)) (t : ℝ) (u : BareMap (range i)) : Prop :=
  IsClean E u ∧ ∃ J' : Fin Γ.number → ℝ → EndoField E X, Γ.IsFrozenNear t u J' ∧
    (∀ k s m, J' k s (i m) = J₀ s (i m)) ∧ ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      IsSmoothFamily (J' k) t ∧ (σ t).IsTamed (J' k t) ∧ ∃ ε, HasSignFor (J' k t) i closes u.toFun ε

/-- The path `Γ` is generic.  For each Euler characteristic there are labels near the clean
solutions, up to regular ones, and they do not depend on the point of the domain. -/
structure IsGenericTo (O : Set X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (n : ℤ)
    (Γ : Family σ J J₀ (range i)) : Prop where
  isGenericPath : IsGenericPath closes Γ 𝒜 n
  exists_isGivenBy : ∀ m ≥ n, ∃ (ρ : ℝ → BareMap (range i) → ℝ) (N : ℕ)
    (R : Fin N → EndoField E X) (W : Fin N → Set X)
    (D : Labels σ J (range i) Γ.number (Fin N → ℝ)), IsMapContinuous σ J (range i) ρ ∧
      Γ.IsGivenBy O ρ R W D ∧
      (∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, eulerCharacteristic u.carrier = m →
        IsClean E u → 0 < ρ t u ∨ IsRegularAt closes Γ t u

end BareCurves
