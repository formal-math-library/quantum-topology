/-
The projective unitary representation of the saturated cluster modular groupoid.
-/
import Canon.Cluster.IndexedFeedTransformation.Composition
import Canon.Cluster.QuantumIntertwiner
import Canon.Cluster.SaturatedMorphism
import Canon.RepresentationTheory.ProjectiveUnitary

/-!
# Statements on the intertwiners of quantum cluster varieties
-/

noncomputable section

namespace Cluster

universe u

/-- For `ħ > 0`: every `K_c` is unitary; for `ε_ij = -p ε_ji = ±p` with `p = 0, 1, 2, 3` a
transformation `(σ_ij ∘ μ_i)^(h + 2)` exists, and each acts by a unimodular multiple of the
identity; transformations with the same morphism in the saturated groupoid have proportional
operators; composition is reversed up to such a factor; and on
the automorphisms of a feed this is a projective unitary representation of its saturated cluster
modular group: `ρ x` is `K` of a transformation representing `x⁻¹`, that is the restriction of the
representation of the dual groupoid `Ĝ°`.

Catalogue: qt-thm-w-fockgoncharov-projective-unitary-representation
Convention: the objects are all feeds, the groupoid of the feeds equivalent to one of them being a part of it; multipliers are positive rationals, integers among them.
First proved or stated (we believe): Fock, Goncharov (2009), The quantum dilogarithm and representations of quantum cluster varieties. -/
theorem saturatedModularGroupoid_projective_unitary_representation {ħ : ℝ} (hħ : 0 < ħ) :
    (∀ (f g : Σ I : FintypeCat.{u}, RationalFeed I) (c : IndexedFeed.Transformation f g),
        Function.Bijective (quantumIntertwiner ħ c) ∧
          ∀ h, ‖quantumIntertwiner ħ c h‖ = ‖h‖) ∧
      (∀ (I : FintypeCat.{u}) [DecidableEq I] (f : RationalFeed I) (i j : I) (p : Fin 4),
        i ≠ j → f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i) → |f.ε i j| = ((p : ℕ) : ℤ) →
          (∃ w : IndexedFeed.Transformation (⟨I, f⟩ : Σ I : FintypeCat.{u}, RationalFeed I)
              ⟨I, f⟩,
            IsPolygonTransformation i j p f f w) ∧
          ∀ w : IndexedFeed.Transformation (⟨I, f⟩ : Σ I : FintypeCat.{u}, RationalFeed I)
              ⟨I, f⟩,
            IsPolygonTransformation i j p f f w →
              ∃ c : Circle, quantumIntertwiner ħ w = (c : ℂ) • ContinuousLinearMap.id ℂ _) ∧
      (∀ (f g : Σ I : FintypeCat.{u}, RationalFeed I)
        (c c' : IndexedFeed.Transformation f g),
        IsSameMorphism c c' →
          ∃ l : Circle, quantumIntertwiner ħ c = (l : ℂ) • quantumIntertwiner ħ c') ∧
      (∀ (f g h : Σ I : FintypeCat.{u}, RationalFeed I) (c₁ : IndexedFeed.Transformation f g)
        (c₂ : IndexedFeed.Transformation g h) (c : IndexedFeed.Transformation f h),
        IsSameMorphism c (c₁.comp c₂) →
          ∃ l : Circle, quantumIntertwiner ħ c =
            (l : ℂ) • (quantumIntertwiner ħ c₁ ∘L quantumIntertwiner ħ c₂)) ∧
      ∀ i : Σ I : FintypeCat.{u}, RationalFeed I,
        ∃ ρ : saturatedModularGroup i → unitary (IndexedFeed.L2 i →L[ℂ] IndexedFeed.L2 i),
          Representation.IsProjectiveUnitary ρ ∧
            ∀ x : saturatedModularGroup i,
              (∃ c : IndexedFeed.Transformation i i, RepresentsInverse c x) ∧
              ∀ c : IndexedFeed.Transformation i i, RepresentsInverse c x →
                ∃ l : Circle,
                  (ρ x : IndexedFeed.L2 i →L[ℂ] IndexedFeed.L2 i) =
                    (l : ℂ) • quantumIntertwiner ħ c :=
  sorry

end Cluster
