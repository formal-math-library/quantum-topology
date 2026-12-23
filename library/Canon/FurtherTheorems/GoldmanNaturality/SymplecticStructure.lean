/-
Symplectic structures on a space of classes of representations, its singular points included.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Symplectic structures on spaces of representations

The space `Hom(π, G)/G` of classes of representations of a group in a Lie group is singular in
general.  A symplectic structure on it has a form on every Zariski tangent space, not only at the
smooth points.

## Main definition

* `FurtherTheorems.GoldmanNaturality.IsSymplecticStructure I σ`: the pairing `σ` is such a structure.
-/

open Filter Goldman groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GoldmanNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π]

/-- The pairing `σ` of cocycles is a **symplectic structure** on the space `Hom(π, G)/G` of classes
of representations of `π` in the Lie group `G`, singular points included.  The Zariski tangent space
at the class of `φ` is the first cohomology of `π` in the Lie algebra twisted by `Ad ∘ φ`, and there
`σ φ` is a nondegenerate alternating form.  These forms vary continuously with the class, and on
every smooth family of representations, hence on every stratum, they are a smooth closed 2-form.

See more: goldman-symplectic-nature p.2
See more: goldman-symplectic-nature p.6
Convention: a stratum is read in smooth families with parameters from an open subset of `ℝⁿ`, whose tangent vectors are the velocities, translated to the identity from the right; smooth stands for analytic; continuity is asked along sequences, and makes conjugate representations have the same form; only the values of `σ φ` on cocycles matter. -/
structure IsSymplecticStructure
    (σ : (π →* G) → (π → GroupLieAlgebra I G) → (π → GroupLieAlgebra I G) → ℝ) : Prop where
  /-- The form on each Zariski tangent space is alternating and nondegenerate. -/
  exists_form : ∀ φ : π →* G,
    ∃ β : LinearMap.BilinForm ℝ (H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ))),
      β.IsAlt ∧ β.Nondegenerate ∧
        ∀ u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)),
          β (H1π _ u) (H1π _ v) = σ φ u v
  /-- The forms are continuous on the space of classes: if representations and cocycles converge
  after conjugation, then so do the values of the forms. -/
  tendsto : ∀ (k : ℕ → G) (φ : ℕ → π →* G) (φ₀ : π →* G)
    (u v : ∀ n, cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (φ n))))
    (u₀ v₀ : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ₀))),
    (∀ γ, Tendsto (fun n => k n * φ n γ * (k n)⁻¹) atTop (𝓝 (φ₀ γ))) →
      (∀ γ, Tendsto (fun n => LieGroup.adRepresentation I G (k n) (u n γ)) atTop (𝓝 (u₀ γ))) →
        (∀ γ, Tendsto (fun n => LieGroup.adRepresentation I G (k n) (v n γ)) atTop (𝓝 (v₀ γ))) →
          Tendsto (fun n => σ (φ n) (u n) (v n)) atTop (𝓝 (σ φ₀ u₀ v₀))
  /-- On the tangent vectors of a smooth family the forms are a smooth closed 2-form. -/
  closed : ∀ (n : ℕ) (V : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → π →* G),
    IsOpen V → (∀ γ, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (fun y => ψ y γ) V) →
      ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ η V ∧ (∀ y ∈ V, extDeriv η y = 0) ∧
          ∀ y ∈ V, ∀ a b, η y ![a, b] =
            σ (ψ y) (velocity I fun t : ℝ => ψ (y + t • a)) (velocity I fun t : ℝ => ψ (y + t • b))

end FurtherTheorems.GoldmanNaturality
