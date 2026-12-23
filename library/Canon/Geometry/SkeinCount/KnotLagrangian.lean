/-
Lagrangians of a knot in the resolved conifold.
-/
import Canon.Geometry.Conifold.SolidTorus

/-!
# Knot Lagrangians

## Main definitions

* `ConifoldTransition.IsKnotLagrangian`: the Lagrangians that the conifold transition attaches
  to a knot.
-/

open Real
open scoped ContDiff

noncomputable section

namespace ConifoldTransition

/-- The solid torus `i` is a **Lagrangian `L_K` of the knot `γ`** in the resolved conifold with
Kähler form `η`: a proper Lagrangian solid torus off the zero section, of Maslov class zero, with
end asymptotic to the cone over the unit conormal of `γ`, and isotopic, through proper solid tori
off the zero section with ends asymptotic to the same cone, to the image under the conifold
transition of the conormal shifted off the sphere in the direction of the knot: shifted a distance
one along the one-form dual to the unit tangent and then moved by the Liouville flow for a time
`T`, which is a shift by the distance `exp T > 0`.

See more: ekholm-shende-skeins-branes p.4
See more: ekholm-shende-skeins-branes p.44
Convention: any η-Lagrangian with these properties, as deformations need; η, the form of X, is an argument; only smoothly isotopic to the transferred shifted conormal: that one is not η-Lagrangian, as the transition changes the form (p.44), so the tori in between are not asked to be; the knot has period 2π. -/
def IsKnotLagrangian
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : Prop :=
  IsProperSolidTorus i ∧ (∀ x, i x ∈ resolvedConifold \ zeroSection) ∧
    IsLagrangianImmersion resolvedConifoldTangent η i ∧ HasZeroMaslovClass i ∧
    IsAsymptoticToConeInConifold (unitConormal γ) i ∧
    ∃ (iM : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (T : ℝ)
      (F : ℝ → ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)),
      IsProperSolidTorus iM ∧ Set.range iM = displacedConormal γ (fun t => ‖deriv γ t‖) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => F p.1 p.2) ∧
      (∀ x, F 0 x = conifoldMap (liouvilleFlow T (iM x))) ∧ (∀ x, F 1 x = i x) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, IsProperSolidTorus (F u) ∧
        IsAsymptoticToConeInConifold (unitConormal γ) (F u) ∧
        ∀ x, F u x ∈ resolvedConifold \ zeroSection

end ConifoldTransition
