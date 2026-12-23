/-
The twisted character variety of a surface as a complex symplectic manifold.
-/
import Canon.TopologicalTheories.SkeinFloer.TwistedSurface
import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian

/-!
# The twisted character variety

The group of a surface without a point `w` is free on standard generators `aᵢ, bᵢ`, and `∏ [aᵢ, bᵢ]` is
a loop around `w`.  The representations in `SL₂(ℂ)` which take this loop to `-1`, up to conjugation,
are the points of a complex symplectic manifold.

## Main definitions

* `FurtherTheory.LagrangianFloer.TwistedRep e`: the twisted representations.
* `FurtherTheory.LagrangianFloer.IsTwistedCharacterVariety σ c`: the manifold of their classes.
-/

open FarTopology.SkeinFloer
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {π : Type u} [Group π] {n : ℕ}

/-- The twisted representations of the group `π` of a surface without a point, with standard
generators `aᵢ, bᵢ`: those that take `∏ [aᵢ, bᵢ]`, a loop around the point, to `-1`. -/
abbrev TwistedRep (e : FreeGroup (Fin n ⊕ Fin n) ≃* π) : Type u :=
  {ρ : π →* SL(2, ℂ) // ρ (e (Surface.surfaceRelator n)) = -1}

variable {e : FreeGroup (Fin n ⊕ Fin n) ≃* π}

/-- The matrices of a twisted representation at the standard generators. -/
def TwistedRep.matrices (ρ : TwistedRep e) : SurfaceTuple n := fun s => (ρ.1 (e (.of s))).1

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- The complex manifold `M` with the `2`-form `σ` is the twisted character variety of a surface: its
points are the classes `c ρ` of the twisted representations up to conjugation, and for every
holomorphic family of twisted representations the family of classes is holomorphic and pulls `σ` back
to the complex symplectic form of the twisted character variety. -/
def IsTwistedCharacterVariety (σ : (x : M) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)
    (c : TwistedRep e → M) : Prop :=
  Function.Surjective c ∧
  (∀ ρ ρ', c ρ = c ρ' ↔ ∃ A : SL(2, ℂ), ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹) ∧
  ∀ (m : ℕ) (ρ : Coord m → TwistedRep e) (t : Coord m),
    ContDiffAt ℂ ω (fun t => (ρ t).matrices) t →
      ContMDiffAt 𝓘(ℂ, Coord m) 𝓘(ℂ, E) ω (fun t => c (ρ t)) t ∧
      ∀ v w : Coord m, σ (c (ρ t)) ![mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, E) (fun t => c (ρ t)) t v,
        mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, E) (fun t => c (ρ t)) t w] =
          twistedSurfaceForm (fun t => (ρ t).matrices) t v w

end FurtherTheory.LagrangianFloer

end
