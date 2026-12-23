/-
Paths of almost complex structures on the resolved conifold.
-/
import Canon.Lemmas.BareCurves.EndPrimitive
import Canon.Lemmas.BareCurves.Phase
import Canon.Lemmas.BareCurves.TamePath

/-!
# Paths in the resolved conifold

The curves in the resolved conifold with boundary on the Lagrangian of a knot are counted along a
path of almost complex structures.  At its end they lie in a part that is the cotangent bundle of a
ball in three-space, without its zero section.

## Main definitions

* `BareCurves.cayleyPath A B`: the path from one complex structure to another.
* `BareCurves.IsStandard e J`, `BareCurves.IsRestriction e σ β`: structures and forms that are
  standard in an embedding.
* `BareCurves.IsLagrangianPath i w σ J`: tame paths for which one threefold stays Lagrangian.
* `BareCurves.IsCutArea τ F`: the area form of the line, cut off near a threefold.
* `BareCurves.flatPoint`: the cotangent bundle of three-space in the resolved conifold.
* `BareCurves.IsFlatOn e J κ O`: almost complex structures with a constant slope there.

This file contains definitions for lemmas only.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (areaForm)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Cayley's path** from the complex structure `A` to the complex structure `B`. -/
def cayleyPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] E) (t : ℝ) :
    E →L[ℝ] E :=
  (1 - t • (Ring.inverse (A + B) * (B - A))) * A *
    Ring.inverse (1 - t • (Ring.inverse (A + B) * (B - A)))

/-- The cotangent bundle of three-space off its zero section, as a part of the resolved conifold:
the covector `y` at the point `x`, carried to the three-sphere and through the transition. -/
def flatPoint (q : Phase) : Coord :=
  conifoldMap (spherePoint q.1, ((1 + ‖q.1‖ ^ 2) / 2) ^ 2 • fderiv ℝ spherePoint q.1 q.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Over the covectors `O` the almost complex structure `J` is **flat** with the slope `κ`: it is
`∂_x ↦ -κ |y| ∂_y`. -/
def IsFlatOn (e : X → Coord) (J : EndoField E X) (κ : ℝ) (O : Set Phase) : Prop :=
  ∀ q ∈ O, ∀ x, e x = flatPoint q → ∀ (v : Phase) (u : TangentSpace 𝓘(ℝ, E) x),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x u = fderiv ℝ flatPoint q v →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x u) =
        fderiv ℝ flatPoint q (slopeStructure (κ * ‖q.2‖) v)

/-- In the embedding `e` the almost complex structure `J` is that of the resolved conifold. -/
def IsStandard (e : X → Coord) (J : EndoField E X) : Prop :=
  ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
    complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- In the embedding `e` the symplectic form `σ` is the restriction of `β`. -/
def IsRestriction (e : X → Coord) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ x v w, σ.toFun x ![v, w] = β (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w]

variable [FiniteDimensional ℝ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A Lagrangian path**: a tame path of forms and almost complex structures on `X` for which one
threefold stays Lagrangian. -/
structure IsLagrangianPath (i : M → X) (w : ℝ → X → V) (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X)
    (J : ℝ → EndoField E X) : Prop extends IsTamePath (range i) w σ J where
  isSmoothFamily : ∀ t, IsSmoothFamily J t
  isContinuousFamily : IsContinuousFamily σ J
  isLagrangianEmbedding : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i

/-- The closed two-form `τ` of the resolved conifold is the area form of the line near the zero
section, vanishes near the threefold that `F` parametrises, and is bounded near infinity. -/
structure IsCutArea (τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ)
    (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop where
  contDiffAt : ∀ x ∈ resolvedConifold, ContDiffAt ℝ ∞ τ x
  extDeriv_eq : ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x,
    ∀ v ∈ resolvedConifoldTangent x, ∀ w ∈ resolvedConifoldTangent x,
      _root_.extDeriv τ x ![u, v, w] = 0
  eq_areaForm : ∃ r > 0, ∀ x ∈ resolvedConifold, level x < r → ∀ u ∈ resolvedConifoldTangent x,
    ∀ v ∈ resolvedConifoldTangent x, τ x ![u, v] = areaForm x ![u, v]
  eq_zero : ∃ ε > 0, ∀ p, ∀ x ∈ resolvedConifold,
    ‖x.2 - (conifoldMap (F p)).2‖ < ε * ‖(conifoldMap (F p)).2‖ → ∀ u ∈ resolvedConifoldTangent x,
      ∀ v ∈ resolvedConifoldTangent x, τ x ![u, v] = 0
  exists_le : ∃ B, ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x,
    ∀ v ∈ resolvedConifoldTangent x, |τ x ![u, v]| ≤ B * ‖u‖ * ‖v‖
  isConicalOn : IsConicalOn (fun _ => τ) univ

end BareCurves
