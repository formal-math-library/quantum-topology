/-
Lemmas only: the value of the curves in an open subset.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.OpenPart

/-!
# The curves in an open subset

The curves in an open subset have a value when the holomorphic ones cannot leave it.

## Main definitions

* `BareCurves.IsAdmissiblePath closes σ J i`: the paths of almost complex structures along which
  curves with boundary on the threefold `i` are counted.
* `BareCurves.IsCurveValueIn`: the functions that satisfy the relations at the nodes for the curves
  in an open subset.
* `BareCurves.IsValueIn`: the value of a function for the curves in an open subset.

This file contains definitions for lemmas only.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (closes : C(Circle, OrientedFrameBundle o) → Prop)

variable [FiniteDimensional ℝ E] in
/-- The curves with boundary on the Lagrangian `i` can be counted along the path `J` of almost
complex structures; in particular its Maslov class is zero. -/
structure IsAdmissiblePath (σ : SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X) (i : M → X) :
    Prop where
  isSpinTest : IsSpinTest closes
  isSmoothFamily : ∀ t, IsSmoothFamily J t
  isTamed : ∀ t, σ.IsTamed (J t)
  isLagrangianEmbedding : σ.IsLagrangianEmbedding (𝓡 3) i
  isClosed_range : IsClosed (range i)
  exists_isLocalDiffeomorph : ∃ d : M → EuclideanSpace ℝ (Fin 3), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d
  exists_isRealVolumeForm : ∀ t, ∃ Ω, IsRealVolumeForm (J t) i Ω
  exists_isSmoothEmbedding : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (w : X → V), IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w

variable {V : Type*} [AddCommGroup V]

/-- The function `T` of the time and the curve satisfies the relations at the nodes for the curves
in the open set `U`. -/
def IsCurveValueIn (σ : SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X) (i : M → X) (U : Set X)
    (T : ℝ × BareMap (range i) → V) : Prop :=
  ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {X' : Type}
    [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Orientation (𝓡 3) M'} {closes' : C(Circle, OrientedFrameBundle o') → Prop}
    {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : ℝ → EndoField E' X'} {i' : M' → X'} {φ : X' → X}
    {ψ : M' → M} (h : ∀ t, IsOpenPart closes' σ' (J' t) i' closes σ (J t) i φ ψ), range φ = U →
      IsCurveValue J' i' o' fun q => T (q.1, (h q.1).push q.2)

/-- The element `x` is the value of the function `f` for the curves of area `a` in the open set
`U`. -/
def IsValueIn [Module ℚ V] (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (i : M → X)
    (U : Set X) (a : ℝ) (n : ℤ) (f : BareMap (range i) → V) (x : V) : Prop :=
  ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {X' : Type}
    [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Orientation (𝓡 3) M'} {closes' : C(Circle, OrientedFrameBundle o') → Prop}
    {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'} {i' : M' → X'} {φ : X' → X}
    {ψ : M' → M} (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ), range φ = U →
      IsValue closes' (areaClass σ' a) n σ' J' (fun u => f (h.push u)) x

end BareCurves
