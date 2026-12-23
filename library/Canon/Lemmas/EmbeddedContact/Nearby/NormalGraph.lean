/-
Families of surfaces that are graphs over holomorphic curves, and their linearised equation.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.TermOperator
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SumCurve

/-!
# Graphs over holomorphic curves

The components of a current for a structure `X` near `J` are graphs over holomorphic curves for `J`.
We put their linearised equations together to one operator on functions on the union of the curves.

## Main definitions

* `EmbeddedContact.NormalGraph α J X E`: an embedded surface for `X` that is a graph over a curve.
* `EmbeddedContact.graphsCurve G`: the union of the curves.
* `EmbeddedContact.graphsOperator G δ hθ`: the deformed linearised equation of all the surfaces.
* `EmbeddedContact.RigidCurrent.toNormalGraph`: the curve of a rigid current.
-/

universe u

open Complex FarFloer.Taubes Function FurtherProofs.InstantonKnot SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An embedded surface, complex for the structure `X`, that is the graph of a function over a
holomorphic curve for `J`, in a frame of its normal bundle. -/
structure NormalGraph (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) (E : TangentBundle (𝓡 3) M → M) where
  /-- The curve. -/
  curve : Parametrisation M
  [compactSpace : CompactSpace curve.Domain]
  [t2Space : T2Space curve.Domain]
  [isManifold : IsManifold 𝓘(ℂ) ω curve.Domain]
  /-- The signs of the ends. -/
  side : curve.Domain → ℤˣ
  /-- The turns of the vector field at the ends. -/
  turn : curve.Domain → ℤ
  /-- The frame of the normal bundle. -/
  frame : curve.Domain → ℝ × Space
  /-- A vector field without zeros. -/
  field : curve.Domain → ℂ
  /-- The term of order zero of the linearised equation of the curve. -/
  potential : curve.Domain → ℂ →L[ℝ] ℂ
  /-- Its limits at the ends. -/
  limit : curve.Domain → ℝ → ℂ →L[ℝ] ℂ
  /-- The size of the functions. -/
  radius : ℝ
  /-- The function. -/
  function : curve.Domain → ℂ
  isFramedCurve : IsFramedCurve α J curve side turn frame field potential limit
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ function curve.interior
  exists_lt : ∃ r < radius, ∀ z ∈ curve.interior, ‖fieldJet field function z‖ ≤ r
  exists_isNormalBox : ∃ (n : ℕ) (x₀ : Fin n → M) (κ : Fin n → ℂ → curve.Domain)
    (Ω : Fin n → Set ℂ), (∀ j, IsNormalBox α J E curve frame field radius (x₀ j) (κ j) (Ω j)) ∧
      curve.interior ⊆ ⋃ j, κ j '' Ω j
  hasComplexPlanes : HasComplexPlanes X (moved E curve (frameSection α J curve frame function ()))
  injOn : InjOn (moved E curve (frameSection α J curve frame function ())).map curve.interior

namespace NormalGraph

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M}

/-- The points of the surface. -/
def map (C : NormalGraph α J X E) : C.curve.Domain → ℝ × M :=
  (moved E C.curve (frameSection α J C.curve C.frame C.function ())).map

end NormalGraph

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {n : ℕ}
  (G : Fin n → NormalGraph α J X E)

/-- The union of the curves. -/
def graphsCurve : Parametrisation M := sumCurve (.refl (Fin n)) fun k => (G k).curve

instance : CompactSpace (graphsCurve G).Domain :=
  have (k : Fin n) := (G k).compactSpace
  inferInstanceAs (CompactSpace (Σ k, (G k).curve.Domain))

instance : T2Space (graphsCurve G).Domain :=
  have (k : Fin n) := (G k).t2Space
  inferInstanceAs (T2Space (Σ k, (G k).curve.Domain))

instance : IsManifold 𝓘(ℂ) ω (graphsCurve G).Domain := isManifold_sumCurve fun k => (G k).isManifold

/-- The vector fields on the curves. -/
theorem isSurfaceField_graphs : IsSurfaceField (graphsCurve G) (onSum (.refl _) fun k => (G k).side)
    (onSum (.refl _) fun k => (G k).turn) (onSum (.refl _) fun k => (G k).field) :=
  .sum fun k => (G k).isFramedCurve.isSurfaceField

/-- The linearised equations of the surfaces, made complex linear at the heights at which `θ` is
one, where `δ` is subtracted. -/
def graphsTerm (δ : ℝ) (θ : ℝ → ℝ) : (graphsCurve G).Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  onSum (.refl _) fun k =>
    deformedTerm α J X E (G k).curve (G k).frame (G k).field (G k).function δ θ

/-- The functions of class `L²_1` on the curves. -/
abbrev GraphsSobolev : Type := SobolevField (isSurfaceField_graphs G)

/-- The square integrable functions on the curves. -/
abbrev GraphsSquare : Type := SquareField (isSurfaceField_graphs G)

variable {G} in
/-- The operator of the deformed linearised equations of the surfaces. -/
def graphsOperator {δ : ℝ} {θ : ℝ → ℝ} (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ)) :
    GraphsSobolev G →L[ℝ] GraphsSquare G :=
  termOperator (isSurfaceField_graphs G) h

end EmbeddedContact
