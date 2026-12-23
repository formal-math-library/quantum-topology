/-
Holomorphic curves with boundary on a totally real threefold, and operators along them.
-/
import Canon.Lemmas.BareCurves.Linear.Dbar
import Canon.Geometry.Manifold.AlmostComplex

/-!
# Operators along a holomorphic curve with boundary

Let `u` be an immersed holomorphic curve with boundary on a totally real threefold.  A field `π` of
complex projections of the tangent spaces of `X` along `u` has for its images a complex vector
bundle over the curve, and at the boundary the projections of the tangent vectors of the threefold
are a real form of it.  The Cauchy-Riemann operators of this bundle are the linearised equation,
projected, with a term of order zero.

## Main definitions

* `BareCurves.IsBorderedCurve J i u`: the curves.
* `BareCurves.IsSubbundle J i u π`: the bundles.
* `BareCurves.bundleSections`, `BareCurves.bundleForms`, `BareCurves.bundlePotentials`: their
  sections with the boundary condition, the forms and the terms of order zero.
* `BareCurves.bundleOperator`: the operators.
* `BareCurves.IsRealVolume J i u Ω`: complex volume forms that are real on the threefold.
-/

open Set SkeinCount SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X) (u : S → X)

/-- The immersed holomorphic curve `u` in the almost complex manifold `X` of dimension six has its
boundary on the embedded totally real threefold `i`. -/
structure IsBorderedCurve : Prop where
  isAlmostComplexStructure : IsAlmostComplexStructure J
  finrank_eq : Module.finrank ℝ E = 6
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i
  isTotallyReal : ∀ m v w,
    threefoldDeriv (E := E) i m v = structureAt J (i m) (threefoldDeriv i m w) → v = 0
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u
  isHolomorphic : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v)
  injective : ∀ p, Function.Injective (curveDeriv (E := E) u p)
  mapsTo : MapsTo u ((𝓡∂ 2).boundary S) (range i)

/-- The smooth field `π` of complex projections of the tangent spaces of `X` along `u` carries the
tangent vectors of the threefold at the boundary to totally real subspaces. -/
structure IsSubbundle (π : S → E →L[ℝ] E) : Prop where
  isSmoothAlong : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => π p (w p)
  apply_apply : ∀ p e, π p (π p e) = π p e
  map_structure : ∀ p e, π p (structureAt J (u p) e) = structureAt J (u p) (π p e)
  isTotallyReal : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v w,
    π p (threefoldDeriv i m v) = structureAt J (u p) (π p (threefoldDeriv i m w)) →
      π p (threefoldDeriv i m v) = 0

/-- The smooth fields in the images of `π` that are, at the boundary, images of tangent vectors of
the threefold. -/
def bundleSections (π : S → E →L[ℝ] E) : Set (S → E) :=
  {w | IsSmoothAlong u w ∧ (∀ p, π p (w p) = w p) ∧
    ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = π p (threefoldDeriv i m v)}

/-- The smooth antilinear forms on the surface with values in the images of `π`. -/
def bundleForms (π : S → E →L[ℝ] E) : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  {f | ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
    ∀ p v, π p (f p v) = f p v ∧ f p (turn v) = -structureAt J (u p) (f p v)}

/-- The smooth terms of order zero from fields along `u` to forms with values in the images of
`π`. -/
def bundlePotentials (π : S → E →L[ℝ] E) :
    Set (S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  {A | ∀ w, IsSmoothAlong u w → (fun p => A p (w p)) ∈ bundleForms J u π}

/-- The operator `w ↦ π (D w) + A w`, where `D` is the linearised equation. -/
def bundleOperator (π : S → E →L[ℝ] E) (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
    (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  (π p).comp (linearisedEquation J u w p) + A p (w p)

/-- The complex volume forms `Ω` of `X` along the curve `u` are smooth, have no zeros, and are real
on the threefold at the boundary. -/
structure IsRealVolume (Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ) : Prop where
  contMDiff : ∀ a : Fin 3 → S → E, (∀ k, IsSmoothAlong u (a k)) →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => Ω p fun k => a k p
  map_structure : ∀ p v, Ω p (Function.update v 0 (structureAt J (u p) (v 0))) =
    Complex.I * Ω p v
  ne_zero : ∀ p, Ω p ≠ 0
  im_eq_zero : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
    (Ω p fun k => threefoldDeriv i m (v k)).im = 0

end BareCurves

end
