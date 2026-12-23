/-
The normal deformation operator of the curves of a holomorphic current in a symplectisation, and
its deformation towards a complex linear operator.
-/
import Canon.EmbeddedContact.Index
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The normal operator of curves

Let `J` be compatible with the contact form `α`.  The symplectisation then has the structure
`J̃ (a, v) = (-α v, a R + J v)` and the invariant metric `g = ds² + α ⊗ α + dα (·, J ·)`.  The
normal bundle of an immersed curve `u` is realised as the orthogonal complement of its tangent
planes, which `J̃` preserves.  A normal section is thus a map from the surface to pairs of a
number and a tangent vector of `M` at the point of the curve.

The normal operator `D` sends such a section to the orthogonal part of the linearisation of
`du + J̃ ∘ du ∘ i`, read in the chart at the point, a form of type `(0,1)` on the surface.  For a
real function `b` on the surface it is deformed to `D - (b/2) (D + J̃ D J̃)`: the operator itself
for `b = 0` and its complex linear part for `b = 1`.

The sections decay exponentially where the height tends to plus infinity and grow less than every
exponential where it tends to minus infinity, as in monopole Floer theory, so that the operators
are Fredholm also where the complex linear part is degenerate at an end.

## Main definitions

* `FarFloer.Taubes.normalSections`, `normalTargets`, `normalForms`: the spaces.
* `FarFloer.Taubes.normalOperator α J u b`: the deformed normal operator of a family of curves.
* `FarFloer.Taubes.translationField α J u`: the normal part of the translation.
-/

universe u

open scoped Manifold ContDiff
open Set EmbeddedContact

noncomputable section

namespace FarFloer.Taubes

/-- Euclidean three-space, the model of the manifold. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Multiplication by the imaginary unit, as a real linear map. -/
def mulI : ℂ →L[ℝ] ℂ :=
  Complex.I • ContinuousLinearMap.id ℝ ℂ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The one-form `α` at `x` as a linear form on the model space. -/
def contactCovector (x : M) : Space →L[ℝ] ℝ :=
  (show Space [⋀^Fin 1]→L[ℝ] ℝ from α x).toContinuousLinearMap 0 0

/-- The Reeb vector at `x`: some vector with `α = 1` and `dα (R, ·) = 0`, the only one for a
contact form. -/
def reebVector (x : M) : Space :=
  Classical.epsilon fun v : Space => Manifold3.IsReebVector α x v

/-- The structure `(a, v) ↦ (-α v, a R + J v)` of the symplectisation at a point over `x`. -/
def complexStructure (x : M) : ℝ × Space →L[ℝ] ℝ × Space :=
  (-(contactCovector α x).comp (ContinuousLinearMap.snd ℝ ℝ Space)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (reebVector α x) +
      (show Space →L[ℝ] Space from J x).comp (ContinuousLinearMap.snd ℝ ℝ Space))

/-- The structure of the symplectisation at the point with coordinates `y` in the chart at `x₀`,
read in that chart. -/
def structureInChart (x₀ : M) (y : Space) : ℝ × Space →L[ℝ] ℝ × Space :=
  let x := (extChartAt (𝓡 3) x₀).symm y
  ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x x₀ x)).comp
    ((complexStructure α J x).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x₀ x x)))

/-- The metric `ds² + α ⊗ α + dα (·, J ·)` at a point over `x`, as the linear form that pairs
with `e`. -/
def metricForm (x : M) (e : ℝ × Space) : ℝ × Space →L[ℝ] ℝ :=
  e.1 • ContinuousLinearMap.fst ℝ ℝ Space +
    ((contactCovector α x e.2) • contactCovector α x +
      ((show Space [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α x).toContinuousLinearMap
        ![e.2, 0] 1).comp (show Space →L[ℝ] Space from J x)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space)

/-- The length of a tangent vector of the symplectisation at a point over `x`. -/
def metricLength (x : M) (e : ℝ × Space) : ℝ :=
  Real.sqrt (metricForm α J x e e)

/-- The differential of the map `v` at `z`. -/
def curveDeriv (v : Parametrisation M) (z : v.Domain) : ℂ →L[ℝ] ℝ × Space :=
  (v.heightDeriv z).prod (v.projDeriv z)

/-- The *normal part* at `z` of a tangent vector at the point of the curve: less its components
along the images of `1` and `i`, which are orthogonal for a holomorphic curve. -/
def normalPart (v : Parametrisation M) (z : v.Domain) : ℝ × Space →L[ℝ] ℝ × Space :=
  ContinuousLinearMap.id ℝ (ℝ × Space) - ∑ h ∈ ({1, Complex.I} : Finset ℂ),
    ((metricForm α J (v.map z).2 (curveDeriv v z h) (curveDeriv v z h))⁻¹ •
        metricForm α J (v.map z).2 (curveDeriv v z h)).smulRight (curveDeriv v z h)

/-- The derivative at `z` of the section `η` along the curve, read in the chart at the point. -/
def alongDeriv (v : Parametrisation M) (η : v.Domain → ℝ × Space) (z : v.Domain) :
    ℂ →L[ℝ] ℝ × Space :=
  (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (η z').1) z).prod
    (sectionDeriv (fun z' => (v.map z').2) (fun z' => (η z').2) z)

/-- The linearisation at the curve of `du + J̃ ∘ du ∘ i` along the section `η`, at `z`, in the
chart at the point of the curve. -/
def linearisedEquation (v : Parametrisation M) (η : v.Domain → ℝ × Space) (z : v.Domain) :
    ℂ →L[ℝ] ℝ × Space :=
  let x := (v.map z).2
  alongDeriv v η z + (complexStructure α J x).comp ((alongDeriv v η z).comp mulI) +
    (fderiv ℝ (structureInChart α J x) (extChartAt (𝓡 3) x x) (η z).2).comp
      ((curveDeriv v z).comp mulI)

variable {ι : Type*} (u : ι → Parametrisation M)

/-- Sections along the curves: a number and a vector at the point of the manifold. -/
abbrev SectionAlong : Type _ := (k : ι) → (u k).Domain → ℝ × Space

/-- One-forms on the surfaces with values along the curves. -/
abbrev FormAlong : Type _ := (k : ι) → (u k).Domain → ℂ →L[ℝ] ℝ × Space

/-- The complex structure on sections along the curves. -/
def rotateSection (η : SectionAlong u) : SectionAlong u := fun k z =>
  complexStructure α J ((u k).map z).2 (η k z)

/-- The complex structure on forms along the curves. -/
def rotateForm (f : FormAlong u) : FormAlong u := fun k z =>
  (complexStructure α J ((u k).map z).2).comp (f k z)

/-- The *admitted normal sections*: zero at the punctures, smooth and normal off them, decaying
exponentially in the height where it is positive and growing less than every exponential of it
where it is negative. -/
def normalSections : Set (SectionAlong u) :=
  {η | ∀ k, (∀ z ∈ (u k).punctures, η k z = 0) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (η k z).1) (u k).interior ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨((u k).map z).2, (η k z).2⟩ : TangentBundle (𝓡 3) M)) (u k).interior ∧
    (∀ z ∈ (u k).interior, normalPart α J (u k) z (η k z) = η k z) ∧
    (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ (u k).interior, 0 ≤ ((u k).map z).1 →
      metricLength α J ((u k).map z).2 (η k z) ≤ C * Real.exp (-δ * ((u k).map z).1)) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ (u k).interior, ((u k).map z).1 ≤ 0 →
      metricLength α J ((u k).map z).2 (η k z) ≤ C * Real.exp (-ε * ((u k).map z).1)}

/-- The value of the form `f` at the point with coordinate `w` in the chart at `z₀` on the first
coordinate vector of that chart. -/
def chartValue {k : ι} (f : (u k).Domain → ℂ →L[ℝ] ℝ × Space) (z₀ : (u k).Domain) (w : ℂ) :
    ℝ × Space :=
  f ((chartAt ℂ z₀).symm w)
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (1 : ℂ))

/-- The *admitted right-hand sides*: forms of type `(0,1)` with normal values, zero at the
punctures, smooth off them, and with the same bounds as the sections, relative to the length that
the curve gives to tangent vectors of the surface. -/
def normalTargets : Set (FormAlong u) :=
  {f | ∀ k, (∀ z ∈ (u k).punctures, f k z = 0) ∧
    (∀ z₀ ∈ (u k).interior,
      let S := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' (u k).interior
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : ℂ => (chartValue u (f k) z₀ w).1) S ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun w : ℂ => (⟨((u k).map ((chartAt ℂ z₀).symm w)).2, (chartValue u (f k) z₀ w).2⟩ :
          TangentBundle (𝓡 3) M)) S) ∧
    (∀ z ∈ (u k).interior, ∀ h : ℂ, normalPart α J (u k) z (f k z h) = f k z h ∧
      f k z (Complex.I * h) = -complexStructure α J ((u k).map z).2 (f k z h)) ∧
    (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ (u k).interior, ∀ h : ℂ, 0 ≤ ((u k).map z).1 →
      metricLength α J ((u k).map z).2 (f k z h) ≤
        C * Real.exp (-δ * ((u k).map z).1) *
          metricLength α J ((u k).map z).2 (curveDeriv (u k) z h)) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ (u k).interior, ∀ h : ℂ, ((u k).map z).1 ≤ 0 →
      metricLength α J ((u k).map z).2 (f k z h) ≤
        C * Real.exp (-ε * ((u k).map z).1) *
          metricLength α J ((u k).map z).2 (curveDeriv (u k) z h)}

/-- The admitted forms on sections: a linear form of the value at one point off the punctures. -/
def normalForms : Set (SectionAlong u → ℝ) :=
  {q | ∃ k, ∃ z ∈ (u k).interior, ∃ w : ℝ × Space →L[ℝ] ℝ, q = fun η => w (η k z)}

open Classical in
/-- The normal part of the linearised equation along a section; zero at the punctures. -/
def normalEquation (η : SectionAlong u) : FormAlong u := fun k z =>
  if z ∈ (u k).punctures then 0
  else (normalPart α J (u k) z).comp (linearisedEquation α J (u k) (η k) z)

/-- The *normal deformation operator* of the curves `u`, deformed by the functions `b`: a normal
section `η` goes to `D η - (b/2) (D η + J̃ D (J̃ η))`, where `D η` is the normal part of the
linearised Cauchy–Riemann equation along `η`, a form of type `(0,1)`.  It is `D` for `b = 0` and
the complex linear part of `D` for `b = 1`.

See more: Hutchings, Lecture notes on embedded contact homology, §3.1 ; standard
Convention: `b = 0` gives the normal operator, `b = 1` its complex linear part; normal means orthogonal for `ds² + α² + dα(·, J·)`; the equation is `du + J̃ du i = 2 ∂̄u`; meant for immersed holomorphic curves, where the chart drops out: junk values elsewhere, zero at punctures; curves taken one by one. -/
def normalOperator (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u) : FormAlong u :=
  fun k z => normalEquation α J u η k z -
    (b k z / 2) • (normalEquation α J u η k z +
      rotateForm α J u (normalEquation α J u (rotateSection α J u η)) k z)

open Classical in
/-- The normal part of the translation `∂/∂s` along the curves; zero at the punctures. -/
def translationField : SectionAlong u := fun k z =>
  if z ∈ (u k).punctures then 0 else normalPart α J (u k) z (1, 0)

end FarFloer.Taubes

end
