import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Geometry.Manifold.MFDeriv.Defs


open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X]

namespace OpenPartialHomeomorph

def IsHolomorphicCompatible (e e' : OpenPartialHomeomorph X ℂ) : Prop :=
  DifferentiableOn ℂ (e'.symm.trans e) (e'.symm.trans e).source ∧
    ∀ w ∈ (e'.symm.trans e).source, deriv (e'.symm.trans e) w ≠ 0

end OpenPartialHomeomorph

def IsHolomorphicAtlas (A : Set (OpenPartialHomeomorph X ℂ)) : Prop :=
  (∀ x : X, ∃ e ∈ A, x ∈ e.source) ∧ ∀ e ∈ A, ∀ e' ∈ A, e.IsHolomorphicCompatible e'

variable (X) in
structure HolomorphicAtlas where
  charts : Set (OpenPartialHomeomorph X ℂ)
  isHolomorphicAtlas : IsHolomorphicAtlas charts

namespace HolomorphicAtlas

def Equivalent (A B : HolomorphicAtlas X) : Prop :=
  IsHolomorphicAtlas (A.charts ∪ B.charts)

def IsHolomorphicOn (A : HolomorphicAtlas X) (f : X → ℂ) (U : Set X) : Prop :=
  IsOpen U ∧ ∀ e ∈ A.charts, DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

end HolomorphicAtlas

variable (X) in
def ComplexStructure : Type _ :=
  Quot (HolomorphicAtlas.Equivalent (X := X))

def HolomorphicAtlas.complexStructure (A : HolomorphicAtlas X) : ComplexStructure X :=
  Quot.mk _ A

namespace RiemannSurface

variable [ChartedSpace ℂ X]

def MeromorphicAt [RiemannSurface X] (f : X → ℂ) (x : X) : Prop :=
  _root_.MeromorphicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

def MeromorphicOn [RiemannSurface X] (f : X → ℂ) (V : Set X) : Prop :=
  ∀ x ∈ V, RiemannSurface.MeromorphicAt f x

/-- The order `ord_P(f)` of a function `f : X → ℂ` at a point `P` of a Riemann surface `X`: the
order at the image of `P` of `f` read in the chart at `P`, a function of one complex variable.
It is `m` at a zero of order `m`, `-m` at a pole of order `m`, and `0` where `f` is holomorphic
and non-zero. Neither compactness nor connectedness of `X` is assumed.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.20.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definition 1.4;
Looijenga, Riemann Surfaces
Convention: a function vanishing identically near `P` has order `⊤`, and a function not meromorphic at `P` has order `0`; both lie outside the usual domain, the meromorphic functions that are not identically zero. -/
noncomputable def order [RiemannSurface X] (f : X → ℂ) (P : X) : WithTop ℤ :=
  meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P P)

variable (X) in
/-- An isomorphism of Riemann surfaces, or biholomorphism, from `X` to `Y`: a bijection which is
holomorphic and whose inverse is holomorphic.
See more: standard textbooks -/
structure Biholomorph [RiemannSurface X] (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] extends X ≃ Y where
  mdifferentiable_toFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  mdifferentiable_invFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) invFun

end RiemannSurface
