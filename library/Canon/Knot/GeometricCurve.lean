/-
The geometric component of the A-polynomial of a hyperbolic knot as a compact Riemann surface.
-/
import Canon.APolynomial
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Knot.PeripheralPair
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The geometric component

Among the curves in the zero set of the A-polynomial of a hyperbolic knot, the geometric component
is the one that carries the eigenvalues `m` of the meridian and `l` of the longitude under the
deformations of the discrete faithful representation.  The A-polynomial is even in `m`, and its
components are taken in the variables `x = m ^ 2` and `l`.  The spectral curve of a component is a
compact Riemann surface `X` that parametrises it, with the functions `x` and `l`.  On that of the
geometric component the complete structure is a marked point, where `m = l = -1`.

## Main definition

* `Knot.IsGeometricCurve K x l c`: the surface with `x`, `l` and the point `c` is this.
-/

noncomputable section

open Metric Filter
open scoped Manifold Topology

namespace Knot

open scoped MatrixGroups in
/-- The Riemann surface `X`, with the functions `x = m ^ 2` and `l`, is the spectral curve of the
geometric component of the A-polynomial of `K`, and `c` is the point of the complete structure: `X`
is compact and connected, `x` and `l` are meromorphic, `(l, m)` is a zero of the A-polynomial, and
`(l, x)` is one to one, all this off a finite set; near `c`, where `m = l = -1`, the eigenvalues of
the meridian and the longitude, on a common eigenvector, of a continuous family of representations of
the knot group in `SL(2, ℂ)` are `m` and `l`, the member at `c` being discrete and faithful in
`PSL(2, ℂ)`; and `x` is not constant near `c`.

See more: borot-eynard-all-order-asymptotics p.8
See more: borot-eynard-all-order-asymptotics p.10
See more: borot-eynard-all-order-asymptotics p.17
See more: borot-eynard-all-order-asymptotics p.34
Convention: stated for all knots, the page's knots are hyperbolic; `x`, `l` finite-valued, Lean's value at poles; either complex conjugate branch; by the identity theorem the image lies in one component of the A-polynomial, whose equation is `A(m ^ 2, l) = 0`. -/
structure IsGeometricCurve {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x l : X → ℂ) (c : X) :
    Prop where
  /-- `X` is a Riemann surface. -/
  surface : RiemannSurface X
  /-- It is compact. -/
  compact : CompactSpace X
  /-- It is connected. -/
  connected : ConnectedSpace X
  /-- `x` and `l` are meromorphic, without removable singularities. -/
  meromorphic : ∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧
    MeromorphicNFAt (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)
  /-- The map to the plane is one to one off a finite set. -/
  injOn : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun p => (l p, x p)) sᶜ
  /-- The A-polynomial vanishes on `X`, off a finite set, which may hold the poles. -/
  aPolynomial : ∃ A, IsAPolynomial K A ∧
    ∀ᶠ p in cofinite, ∀ m, m ^ 2 = x p → MvPolynomial.aeval ![l p, m] A = 0
  /-- `x` is not constant near `c`. -/
  nonconstant : ∀ᶠ p in 𝓝[≠] c, x p ≠ 1
  /-- Near `c` the functions come from the deformations of a discrete faithful representation of the
  group of the knot, and at `c` the eigenvalues of the meridian and the longitude are `-1`. -/
  deforms_faithful : ∃ (y : K.complement) (μ ℓ : FundamentalGroup K.complement y)
    (ρ : X → (FundamentalGroup K.complement y →* SL(2, ℂ))), IsPeripheralPair K μ ℓ ∧
      (∀ γ, ∀ᶠ p in 𝓝 c, ContinuousAt (fun q => ρ q γ) p) ∧
      FockGoncharov.IsDiscreteFaithful
        ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ c)) ∧
      (ρ c μ) 0 0 = -1 ∧ (ρ c ℓ) 0 0 = -1 ∧
      ∀ᶠ p in 𝓝 c, (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧
        (ρ p ℓ) 0 0 = l p ∧ (ρ p μ) 0 0 ^ 2 = x p

/-- At the complete structure `x = 1`. -/
theorem IsGeometricCurve.map_point {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x l : X → ℂ} {c : X}
    (h : IsGeometricCurve K x l c) : x c = 1 := by
  obtain ⟨y, μ, ℓ, ρ, -, -, -, hμ, -, hev⟩ := h.deforms_faithful
  rw [← hev.self_of_nhds.2.2.2, hμ, neg_one_sq]

end Knot

end
