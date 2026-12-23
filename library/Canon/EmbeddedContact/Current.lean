/-
Holomorphic curves and currents in the symplectisation of a contact three-manifold.
-/
import Canon.Manifold3.ReebOrbit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Holomorphic currents in a symplectisation

An almost complex structure on `ℝ × M` that is compatible with a contact form `α` is invariant
under translations, sends `∂/∂s` to the Reeb vector and restricts on `ker α` to a complex
structure that is positive for `dα`.  It is thus given by its restriction `J` to `ker α`, here
extended by zero on the Reeb vector.  With `J̃` the structure on `ℝ × M`, a map `u = (a, f)` of a
Riemann surface has `du ∘ i = J̃ ∘ du` exactly when `da (i h) = -α (df h)` and
`df (i h) - J (df h)` is a multiple of the Reeb vector for every tangent vector `h`; the
multiple is then `da h`.

A curve is such a map of a connected closed Riemann surface less finitely many punctures, each
asymptotic to a cover of a closed Reeb orbit as `s` tends to plus or minus infinity, which is
somewhere injective.  A somewhere injective curve is determined by its image up to
reparametrisation, so a current, a finite sum of such curves with positive multiplicities, is
recorded as a finitely supported function on images.

## Main definitions

* `EmbeddedContact.IsCompatibleStructure α J`: `J` gives an almost complex structure compatible
  with `α`.
* `EmbeddedContact.Parametrisation M`: a Riemann surface with punctures and a map to `ℝ × M`.
* `EmbeddedContact.Parametrisation.IsCurve`: the map is a somewhere injective curve.
* `EmbeddedContact.IsCurrent α J p m 𝒞`: the current `𝒞` goes from the orbit set `p` to `m`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The endomorphisms `J` of the tangent spaces give an *almost complex structure on `ℝ × M`
compatible with `α`*: they are smooth, kill the Reeb vector, have values in `ker α`, square to
minus one there, and `dα(v, J v)` is positive for non-zero `v` in `ker α`.  The structure on
`ℝ × M` sends `(a, v)` to `(-α(v), a R + J v)`.

See more: Hutchings, Lecture notes on embedded contact homology, §1.4
Convention: the structure is given by its restriction to `ker α`, extended by zero on the Reeb vector; this determines it, as it is invariant under translation and sends `∂/∂s` to the Reeb vector. -/
def IsCompatibleStructure : Prop :=
  (∀ x₀ : M, ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        let x := (extChartAt (𝓡 3) x₀).symm z
        (tangentCoordChange (𝓡 3) x x₀ x).comp
          ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x).comp
            (tangentCoordChange (𝓡 3) x₀ x x)))
      (extChartAt (𝓡 3) x₀).target) ∧
    (∀ x v, Manifold3.IsReebVector α x v → J x v = 0) ∧
    (∀ x v, α x (fun _ => J x v) = 0) ∧
    ∀ x v, α x (fun _ => v) = 0 →
      J x (J x v) = -v ∧ (v ≠ 0 → 0 < Manifold.extDeriv (𝓡 3) α x ![v, J x v])

/-- The data of a parametrised punctured surface in `ℝ × M`: a space with charts in `ℂ`, finitely
many points of it, the punctures, and a map to `ℝ × M`, whose values at the punctures play no
part.

See more: standard textbooks
Convention: only data; that the space is a closed Riemann surface and the map a holomorphic curve with ends at Reeb orbits is `IsCurve`. -/
structure Parametrisation (M : Type u) where
  /-- The closed surface. -/
  Domain : Type
  [topology : TopologicalSpace Domain]
  [chartedSpace : ChartedSpace ℂ Domain]
  /-- The punctures. -/
  punctures : Finset Domain
  /-- The map. -/
  map : Domain → ℝ × M

namespace Parametrisation

instance (u : Parametrisation M) : TopologicalSpace u.Domain := u.topology

instance (u : Parametrisation M) : ChartedSpace ℂ u.Domain := u.chartedSpace

variable (u : Parametrisation M)

/-- The complement of the punctures. -/
def interior : Set u.Domain := (u.punctures : Set u.Domain)ᶜ

/-- The image of the punctured surface. -/
def image : Set (ℝ × M) := u.map '' u.interior

/-- The differential of the coordinate on `ℝ` at `z`. -/
def heightDeriv (z : u.Domain) : ℂ →L[ℝ] ℝ :=
  show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (u.map z').1) z

/-- The differential of the projection to `M` at `z`. -/
def projDeriv (z : u.Domain) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (u.map z').2) z

/-- The map is holomorphic at `z` for the structure given by `J`. -/
def IsHolomorphicAt (z : u.Domain) : Prop :=
  ∀ h : ℂ, u.heightDeriv z (Complex.I * h) = -α (u.map z).2 (fun _ => u.projDeriv z h) ∧
    ∀ w, Manifold.extDeriv (𝓡 3) α (u.map z).2
      ![u.projDeriv z (Complex.I * h) -
        (show EuclideanSpace ℝ (Fin 3) from J (u.map z).2 (u.projDeriv z h)), w] = 0

/-- The point at radius `r` and angle `-σ 2π t` round the puncture `p`, in the chart there. -/
def endPoint (p : u.Domain) (σ : ℤˣ) (q : ℝ × ℝ) : u.Domain :=
  (chartAt ℂ p).symm (chartAt ℂ p p +
    q.1 * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I))

/-- The puncture `p` is an *end at the `m`-fold cover of the orbit `C`*, positive for `σ = 1` and
negative for `σ = -1`: near it the height tends to plus, respectively minus, infinity and the
projection converges, uniformly in the angle, to the orbit traversed `m` times. -/
def IsEnd (p : u.Domain) (σ : ℤˣ) (C : Set M) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (γ : ℝ → M) (T c : ℝ), Manifold3.IsReebOrbit α γ T ∧ range γ = C ∧
    Tendsto (fun q => ((σ : ℤ) : ℝ) * (u.map (u.endPoint p σ q)).1)
      (𝓝[>] (0 : ℝ) ×ˢ ⊤) atTop ∧
    ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((u.map (u.endPoint p σ (r, t))).2, γ (c + m * T * t)) ∈ W

/-- The map is a *holomorphic curve*: the surface is a connected compact Riemann surface, the map
is smooth and holomorphic off the punctures, each puncture is an end at a cover of a Reeb orbit,
and the map is somewhere injective.

See more: standard textbooks
Convention: somewhere injective means that some point where the differential is injective is the only one with its image; such curves are not constant and have distinct images up to reparametrisation. -/
def IsCurve : Prop :=
  CompactSpace u.Domain ∧ T2Space u.Domain ∧ ConnectedSpace u.Domain ∧
    IsManifold 𝓘(ℂ) ω u.Domain ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior ∧
    (∀ z ∈ u.interior, u.IsHolomorphicAt α J z) ∧
    (∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m) ∧
    ∃ z ∈ u.interior, (∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) ∧
      ∀ h : ℂ, u.heightDeriv z h = 0 → u.projDeriv z h = 0 → h = 0

/-- The ends of the map are, with the covering multiplicities added up, `p` at plus infinity and
`m` at minus infinity. -/
def HasEnds (p m : Set M →₀ ℕ) : Prop :=
  ∃ (σ : u.Domain → ℤˣ) (C : u.Domain → Set M) (k : u.Domain → ℕ),
    (∀ z ∈ u.punctures, u.IsEnd α z (σ z) (C z) (k z)) ∧
    p = ∑ z ∈ u.punctures with σ z = 1, Finsupp.single (C z) (k z) ∧
    m = ∑ z ∈ u.punctures with σ z = -1, Finsupp.single (C z) (k z)

end Parametrisation

/-- The maps `u` *parametrise the current `𝒞` from `p` to `m`*: each is a curve with the image of
its component, and their ends, weighted by the multiplicities, add up to `p` at plus infinity and
to `m` at minus infinity.

See more: standard textbooks -/
structure Parametrises (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ)
    (u : ↥𝒞.support → Parametrisation M) : Prop where
  /-- Each component is a curve. -/
  isCurve : ∀ k, (u k).IsCurve α J
  /-- Each component has its image. -/
  image_eq : ∀ k : ↥𝒞.support, (u k).image = (k : Set (ℝ × M))
  /-- The ends add up with the multiplicities. -/
  exists_ends : ∃ P N : ↥𝒞.support → (Set M →₀ ℕ), (∀ k, (u k).HasEnds α (P k) (N k)) ∧
    p = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • P k ∧ m = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • N k

/-- The finitely supported function `𝒞` on subsets of `ℝ × M` is a *holomorphic current from the
orbit set `p` to the orbit set `m`*: each subset in its support is the image of a somewhere
injective curve, and the ends of these curves, weighted by the multiplicities, add up to `p` at
plus infinity and to `m` at minus infinity.

See more: Hutchings, Lecture notes on embedded contact homology, §3.1
Convention: a component stands for its image, which determines a somewhere injective curve up to reparametrisation; the empty current joins the empty orbit set to itself. -/
def IsCurrent (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) : Prop :=
  ∃ u, Parametrises α J p m 𝒞 u

/-- The translate of a current by `c` in the `ℝ` direction. -/
def translate (c : ℝ) (𝒞 : Set (ℝ × M) →₀ ℕ) : Set (ℝ × M) →₀ ℕ :=
  𝒞.mapDomain fun S => (fun q : ℝ × M => (q.1 + c, q.2)) '' S

end EmbeddedContact
