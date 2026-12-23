/-
Representatives in `[-1, 1] × M` of the relative classes of surfaces in a symplectisation.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.EmbeddedContact.ComplexOrientation
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Manifold.FundamentalCycle
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Representatives of relative classes

Hutchings (*An index inequality for embedded pseudoholomorphic curves in symplectizations*, §2)
represents the relative class of a surface in `ℝ × M` with ends at closed Reeb orbits by compact
oriented surfaces in `[-1, 1] × M` whose boundary covers these orbits at the heights `1` and `-1`.

A compact surface with boundary is given here by a closed Riemann surface and finitely many points
of it, the punctures: each is replaced by a boundary circle, with the polar coordinates of the
chart there as a collar.

## Main definitions

* `EmbeddedContact.Parametrisation.IsRim`: a boundary circle that covers a closed Reeb orbit.
* `EmbeddedContact.IsBoundedSurface`: a compact surface in `[-1, 1] × M` bounded by closed orbits.
* `EmbeddedContact.HasSameClass`: two surfaces are homologous relative to a set of orbits.
* `EmbeddedContact.IsRepresentative`: a surface in `[-1, 1] × M` represents the class of another
  one in `ℝ × M`.
-/

universe u

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)

/-- The puncture `p` of the surface `S` is a *boundary circle* at the height `σ` over the `m`-fold
cover of the closed Reeb orbit `C`: in polar coordinates at `p` the surface continues smoothly to
the radius zero and a little beyond, the circle of radius zero covers the orbit, in its direction
for `σ = 1` and against it for `σ = -1` if the boundary is oriented as such, and the surface is
transverse to the level of the height there. -/
def Parametrisation.IsRim (S : Parametrisation M) (p : S.Domain) (σ : ℤˣ) (C : Set M) (m : ℕ) :
    Prop :=
  0 < m ∧ ∃ (γ : ℝ → M) (T c δ : ℝ) (F : ℝ × ℝ → ℝ × M), Manifold3.IsReebOrbit α γ T ∧
    range γ = C ∧ 0 < δ ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F (Ioo (-δ) δ ×ˢ univ) ∧
    (∀ r t, F (r, t + 1) = F (r, t)) ∧
    (∀ t, F (0, t) = (((σ : ℤ) : ℝ), γ (c + m * T * t)) ∧ deriv (fun r => (F (r, t)).1) 0 ≠ 0) ∧
    ∀ r ∈ Ioo 0 δ, ∀ t, S.map (S.endPoint p σ (r, t)) = F (r, t)

/-- The boundary of the surface `S` in `[-1, 1] × M` covers, with the multiplicities added up, the
orbits of `P` at the height `1` and those of `N` at the height `-1`. -/
def Parametrisation.HasRims (S : Parametrisation M) (P N : Set M →₀ ℕ) : Prop :=
  ∃ (σ : S.Domain → ℤˣ) (C : S.Domain → Set M) (m : S.Domain → ℕ),
    (∀ p ∈ S.punctures, S.IsRim α p (σ p) (C p) (m p)) ∧
    P = ∑ p ∈ S.punctures with σ p = 1, Finsupp.single (C p) (m p) ∧
    N = ∑ p ∈ S.punctures with σ p = -1, Finsupp.single (C p) (m p)

/-- The surface `S` is a *compact surface in `[-1, 1] × M` bounded by closed Reeb orbits*: a compact
Riemann surface whose punctures are opened up to boundary circles, mapped smoothly, the boundary to
orbits at the heights `1` and `-1` and the rest between these heights. -/
structure IsBoundedSurface (S : Parametrisation M) : Prop where
  isManifold : IsManifold 𝓘(ℂ) ω S.Domain
  compactSpace : CompactSpace S.Domain
  t2Space : T2Space S.Domain
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ S.map S.interior
  height_mem : ∀ z ∈ S.interior, (S.map z).1 ∈ Ioo (-1 : ℝ) 1
  exists_isRim : ∀ p ∈ S.punctures, ∃ σ C m, S.IsRim α p σ C m

open Classical in
/-- The projection to `M` of the surface `u`, followed by the quotient map from `M` to `M / L`, the
one-point compactification of the complement of `L`.  The punctures go to the point `L / L`. -/
def collapse (L : Set M) (u : Parametrisation M) (z : u.Domain) : OnePoint ↥Lᶜ :=
  if h : z ∈ u.interior ∧ (u.map z).2 ∈ Lᶜ then ((⟨(u.map z).2, h.2⟩ : ↥Lᶜ) : OnePoint ↥Lᶜ)
  else OnePoint.infty

/-- The surfaces `u` and `v`, with ends at closed orbits in the set `L`, have the *same class* in
`H₂(M, L; ℤ) = H₂(M / L; ℤ)`: their projections to `M / L`, which are defined on the closed
surfaces, map the fundamental cycles of these to homologous cycles. -/
def HasSameClass (L : Set M) (u v : Parametrisation M) : Prop :=
  ∃ (_ : IsManifold 𝓘(ℂ) ω u.Domain) (_ : IsManifold 𝓘(ℂ) ω v.Domain)
    (f : C(u.Domain, OnePoint ↥Lᶜ)) (g : C(v.Domain, OnePoint ↥Lᶜ)) (z : singularChain u.Domain 2)
    (w : singularChain v.Domain 2) (c : singularChain (OnePoint ↥Lᶜ) 3),
    ⇑f = collapse L u ∧ ⇑g = collapse L v ∧
    Manifold.IsFundamentalCycle (complexOrientation u.Domain) z ∧
    Manifold.IsFundamentalCycle (complexOrientation v.Domain) w ∧
    singularChainBoundary (OnePoint ↥Lᶜ) 3 c =
      singularChainTransport f 2 z - singularChainTransport g 2 w

/-- The compact surface `S` in `[-1, 1] × M` *represents the relative class* of the surface `u` in
`ℝ × M`: its boundary covers the orbits at the ends of `u`, with the same total multiplicities at
the top and at the bottom, and both have the same class relative to these orbits.  The surfaces of
the source are embedded inside as well, which is not needed here. -/
def IsRepresentative (u S : Parametrisation M) : Prop :=
  IsBoundedSurface α S ∧ ∃ P N : Set M →₀ ℕ, u.HasEnds α P N ∧ S.HasRims α P N ∧
    HasSameClass (⋃ C ∈ P.support ∪ N.support, C) u S

end EmbeddedContact
