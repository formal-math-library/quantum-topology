/-
The positive atlas of Fock and Goncharov, and the monodromy of positive framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.FockGoncharov.HigherTeichmuller.PositiveTransition
import Canon.Surface.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The positive atlas on framed local systems

The surface is a closed oriented surface `M` of genus `g` less `n` punctures.  The chart of an
ideal triangulation is read through `FockGoncharov.HasCoordinates`, the inverse of the chart.
-/

open scoped MatrixGroups

namespace FockGoncharov

universe u

/-- **The Fock–Goncharov positive atlas on framed `PGL_m`-local systems.**  For every ideal
triangulation with oriented edges of a surface of genus `g` with `n` punctures:

* the index set has `(m-1)(m-2)/2` elements for each triangle, `m - 1` for each edge, and
  `(m² - 1)(2g - 2 + n)` in all;
* the chart, whose coordinates are the invariants of the triangles and of the quadrilaterals
  (`FockGoncharov.HasCoordinates`), is a birational isomorphism with the torus defined over `ℚ`
  (`FockGoncharov.IsBirationalChartOverRat`), so that every complex framed local system, its flags
  at the punctures included, is a limit of systems in the chart;
* every tuple of non-zero coordinates over a field of characteristic zero is attained, so that
  the chart misses no positive point, as a positive atlas requires;
* the coordinates in a second chart are positive rational functions of those in the first
  (`FockGoncharov.IsPositiveTransition`), and points with positive coordinates in the first have
  positive coordinates in the second;
* the charts are equivariant under homeomorphisms of the surface preserving the punctures.

Catalogue: qt-thm-w-fockgoncharov-positive-atlas-on-framed-pgl-m-loc
First proved or stated (we believe): Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory. -/
theorem positiveAtlas_framedLocalSystem {M : Type u} [TopologicalSpace M] {g m : ℕ}
    (hM : Surface.IsOfType M g 0 0) (P : Finset M) (hP : P.Nonempty)
    (hχ : 2 < 2 * g + P.card) (hm : 2 ≤ m) {F E F' E' : Type}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    (T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E') (σ' : E' → F' × Fin 3)
    (hσ' : ∀ e, T'.side (σ' e).1 (σ' e).2 = e) :
    (Nat.card (ChartIndex Unit Empty m) = (m - 1) * (m - 2) / 2 ∧
      Nat.card (ChartIndex Empty Unit m) = m - 1 ∧
      Nat.card (ChartIndex F E m) = (m ^ 2 - 1) * (2 * g + P.card - 2)) ∧
    IsBirationalChartOverRat (m := m) (P := P) (fun _ _ => HasCoordinates T σ) ∧
    (∀ (K : Type) [Field K] [CharZero K] (x : ChartIndex F E m → K), (∀ i, x i ≠ 0) →
      ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x) ∧
    IsPositiveTransition (fun K _ x x' =>
      ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x ∧ HasCoordinates T' σ' L x') ∧
    (∀ (L : FramedLocalSystem ℝ m P) x, HasCoordinates T σ L x → (∀ i, 0 < x i) →
      ∃ x', HasCoordinates T' σ' L x' ∧ ∀ i, 0 < x' i) ∧
    ∀ (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P) (K : Type) [Field K] [CharZero K]
      (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K),
      HasCoordinates (mappedTriangulation h hh T) σ (L.pushforward h hh) x ↔
        HasCoordinates T σ L x :=
  sorry

/-- **Positive framed `PGL_m`-local systems have faithful, discrete monodromy.**  A complex
framed local system with positive real coordinates in the chart of an ideal triangulation has
monodromy conjugate to a homomorphism into `PGL_m(ℝ)` that is injective with discrete image.

Catalogue: qt-thm-w-positive-framed-pgl-m-local-systems-have-faithfu
First proved or stated (we believe): Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory. -/
theorem positive_monodromy_faithful_discrete {M : Type u} [TopologicalSpace M] {g m : ℕ}
    (hM : Surface.IsOfType M g 0 0) (P : Finset M) (hP : P.Nonempty)
    (hχ : 2 < 2 * g + P.card) (hm : 2 ≤ m) {F E : Type}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (L : FramedLocalSystem ℂ m P)
    (x : ChartIndex F E m → ℝ) (hx : ∀ i, 0 < x i)
    (hL : HasCoordinates T σ L fun i => (x i : ℂ)) (x₀ : ↥((P : Set M)ᶜ)) :
    ∃ (ρ : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* RealPGL m) (c : PGL(m, ℂ)),
      (∀ γ, L.monodromy x₀ γ = c * Matrix.ProjGenLinGroup.map Complex.ofRealHom (ρ γ) * c⁻¹) ∧
      IsDiscreteFaithful ρ :=
  sorry

end FockGoncharov
