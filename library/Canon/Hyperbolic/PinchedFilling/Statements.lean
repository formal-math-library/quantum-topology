/-
Statement of Gromov's weak form of the hyperbolic Dehn surgery theorem.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Manifold3.DehnFilling
import Canon.Riemannian.Pinched
import Mathlib.RingTheory.Coprime.Basic

/-!
# Dehn fillings with curvature pinched near `-1`: statement

A complete hyperbolic 3-manifold `M` of finite volume with `k` cusps is given by a complete
hyperbolic structure `S` on `M` with a basis `B` of its cusps: a meridian and a longitude of each
cusp. Horoball neighbourhoods of the cusps are given by their coordinates `g`; the compact core
is `S.truncation hg`, with boundary the horospherical tori, and a cusp with coefficient `∞` is
left open by adding its open neighbourhood `S.horoballNeighbourhood hg i` back to the core. The
slope `p mᵢ + q lᵢ` on the `i`-th torus is represented by its closed geodesics in the class
`B.slope i (p, q)`.

* `Hyperbolic.exists_finite_slopes_pinched_filling`: for each `ε` in `(0, 1)`, with finitely many
  slopes excluded on each cusp, every filling carries a complete Riemannian metric with sectional
  curvatures in `[-1 - ε, -1 + ε]`.
-/

namespace Hyperbolic

universe u

/-- **Dehn fillings with curvature pinched near `-1` (Gromov).** Let `M` be a complete hyperbolic
3-manifold of finite volume with `k ≥ 1` cusps, with a meridian and a longitude on each cusp,
and with disjoint horoball neighbourhoods of the cusps, and let `0 < ε < 1`. Then
there are finite sets `F i` of integer pairs such that, for every set `J` of cusps and coprime
pairs `d i ∉ F i` for `i ∈ J`, every space `X` obtained from the compact core of `M`, with the
open horoball neighbourhoods of the cusps outside `J` left open, by attaching a solid torus
along the boundary torus of each cusp in `J`, with meridian a closed geodesic `c i` of this torus in the class of the slope
`(d i).1 mᵢ + (d i).2 lᵢ`, carries a complete Riemannian metric whose sectional curvatures all
lie in `[-1 - ε, -1 + ε]`.

Catalogue: qt-thm-gromov-s-weak-version-of-hyperbolic-dehn-surgery
Convention: orientability is not assumed, the cusps being tori by the cusp basis; a tuple of coefficients is the set J of cusps with coefficient other than ∞ with the pairs d i for i in J; the cusps outside J are left open, their neighbourhoods kept with the compact core; a slope is represented by its closed geodesics, through any base point.
First proved or stated (we believe): Gromov (by 1980), reported in Thurston, The Geometry and Topology of Three-Manifolds. -/
theorem exists_finite_slopes_pinched_filling
    {M : Type u} [TopologicalSpace M] (S : CompleteStructure M) (hvol : S.volume < ⊤)
    {k : ℕ} (hk : 1 ≤ k) (B : S.CuspBasis k)
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : B.IsHoroballSystem g)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ F : Fin k → Finset (ℤ × ℤ),
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
        (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ d i ∉ F i) →
        ∀ c : J → Circle → ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i),
          (∀ i : J, S.IsSlopeGeodesic (g i) (B.slope i (d i)) fun u => (c i u : M)) →
          ∀ (X : Type u) [TopologicalSpace X],
            Manifold3.IsDehnFilling ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i)
              (fun i : J => Subtype.val ⁻¹' S.horotorus hg i) c X →
            Riemannian.AdmitsCompleteMetricWithCurvatureIn 3 X (Set.Icc (-1 - ε) (-1 + ε)) := sorry

end Hyperbolic
