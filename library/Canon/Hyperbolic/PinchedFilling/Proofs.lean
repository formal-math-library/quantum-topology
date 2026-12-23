/-
Proof of Gromov's weak form of the hyperbolic Dehn surgery theorem.
-/
import Canon.Hyperbolic.PinchedFilling.Proofs.Model
import Canon.Hyperbolic.PinchedFilling.Statements
import Canon.Lemmas.Hyperbolic.PinchedFilling.HoroballFilling
import Canon.Lemmas.Hyperbolic.ShortSlopes

/-!
# Dehn fillings with curvature pinched near `-1`: proof

The proof of `Hyperbolic.exists_finite_slopes_pinched_filling` replaces the deleted part of each
filled cusp by a solid torus with a warped metric `dr² + f(r)² dθ² + h(r)² dλ²` that is a
hyperbolic tube about the core circle near the core and agrees with the metric of the cusp near
the boundary; when the slope is long the two are nearly the same where they are interpolated,
and the curvature stays near `-1`.
-/

open Set

namespace Hyperbolic

universe u

/-- **Dehn fillings with curvature pinched near `-1` (Gromov).** Let `M` be a complete hyperbolic
3-manifold of finite volume with `k ≥ 1` cusps, with a meridian and a longitude on each cusp,
and with disjoint horoball neighbourhoods of the cusps, and let `0 < ε < 1`. Then
there are finite sets `F i` of integer pairs such that, for every set `J` of cusps and coprime
pairs `d i ∉ F i` for `i ∈ J`, every space `X` obtained from the compact core of `M`, with the
open horoball neighbourhoods of the cusps outside `J` left open, by attaching a solid torus
along the boundary torus of each cusp in `J`, with meridian a closed geodesic `c i` of this torus in
the class of the slope
`(d i).1 mᵢ + (d i).2 lᵢ`, carries a complete Riemannian metric whose sectional curvatures all
lie in `[-1 - ε, -1 + ε]`.

Route: the source states the result without proof; the construction is that of Gromov and Thurston
(Pinching constants for hyperbolic manifolds, the 2π theorem), in the form for long slopes. Cusp
charts: each cusp is the product of a torus and a ray, in coordinates adapted to the slope and
through the base point of the filling curve (`Hyperbolic.CompleteStructure.exists_cuspChart`,
gathered for a horoball system in
`Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.exists_charts`), and only finitely many
slopes of a cusp are shorter than a given length (`Hyperbolic.exists_finset_forall_lt_norm`). The
filled manifold: the core at height 2 with a solid torus attached along each torus of height 2 is
a Dehn filling of the core at height 1 along the given tori and curves, and the filling is unique
up to homeomorphism (`Hyperbolic.CompleteStructure.FillingData.exists_isDehnFillingGluing`,
`Manifold3.IsDehnFillingVia.exists_homeomorph`, together
`Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.nonempty_homeomorph_model`). The metric:
the model is covered by parametrisations of the thick part by horospherical coordinates, of each
tube by polar coordinates about its core circle and of a neighbourhood of each core circle by
Fermi coordinates (`Hyperbolic.CompleteStructure.FillingData.paramAtlas`, with changes of
parameter `Hyperbolic.CompleteStructure.FillingData.exists_atlasTransition`), and such an atlas
with compatible metrics gives a smooth structure and a Riemannian metric
(`Riemannian.ParamAtlas.admits`); the metric of a tube is `dr² + c² F(r)² dx² + c² H(r)² dy²` with
`F = Riemannian.tubeF ρ` equal to `sinh r` for `r ≤ ρ` and to `eʳ / 2` for `r ≥ ρ + 1`, and
`H = Riemannian.tubeH ρ` likewise with `cosh r`, so it is a hyperbolic tube near the core
(`Hyperbolic.warpedMetric_fermiHoro`) and the metric of the cusp beyond radius `ρ + 1`, which is
inside the seam when the slope has length at least `2π e^(ρ + 1)`
(`Hyperbolic.CompleteStructure.CuspChart.le_seamRadius`). Curvature: the sectional curvatures of a
warped metric are convex combinations of `-F''/F`, `-H''/H` and `-F'H'/(FH)`
(`Riemannian.Warped.sectionalCurvature_convex`), which are within `ε` of `-1` for large `ρ`
(`Riemannian.exists_sectionalCurvature_tube_mem`). Completeness: the sum of the depths of the
cusps that stay open is a proper function with differential of norm at most 1
(`Hyperbolic.CompleteStructure.FillingData.modelDepth`,
`Riemannian.IsComplete.of_lipschitz_proper`). All is assembled in
`Hyperbolic.CompleteStructure.exists_forall_admits_model`. Departures: Gromov and Thurston
interpolate so that the curvature is negative for every slope longer than 2π; here the two warping
functions are interpolated by a fixed cut-off far out in the tube, which gives the pinching for
long slopes only, as the statement asks; the hypotheses of finite volume, `k ≥ 1` and `ε < 1` are
not used, and orientability is not assumed. -/
theorem exists_finite_slopes_pinched_filling_proved
    {M : Type u} [TopologicalSpace M] (S : CompleteStructure M) (_hvol : S.volume < ⊤)
    {k : ℕ} (_hk : 1 ≤ k) (B : S.CuspBasis k)
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : B.IsHoroballSystem g)
    (ε : ℝ) (hε : 0 < ε) (_hε' : ε < 1) :
    ∃ F : Fin k → Finset (ℤ × ℤ),
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
        (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ d i ∉ F i) →
        ∀ c : J → Circle → ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i),
          (∀ i : J, S.IsSlopeGeodesic (g i) (B.slope i (d i)) fun u => (c i u : M)) →
          ∀ (X : Type u) [TopologicalSpace X],
            Manifold3.IsDehnFilling ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i)
              (fun i : J => Subtype.val ⁻¹' S.horotorus hg i) c X →
            Riemannian.AdmitsCompleteMetricWithCurvatureIn 3 X (Set.Icc (-1 - ε) (-1 + ε)) := by
  obtain ⟨L₀, hL₀⟩ := CompleteStructure.exists_forall_admits_model.{u} hε
  obtain ⟨a, b, hli, hcharts⟩ := hg.exists_charts
  choose F hF using fun i => exists_finset_forall_lt_norm (hli i) L₀
  refine ⟨F, fun J d hd c hc X _ hX => ?_⟩
  obtain ⟨chart, hdisj, hw, hE, hcurve, hcpt⟩ := hcharts J d (fun i hi => (hd i hi).1) c hc
  obtain ⟨e⟩ :=
    CompleteStructure.CuspBasis.IsHoroballSystem.nonempty_homeomorph_model hdisj hE hcurve hX
  refine Riemannian.Pinched.admits_of_homeomorph
    (hL₀ S chart hdisj hcpt J fun i hi => ?_) e.symm
  rw [hw i hi]
  exact (hF i (d i) (hd i hi).2).le

end Hyperbolic
