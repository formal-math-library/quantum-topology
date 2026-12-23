/-
Conjectures of Garoufalidis, Gu and Mariño on the resurgence of quantum knot invariants.
-/
import Canon.Analysis.BorelSummation
import Canon.Knot.Hyperbolic
import Canon.KnotResurgence.Asymptotics
import Canon.KnotResurgence.CriticalPoint
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.StateIntegral
import Canon.KnotResurgence.ThreeDIndex
import Canon.KnotResurgence.TriangulationDatum
import Canon.KnotResurgence.WeightedJump
import Canon.FurtherNotions.GaloisSeries
import Canon.ThreeDIndex.NormalSurface

/-!
# Resurgence of the series of hyperbolic knots

Conjectures on the perturbative series that Dimofte and Garoufalidis attach to an ideally
triangulated hyperbolic knot complement: their resurgence, the integrality of their Stokes
constants, the coincidence of the geometric entry of the upper Stokes matrix with the rotated
3D index, and the expression of the Stokes matrices by fundamental solutions of the q-difference
equations of the state integral.
-/

open scoped Manifold

namespace Knot.Link

open Classical in
/-- **The resurgence conjecture for the asymptotic series of the Kashaev invariant.**  The exterior
of a hyperbolic knot has ideal triangulations with a Neumann–Zagier datum at the shapes of the
complete hyperbolic structure, in a quad type with `det B ≠ 0`.  For each of them the one-loop
torsion `δ` is not zero, the perturbative series `∑ Aₖ hᵏ` begins with `1`, every Galois conjugate
`∑ σ(Aₖ) hᵏ` of it is resurgent, and so is each multiple of this by a square root of `σ(δ)⁻¹`.  By
`PowerSeries.forall_isResurgent_map_iff` the resurgence says, for coefficients `Aₖ` in the trace
field, that for every embedding `σ` of this field in `ℂ` the Borel transform `∑ σ(Aₖ₊₁) ζᵏ / k!` has
a positive radius of convergence and continues along every path off a closed discrete set.  The
coefficients and `δ` lie in the field that the shapes generate
(`NeumannZagierDatum.coeff_perturbativeSeries_mem_closure`,
`NeumannZagierDatum.oneLoop_mem_closure`).

Catalogue: qt-thm-w-resurgence-of-the-asymptotic-series-of-the-kasha
First proved or stated (we believe): Garoufalidis (2007), Chern-Simons theory, analytic continuation and arithmetic (conjecture, trivial flat connection); Garoufalidis, Gu, Mariño (2020), The resurgent structure of quantum knot invariants (refined conjecture, series at critical points of a state integral).
See more: ggm-resurgent-structure-quantum p.2
Convention: the datum's existence and `δ ≠ 0` are asserted, not assumed; `det B ≠ 0` is DG's choice of quad type; `h = -ħ`; `δ = 2 τ` as in GGM; `σ`: all endomorphisms of `ℂ`, so all embeddings of the trace field; every `exp (n h / 24)` is included; the Borel transform is the primitive of `∑ σ(Aₖ₊₁) ζᵏ / k!`. -/
theorem galoisConjugateSeries_isResurgent
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : K.IsHyperbolic) :
    (∃ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop)
      (D : NeumannZagierDatum T.Tet), N.IsMeridianLoop T L ∧ T.IsNeumannZagierDatum L D ∧
        D.B.det ≠ 0 ∧ T.IsGeometricShape D.z) ∧
      ∀ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop)
        (D : NeumannZagierDatum T.Tet), N.IsMeridianLoop T L → T.IsNeumannZagierDatum L D →
          D.B.det ≠ 0 → T.IsGeometricShape D.z → ∀ (n : ℤ) (σ : ℂ →+* ℂ),
        let A := PowerSeries.rescale (-1 : ℂ)
          (PowerSeries.rescale ((n : ℂ) / 24) (PowerSeries.exp ℂ) * D.perturbativeSeries)
        D.oneLoop ≠ 0 ∧ PowerSeries.constantCoeff A = 1 ∧ (PowerSeries.map σ A).IsResurgent ∧
          ∀ c : ℂ, c ^ 2 * σ (2 * D.oneLoop) = 1 → (c • PowerSeries.map σ A).IsResurgent :=
  sorry

open Classical in
/-- **Integrality of the Stokes constants of a hyperbolic knot.**  For a triangulation of the
exterior let `Φ_σ(τ) = exp (V(σ) / (2 π i τ)) δ(σ)^(-1/2) φ_σ(2 π i τ)` be the series at the Galois
conjugates `σ` of the geometric solution of its gluing equations, `V = i (Vol + i CS)` being the
complex volume and `δ` the torsion with the normalisation of GGM, let the series at the trivial
representation be `1`, and take the Stokes constants of all these.  Then
(1) every constant is an integer; (2) for each pair only finitely many `k < 0` with non-zero
constant have their singular point in the upper half-plane; (3) the automorphism across the upper
half-plane is the ordered product over its rays, with entries integral Laurent series in `q̃`;
(4) likewise in the lower half-plane, in `q̃⁻¹`.  Every hyperbolic knot has such series.

All this holds for GGM's lifts of the volumes and for any others, which only renumber the constants.
What Dimofte and Garoufalidis leave open is left open here: signs of the roots, a factor
`exp (n ħ / 24)` and a common shift of the volumes by a multiple of `π² / 6` change the constants
between the conjugates by signs at most.  They leave the sign `ε` of the torsion open too, and it
changes with the numbering of the edges; here it is GGM's, with which `Φ_σ` is the expansion of the
Kashaev invariant at the geometric representation, and one of the two signs should that invariant
have no such expansion.  With `q̃ = exp (2 π i / τ)` instead, (2)–(4) would be false.  The
half-planes are the upper and the lower one, not bounded by other horizontal lines; as in GGM the
positive real ray belongs to the upper and the negative one to the lower.

Catalogue: qt-thm-w-garoufalidisgumarino-conjecture-integrality-of-t
First proved or stated (we believe): Garoufalidis, Gu, Mariño (2020), The resurgent structure of quantum knot invariants [integral Stokes matrices]; Garoufalidis, Gu, Mariño (2020), Peacock patterns and resurgence in complex Chern-Simons theory [integrality of individual Stokes constants].
See more: ggm-resurgent-structure-quantum p.5 ; ggm-resurgent-structure-quantum p.2
Convention: `q̃ = exp (-2πi/τ)`, points `(Vσ - Vσ')/2πi + 2πik`, half-planes: (2)–(4) fail for `q̃ = exp (2πi/τ)`, horizontal lines; resurgence, jumps' form assumed; `δ = 2i τ_DG` as GGM's `3^(-1/4)`; its sign, open in DG, fixed by Kashaev's expansion, else one of two; any lift, root sign, `exp (nħ/24)`, joint shift. -/
theorem stokesConstants_integral
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : K.IsHyperbolic) :
    (∃ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop)
      (D : NeumannZagierDatum T.Tet), N.IsMeridianLoop T L ∧ T.IsNeumannZagierDatum L D ∧
        T.IsGeometricShape D.z ∧ ∃ ε F, FurtherNotions.IsNormalisedGaloisFamily D ε F) ∧
      ∀ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop)
        (D : NeumannZagierDatum T.Tet),
        N.IsMeridianLoop T L → T.IsNeumannZagierDatum L D → T.IsGeometricShape D.z →
        ∃ ε : ℤˣ, ∀ (F : Resurgence.ExponentialFamily D.galoisOrbit)
            (S : Option D.galoisOrbit → Option D.galoisOrbit → ℤ → ℂ),
          (FurtherNotions.IsNormalisedGaloisFamily D ε F ∨ D.IsGaloisFamily F ∧
            ∃ p, Kashaev.HasAsymptoticSeries K (F.action p) (F.series p)) →
          let G := F.adjoinTrivial 1
          G.IsStokesData S →
            (∀ a b k, ∃ z : ℤ, S a b k = z) ∧
            (∀ a b, {k : ℤ | k < 0 ∧ 0 < (G.singularPoint a b k).im ∧ S a b k ≠ 0}.Finite) ∧
            ((∀ a b n, ∃ z : ℤ, G.upperStokesMatrix S a b n = z) ∧
              (∀ a b, ∃ n₀ : ℤ, ∀ n < n₀, G.upperStokesMatrix S a b n = 0) ∧
              G.HasUpperHalfPlaneJump (G.upperStokesMatrix S)) ∧
            (∀ a b n, ∃ z : ℤ, G.lowerStokesMatrix S a b n = z) ∧
              (∀ a b, ∃ n₀ : ℤ, ∀ n > n₀, G.lowerStokesMatrix S a b n = 0) ∧
              G.HasLowerHalfPlaneJump (G.lowerStokesMatrix S) :=
  sorry

open Classical in
/-- The distinguished Stokes constant and the 3D index.  The rotated index of a hyperbolic knot is a
topological invariant: the exterior has 1-efficient ideal triangulations, and one series `I` in
`t = q ^ (1 / 2)` is the rotated index, along the meridian, of all of them.  Let `F` be the
transseries at the critical points of the state integral of any triangulation that carries the
complete hyperbolic structure, assume that they are resurgent, let `S` be their Stokes constants,
and let `S⁺` be the Stokes matrix composed of them, the ordered product of the automorphisms of the
rays in the upper half-plane.  Then, for the critical point `σ₁` of the complete structure whose
exponential grows, the entry `(σ₁, σ₁)` of `S⁺` is `I`, as a series in `q`.  Geometric shapes orient
a triangulation by its numbering; against the orientation of the sphere the transseries are those of
the mirror knot, of which the equation says the same, the index being blind to orientation
(`Knot.Link.forall_isRotatedIndex_mapDiffeo_iff`).

Catalogue: qt-thm-w-garoufalidisgumarino-conjecture-the-distinguishe
First proved or stated (we believe): Garoufalidis, Gu, Mariño (2020), The resurgent structure of quantum knot invariants.
See more: ggm-resurgent-structure-quantum p.4
Convention: points: the non-degenerate ones of one state integral, `det B ≠ 0`, degenerate ones having no series; `σ₁`: of geometric shapes and conjugates, that with `Im` exponent `> 0`, GGM's `Re V = Vol`; resurgence: `S` exists; `q = t²`. -/
theorem upperStokesMatrix_eq_rotatedIndex
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) :
    ∃ I : LaurentSeries ℤ,
      (∃ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop),
        T.IsOneCusped ∧ T.IsOneEfficient ∧ N.IsMeridianLoop T L) ∧
      (∀ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop),
        T.IsOneCusped → T.IsOneEfficient → N.IsMeridianLoop T L → T.IsRotatedIndex L I) ∧
      ∀ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior)
      (L : T.CuspLoop) (hL : N.IsMeridianLoop T L) (D : NeumannZagierDatum T.Tet)
      (hD : T.IsNeumannZagierDatum L D) (hgeom : T.IsGeometricShape D.z)
      (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints)
      (hF : D.IsSolutionFamily F) (σ₁ : D.nondegenerateCriticalPoints)
      (hσ₁ : (σ₁ : T.Tet → ℂ) = D.z ∨ (σ₁ : T.Tet → ℂ) = fun t => starRingEnd ℂ (D.z t))
      (hgrowth : 0 < (F.action σ₁).im)
      (S : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints → ℤ → ℂ)
      (hS : F.IsStokesData S) (d : ℤ),
      F.upperStokesMatrix S σ₁ σ₁ d = (I.coeff (2 * d) : ℂ) ∧ I.coeff (2 * d + 1) = 0 :=
  sorry

open Classical in
/-- **Stokes matrices are bilinear in fundamental solutions** (conjecture of Garoufalidis, Gu and
Mariño).  The exterior of a hyperbolic knot has ideal triangulations that carry the complete
hyperbolic structure, if flat and negatively oriented tetrahedra are allowed, and whose
Andersen–Kashaev state integral converges.  Take one of these, let `P` be the set of critical points
of the integrand, and `σ₁` the geometric one.  Around `σ` in `P` the state integral has the
asymptotic expansion `Φ_σ(τ) = e^(V_σ/(2πiτ)) τ^(-3/2) φ_σ(2πiτ)`, up to a factor that is the same
for all `σ`, where `V_σ` is the complex volume.  Assume that `Φ_σ₁` is the expansion of the Kashaev
invariant at `e^(2πi/N)`, with `τ = 1/N`, and that the vector `Φ` of these series is resurgent:
across a ray of the Borel plane its sums change by combinations of these sums.

The state integral and its descendants depend on an integer `m`, along a line `m e` of the
parameters of the tetrahedra, and satisfy a pair of linear q-difference equations in `m`.  These
have fundamental solutions that are built from the descendants, `W` in q-series for `|q| < 1` and
`W'` in q⁻¹-series for `|q| > 1`: the state integral is bilinear in them.  For `Im τ > 0` let
`q̃ = e^(-2πi/τ)`, and let `S(q̃)` be the matrix with `s₊(Φ) = S(q̃) s₋(Φ)` for the sums `s₋` and
`s₊` along the two rays that bound the upper half of the Borel plane.  Then every entry of `S(q̃)`
is a finite linear combination, with rational coefficients, of products of an entry of `W` at `q̃`
and an entry of `W'` at `q̃⁻¹`, each for some `m`.  For `Im τ < 0` the same is true with `q̃` and
`q̃⁻¹` interchanged.

For the figure-eight knot the series `G⁰` and `G¹` of Garoufalidis, Gu and Mariño give `W` and `W'`
(`Supplements.FigureEight.isFundamentalPair_descendant`,
`Supplements.FigureEight.factorizesThrough_descendant`), and the Stokes matrices that they print
have entries of this form for any `W` and `W'` (`Supplements.FigureEight.exists_stokesMatrices`).

The complex volumes are defined modulo `4π²`, and `V` gives suitable lifts of them, up to a common
constant.  There is no state integral if `det B = 0`; otherwise it converges if there is a strict
angle structure, by `NeumannZagierDatum.exists_hasStateIntegral`.  A degenerate critical point has
no series.  If two of the series are proportional, the Stokes constants are not unique, by
`FurtherProofs.StokesIntegrality.exists_isStokesData_not_int`, and `S` is one of several matrices.
The shapes at `σ₁` may be the conjugates of those of the complete structure, as a triangulation may
be numbered against the orientation of the sphere.

Catalogue: qt-thm-w-stokes-matrices-of-knot-asymptotic-series-via-fu
First proved or stated (we believe): Garoufalidis, Gu, Mariño (2020), The resurgent structure of quantum knot invariants.
See more: ggm-resurgent-structure-quantum p.3 ; ggm-resurgent-structure-quantum p.4 ; ggm-resurgent-structure-quantum p.9
Convention: `V`: suitable lifts of the volumes, which are defined modulo `4π²`; `W`, `W'`: one pair in which the state integral is bilinear, as GGM's; `e`: a suitable line (GGM: one `m`); `S`, `S'`: suitable, if not unique; `T` may have flat or negative tetrahedra; no degenerate points; `σ₁` or conjugate. -/
theorem stokesMatrices_bilinear_fundamentalSolutions
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : K.IsHyperbolic) :
    (∃ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop)
      (D : NeumannZagierDatum T.Tet), N.IsMeridianLoop T L ∧ T.IsNeumannZagierDatum L D ∧
        T.IsGeometricShape D.z ∧ ∃ b s, D.HasStateIntegral b 0 0 s) ∧
      ∀ (N : Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop)
        (D : NeumannZagierDatum T.Tet),
        N.IsMeridianLoop T L → T.IsNeumannZagierDatum L D → T.IsGeometricShape D.z →
          (∃ b s, D.HasStateIntegral b 0 0 s) →
        ∃ (e : T.Tet → ℤ) (V : D.nondegenerateCriticalPoints → ℂ),
          (∃ Φ, D.IsSolutionFamily Φ ∧ Φ.action = V) ∧
          ∃ (r : ℕ) (W W' : Fin r → ℤ → LaurentSeries ℚ),
          D.IsFundamentalPair e W W' ∧ D.FactorizesThrough e W W' ∧
          ∀ (σ₁ : D.nondegenerateCriticalPoints)
            (Φ : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints),
            ((σ₁ : T.Tet → ℂ) = D.z ∨ (σ₁ : T.Tet → ℂ) = fun t => starRingEnd ℂ (D.z t)) →
            D.IsSolutionFamily Φ → (∃ c, ∀ σ, Φ.action σ = V σ + c) →
            Kashaev.HasAsymptoticSeries K (Φ.action σ₁) (Φ.series σ₁) →
            (∃ S, Φ.IsStokesData S) →
            ∃ S S' : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints →
                LaurentSeries ℚ,
              Φ.HasWeightedUpperJump (fun _ => -(3 / 2)) (fun σ σ' n => (S σ σ').coeff n) ∧
              Φ.HasWeightedLowerJump (fun _ => -(3 / 2)) (fun σ σ' n => (S' σ σ').coeff (-n)) ∧
              let E := Submodule.span ℚ {x | ∃ i j k l, x = W i k * W' j l}
              ∀ σ σ', S σ σ' ∈ E ∧ S' σ σ' ∈ E :=
  sorry

end Knot.Link
