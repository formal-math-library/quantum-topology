/-
The sl(2) reduction of the LMO invariant of Seifert fibred homology spheres.
-/
import Canon.Aarhus.Integral
import Canon.Aarhus.LensPairing
import Canon.Casson.Basic
import Canon.ChernSimons.SeifertGaussian
import Canon.Knot.KeyChain
import Canon.LieSuper.SlWeightSeries
import Canon.Manifold3.FibredTube
import Canon.Surface.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Lawrence–Rozansky Gaussian integral

The sl(2) weight system carries the invariant of Le, Murakami and Ohtsuki of a Seifert fibred
integral homology sphere to elementary factors times a Gaussian integral of a ratio of hyperbolic
sines.
-/

open scoped Manifold Real
open MeasureTheory

namespace ChernSimons

/-- **The sl(2) reduction of the LMO invariant of Seifert homology spheres, after Bar-Natan and
Lawrence.** Let `M = S³(b; p₁/q₁, …, p_n/q_n)` be surgery on the key chain, the unknot framed
`-b` and the keys with coefficients `pᵢ/qᵢ`, put `e₀ = b + ∑ qᵢ/pᵢ`, and assume
`|e₀| p₁ ⋯ p_n = 1`.  Then `M` exists, is a Seifert fibred integral homology sphere over the
2-sphere with exceptional fibres of orders `pᵢ`, and the weight system `W` of sl(2), which has
`W(θ) = 12ℏ` (read as the linear term of `W(exp θ)`), sends its invariant in the form of the Århus integral to
`(ℏ/2)/sinh(ℏ/2) · exp(3ℏ λ_w) · exp(ℏ/(4e₀)(n - 2 - ∑ pᵢ⁻²)) · ∑ g_m (2m+1)! ℏ^m/(m!(4e₀)^m)`,
`λ_w` twice the Casson invariant and `G = ∑ g_m x^m` the ratio of hyperbolic sines with
`G(0) = 1`.  For `e₀ > 0` the last two factors are the Gaussian integral over the real line of
that ratio, expanded in powers of `ℏβ` and integrated term by term.

Catalogue: qt-thm-w-lawrencerozansky-gaussian-integral-for-the-sl-2
Convention: `e₀ = b + ∑ qᵢ/pᵢ` with the unknot framed `-b`, as on the page; with `b - ∑ qᵢ/pᵢ` and framing `b` in the last two factors the claim, as we read and formalise it, fails in Lean at `ℏ³` for the Poincaré sphere; `W` is the sl(2) weight system of the trace form over `ℂ`; `λ_w` is read through any Casson invariant.
First proved or stated (we believe): Rozansky (1994), A contribution of the trivial connection to Jones polynomial and Witten's invariant of 3d manifolds I [SU(2) trivial-connection integral, physical derivation]; Lawrence, Rozansky (1999), Witten–Reshetikhin–Turaev invariants of Seifert manifolds [exact formula]; Bar-Natan, Lawrence (2000), A Rational Surgery Formula for the LMO Invariant [LMO version]. -/
theorem slWeightSeries_two_seifert (b : ℤ) (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ i, 2 ≤ p i) (hq : ∀ i, IsCoprime (p i : ℤ) (q i))
    (hpp : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hH : |(b : ℚ) + ∑ i, (q i : ℚ) / p i| * ∏ i, (p i : ℚ) = 1) :
    let e₀ : ℚ := (b : ℚ) + ∑ i, (q i : ℚ) / p i
    let c : ℚ := ((n : ℚ) - 2 - ∑ i, ((p i : ℚ) ^ 2)⁻¹) / (4 * e₀)
    let G : PowerSeries ℚ := sinhRatioSeries p
    let pc : Fin (n + 1) → ℤ := Fin.cons (-b) fun i => (p i : ℤ)
    let qc : Fin (n + 1) → ℤ := Fin.cons 1 q
    (∃ (T : Knot.Tube (Knot.keyChain n).toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T pc qc M.orientation) ∧
    (∀ (T : Knot.Tube (Knot.keyChain n).toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed →
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T pc qc M.orientation →
        (∃ (S : Manifold3.SeifertFibration M.carrier) (V : Fin (n + 1) → S.FibredTube),
          S.IsTubeSystem V ∧ Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
            ∀ i : Fin n, (V i.succ).α = p i) ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        (∃ z, Aarhus.IsValue M z) ∧
        (∃ lam, Casson.IsCassonInvariant lam) ∧
        ∀ lam, Casson.IsCassonInvariant lam →
        ∀ (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
          (z : Jacobi.Space.Completed ℂ), Aarhus.IsValue M z →
          Jacobi.slWeightSeries ℂ 2 z = PowerSeries.map (algebraMap ℚ ℂ)
            (halfSinhQuotient *
              PowerSeries.rescale (3 * (2 * (lam M.carrier M.orientation hM : ℚ)))
                (PowerSeries.exp ℚ) *
              PowerSeries.rescale c (PowerSeries.exp ℚ) * gaussianBracket e₀ G)) ∧
    PowerSeries.coeff 1 (Jacobi.slWeightSeries ℂ 2 (Aarhus.thetaExp 1)) = 12 ∧
    PowerSeries.constantCoeff G = 1 ∧
    (∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, 0 < |u| → |u| < r →
      HasSum (fun m : ℕ => ((PowerSeries.coeff m G : ℚ) : ℝ) * u ^ (2 * m + 2))
        ((∏ i, (p i : ℝ) * Real.sinh (u / p i)) / Real.sinh u ^ ((n : ℤ) - 2))) ∧
    (0 < e₀ → ∀ h : ℝ, 0 < h →
      (∀ m : ℕ, Integrable fun β : ℝ => Real.exp (-(h * e₀ * β ^ 2 / 4)) *
        (((PowerSeries.coeff m G : ℚ) : ℝ) * (h * β / 2) ^ (2 * m + 2))) ∧
      ∀ m : ℕ,
        ((PowerSeries.coeff m (PowerSeries.rescale c (PowerSeries.exp ℚ) * gaussianBracket e₀ G) :
            ℚ) : ℝ) * h ^ m =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, ((c : ℝ) * h) ^ a.1 / (a.1.factorial : ℝ) *
            (Real.sqrt ((e₀ : ℝ) ^ 3 / (π * h)) *
              ∫ β : ℝ, Real.exp (-(h * e₀ * β ^ 2 / 4)) *
                (((PowerSeries.coeff a.2 G : ℚ) : ℝ) * (h * β / 2) ^ (2 * a.2 + 2)))) :=
  sorry

end ChernSimons
