import Canon.Bordism.Basic
import Canon.EulerStructure.Opposite
import Canon.EulerStructure.Translate
import Canon.GukovManolescu.PlumbedKnot
import Canon.GukovManolescu.Zhat
import Canon.Manifold.LinkingForm
import Canon.Manifold3.RationalHomologySphere
import Canon.WRT.Invariant
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The conjecture of Gukov, Pei, Putrov and Vafa

The conjectural q-series `Ẑ_s` of a rational homology sphere, whose radial limits recover its
`SU(2)` quantum invariants at every root of unity `e^{2πi/k}` at which they exist.
-/

open AlgebraicTopology Filter Metric
open scoped Manifold ContDiff Topology

namespace Manifold3

open Classical in
/-- **The GPPV conjecture.**  Let `M` be a closed connected oriented 3-manifold with finite
`H = H₁(M; ℤ)` and linking form `lk`.  Let `W = {±1}` act on `H` by sign and on the spinᶜ structures
by conjugation, and let `ι` be an affine bijection of the spinᶜ structures with `H` under which
conjugation becomes the sign.  The conjecture asks for series `Ẑ_s = 2^{-c} q^{Δ_s} ∑ a_{s,n} q^n`,
one for every spinᶜ structure `s`, with `c ≥ 0`, rational `Δ_s` and integers `a_{s,n}`, the same for
`s` and its conjugate and convergent for `|q| < 1`, such that for infinitely many `k ≥ 2` all of
them have a limit at `τ = 1/k + it` as `t → 0⁺`, and for every such `k` the limits satisfy

`√(2/k) sin(π/k) τ_k(M) = (i√(2k))⁻¹ ∑_{[a]} ∑_{[s]} e^{2πik lk(a,a)} |W_s|⁻¹ S_{a,s} Ẑ_s`,

`S_{a,s} = |H|^{-1/2} ∑_{a' ∈ W a} e^{2πi lk(a', ι(s))}`, with summands that do not depend on the
representatives `a` and `s` of the orbits; here `W_s` is the stabiliser of `s`.

The spinᶜ structures enter as smooth Euler structures.  These are the isomorphism classes of
Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`, and
conjugation is that of bundles, by
`Checks.SeibergWitten.SpincStructure.eulerStructure_eq_conj_iff`.

The conjecture for a general closed 3-manifold is not stated here: as a bare claim that a series
with the given radial limits exists it holds for any values, by interpolation, and so says nothing;
the source does not say which series is meant in general. Only the plumbed case, where the source
gives the series, is stated.

If `M` is the plumbed manifold of a negative definite tree and `|H|` is odd, then the series `Ẑ_b`
of the tree do this: one can take `Ẑ_s = Ẑ_{b(s)}` for labels `b(s)` of the tree, one of each class.
For the projective space, with `|H| = 2`, they do not: see
`Manifold3.sum_radialLimit_ne_wrt_projectiveSpace`.

First proved or stated (we believe): Gukov, Putrov, Vafa (2016), Fivebranes and 3-manifold homology [original conjecture]; Gukov, Pei, Putrov, Vafa (2017), BPS spectra and 3-manifold invariants [development; series and formula for plumbings]; Murakami (2023), A proof of a conjecture of Gukov–Pei–Putrov–Vafa [proof of weighted sum limit formula].
See more: gukov-manolescu-two-variable-series p.10; gppv-bps-spectra-3 p.6
Catalogue: qt-thm-w-gppv-conjecture-q-series-z-s-m-q-recovering-su-2
Convention: `Z_k = √(2/k) sin(π/k) τ_k`, as `τ_k(S³) = 1`; spinᶜ structures are smooth Euler structures; `lk`, `τ_k` are asserted single-valued, total; `b₁ = 0`; affine: `ι (s + h) = ι s + L h` for some additive `L`, which is `1` for `s ↦ s - s₀`; another `L` permutes the series; the formula is asked at every `k ≥ 2` where all limits exist. -/
theorem exists_series_sum_radialLimit_eq_wrt (M : BordismB.ClosedOrientedManifold 3)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    haveI := Manifold.metrizableSpace (𝓡 3) M.carrier
    let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)
    let S := SmoothEulerStructure (𝓡 3) M.carrier
    ∃ lk : H → H → ℚ,
      (∀ (y z : H) (x : AddCircle (1 : ℚ)),
        Manifold.IsLinkingValue M.orientation y z x ↔ x = (lk y z : AddCircle (1 : ℚ))) ∧
      ∀ ι : S ≃ H,
        (∃ L : H →+ H, ∀ (h : H) (σ σ' : S),
          SmoothEulerStructure.IsTranslate h σ σ' → ι σ' = ι σ + L h) →
        (∀ σ, ι σ.conj = -ι σ) →
        let IsSolution : ℕ → (S → ℚ) → (S → ℕ → ℤ) → Prop := fun c Δ a =>
          (∀ σ, Δ σ.conj = Δ σ ∧ a σ.conj = a σ) ∧
          (∀ σ (q : ℂ), ‖q‖ < 1 → Summable fun n => (a σ n : ℂ) * q ^ n) ∧
          let Z : S → ℂ → ℂ := fun σ z =>
            Complex.exp (2 * Real.pi * Complex.I * (Δ σ : ℂ) * z) / 2 ^ c *
              ∑' n, (a σ n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ n
          {k : ℕ | 2 ≤ k ∧ ∀ σ, ∃ r : ℂ,
            Tendsto (fun t : ℝ => Z σ (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 r)}.Infinite ∧
          ∀ (k : ℕ) (R : S → ℂ), 2 ≤ k →
            (∀ σ, Tendsto (fun t : ℝ => Z σ (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 (R σ))) →
            ∀ u : ℂˣ, (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) →
              ∃ τ : ℂ, (∀ x, WRT.IsValue k u M.carrier M.orientation x ↔ x = τ) ∧
                ∀ w : H → S → ℂ,
                  (∀ x σ, w x σ = Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) *
                    ((∑ y ∈ {x, -x}, Complex.exp (2 * Real.pi * Complex.I * (lk y (ι σ) : ℂ))) /
                      (√(firstHomologyOrder M.carrier : ℝ) : ℝ)) /
                    (if σ = σ.conj then 2 else 1) * R σ) →
                  (∀ x σ, w (-x) σ = w x σ ∧ w x σ.conj = w x σ) ∧
                  (∃ (A : Finset H) (B : Finset S),
                    (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) ∧
                    ∀ σ, ∃! b, b ∈ B ∧ (σ = b ∨ σ = b.conj)) ∧
                  ∀ (A : Finset H) (B : Finset S),
                    (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) →
                    (∀ σ, ∃! b, b ∈ B ∧ (σ = b ∨ σ = b.conj)) →
                    ((√(2 / k) * Real.sin (Real.pi / k) : ℝ) : ℂ) * τ =
                      (Complex.I * (√(2 * k) : ℝ))⁻¹ * ∑ x ∈ A, ∑ σ ∈ B, w x σ
        ∀ (s : ℕ) (Γ : Plumbing.Graph s)
          (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Knot.Tube L)
          (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier), Γ.IsNegativeDefinite →
          Γ.IsPlumbingPresentation T M.orientation φ → Odd (firstHomologyOrder M.carrier) →
          ∃ (b : S → Fin s → ℤ) (c : ℕ) (Δ : S → ℚ) (a : S → ℕ → ℤ),
            (∀ σ, Γ.IsSpinCLabel (b σ)) ∧
            (∀ x, Γ.IsSpinCLabel x → ∃! σ, Γ.SameSpinCLabel (b σ) x) ∧
            (∀ σ, (∀ n : ℕ, Γ.zhatCoeff (b σ) (Δ σ + n) = (a σ n : ℚ) / 2 ^ c) ∧
              ∀ e : ℚ, (∀ n : ℕ, e ≠ Δ σ + n) → Γ.zhatCoeff (b σ) e = 0) ∧
            IsSolution c Δ a :=
  sorry

end Manifold3
