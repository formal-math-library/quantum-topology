/-
BV pushforwards of formal series of functionals between spaces of residual fields.
-/
import Canon.FieldTheoryResults.BVBFV.GraphSum
import Canon.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# BV pushforwards of formal series

The residual coordinates of a smaller space are embedded into those of a larger one by a matrix.
A functional of the larger ones, with series in `ħ` and in the vertex variable as values, is
restricted to the image times a Lagrangian subspace of its orthogonal and integrated over the
latter by Wick's rule, with `ħ` formal.

## Main definitions

* `FieldTheoryResults.BVBFV.IsSeriesPushforward`: the integral over a Lagrangian subspace.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsPushforward`: the pushforward from one space of residual fields
  to a smaller one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Coordinates

variable (n : ℕ) {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (aPart : Set N) {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  (deg : ρ → ℕ) (deg' : ρ' → ℕ)

/-- The **BV pushforward** of the formal function `F` of the larger residual coordinates along the
symplectic embedding `M`, over the **Lagrangian subspace** `L` of the orthogonal of its image, is
`√ħ ^ p Φ` with a series `Φ` of the smaller ones.

See more: cmr-perturbative-quantum-gauge p.15
See more: cmr-perturbative-quantum-gauge p.20
See more: cmr-perturbative-quantum-gauge p.43
Convention: linear Lagrangians and a formal `ħ`, up to sign; the pushforward is `√ħ ^ p Φ`, so half-integral powers of `ħ` are covered; half-densities are read in the coordinates of the two spaces; the critical point on `L` is zero. 

For some basis `e` of `L`, completed by dual vectors `f` to a frame with the image:

* the restriction of `F` to the image and `L` is `exp ((i/ħ) Q) g` for a graded symmetric `Q` of
  degree zero with an invertible matrix `q`, so that zero is a simple critical point on `L`, and `g`
  has no terms quadratic in `L` at order zero;
* `√ħ ^ p Φ` is the expectation value of `g` for the weight `exp ((i/ħ) Q)` times the Gaussian
  integral of this weight and the square root of the Berezinian of the frame.

Every even coordinate of `L` gives a factor `√ħ`, so `p` is odd if there are oddly many of them.  If
it is not named, it is zero.  `L` and `p` determine `Φ` if the constant of `F` does not vanish at
order zero (`Supplements.SeriesPushforward.eq_of_isSeriesPushforward`), and for even coordinates
the expectation value is the asymptotic expansion of the integral as `ħ → 0`
(`Supplements.FibreIntegral.isBigO_expectationValue`).  For a series with a quadratic exponent and
a constant that does not vanish at order zero it is, for every positive number `ħ`, the integral of
the series times the root of the Berezinian over `L`, up to a sign
(`FieldTheoryResults.BVBFV.IsSeriesPushforward.exists_isLineIntegral`), and this integral determines it up to
its sign (`FieldTheoryResults.BVBFV.isSeriesPushforward_iff_isLineIntegral`). -/
def IsSeriesPushforward (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ)
    (L : Submodule ℝ (Bool × ι × ρ → ℝ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing)
    (Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing) (p : ℕ := 0) : Prop :=
  F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) StateRing ∧
  IsSymplecticEmbedding n deg deg' M ∧
  ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × ρ → ℝ)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ) (q : GL (Fin m) ℝ)
    (g : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing)
    (z : ℂ) (d : ℤ) (Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing),
    IsLagrangianFrame n deg M L de e f ∧
    (∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) ∧
    (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
    g ∈ formalFunctions ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)) StateRing ∧
    (∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0) ∧
    (frameMap n aPart deg deg' M de e).comap F =
      mul (exponential _ (quadraticExponent_nil de q _)) g ∧
    (∀ ħ : ℝ, 0 < ħ → gaussianIntegral de q ħ * Real.sqrt (frameBerezinian deg' de σ M e f) =
      z * (ħ : ℂ) ^ d * (Real.sqrt ħ : ℂ) ^ p) ∧
    (∀ l, IsValueAtHbar (expectationValue de q _ g l) (Ψ l)) ∧
    Φ = PowerSeries.C (hbarMonomial z d) • Ψ

end Coordinates

/-- The series `Φ` on the space of residual fields `W'` is the **BV pushforward** of the series `Ψ`
on `W` along the reduction `M` of `W` to `W'`, over the Lagrangian subspace `L` of the complement.
It is the fibre integral of `Ψ` over `L` times its constant (`FieldTheoryResults.BVBFV.isPushforward_iff`).
The complement is acyclic, so no root of `ħ` occurs.

See more: cmr-perturbative-quantum-gauge p.28
See more: cmr-perturbative-quantum-gauge p.20
Convention: linear Lagrangians and a formal `ħ`, up to sign; the same embedding is used for every component; no root of `ħ` occurs, as the complement is acyclic (test isPushforward_of_isSeriesPushforward). -/
def ResidualSpace.IsPushforward {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
    (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ)
    (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
    (Ψ : List (W.fields ι).Point → StateRing) (Φ : List (W'.fields ι).Point → StateRing) : Prop :=
  IsResidualReduction W W' M ∧
    IsSeriesPushforward n P.aPart W.deg W'.deg (componentMatrix ι M) L Ψ Φ

end FieldTheoryResults.BVBFV
