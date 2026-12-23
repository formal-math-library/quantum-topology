/-
The pairing of the states of a polarised closed manifold with those of the reversed one.
-/
import Canon.FieldTheoryResults.BVBFV.PrincipalPart

/-!
# The pairing of two spaces of states

Reversing the orientation of a polarised closed manifold and exchanging its two parts gives a
manifold whose boundary fields are conjugate to the given ones at every point.  Two states are
paired by the Gaussian integral over the boundary fields with the weight
`exp ((i/ħ) (-1) ^ (d - 1) ∫ 𝔹 𝔸)`.  It matches the points of the fields of one state with those of
the other, so only the principal parts matter, in which no two fields sit at one point.

## Main definitions

* `FieldTheoryResults.BVBFV.IsGaussianPairing`: the pairing of two states.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N} {k : ℕ}

/-- The exponent of the sign of Wick's rule for `k` fields `X` of the representations `b` and their
conjugates `X'`, with forms `γ` and `γ'` of the degrees `r` and `r'`: that between
`∫ γ X₁ ⋯ X_k ∫ γ' X'₁ ⋯ X'_k` and `∫ ∫ γ γ' (X₁ X'₁) ⋯ (X_k X'_k)`. -/
def wickExponent (n : ℕ) {k : ℕ} (b : Fin k → Bool) (r r' : ℕ) : ℤ :=
  let x := fun a => compositeDegree n (b a) 1
  let x' := fun a => compositeDegree n (!b a) 1
  k * n * (r + ∑ a, x a) + r' * ∑ a, x a + ∑ a, ∑ a' ∈ Finset.Ioi a, x' a * x a'

/-- The product of the forms of `x` and `x'` on configurations of `k` points, as an integrand.  The
complex coefficients are left out: `PointForm.contraction` multiplies the integral by them. -/
def PointForm.mul (x x' : PointForm n N k) :
    (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
  productIntegrand fun y => [⟨x.2.1, x.2.2 y⟩, ⟨x'.2.1, x'.2.2 y⟩]

/-- What Wick's rule gives for two forms on configurations of `k` points, of which the first belongs
to fields of the representations `b` and the second to the conjugate fields. -/
def PointForm.contraction (oN : Manifold.Orientation (𝓡 n) N) (b : Fin k → Bool)
    (x x' : PointForm n N k) : ℂ :=
  x.1 * x'.1 * ((wickExponent n b x.2.1 x'.2.1).negOnePow : ℤˣ) *
    configurationIntegral (emptyOrientation n) oN (x.mul x')

/-- The formal sum `z 0 + z 1 + ⋯` is the **pairing** of the state `F` of the polarised manifold
`N` with the state `G` of the reversed one: the Gaussian integral of their product over the boundary
fields with the weight `exp ((i/ħ) (-1) ^ (d - 1) ∫ 𝔹 𝔸)`, by Wick's rule.  The part `z k` comes
from `k` fields of `F` and the conjugate ones of `G`.  The integral matches their points, so it is
that of the product of two forms on `N ^ k`, which give the principal parts.  For a clopen `aPart`
two states have exactly one pairing (`FieldTheoryResults.BVBFV.existsUnique_isGaussianPairing`).  It obeys
integration by parts: the pairing of a state with a product of `k` linear functionals `∫ β X` of the
boundary fields, for `β` with disjoint supports, is `(i ħ) ^ k` times the value of the state on
these `β`, up to sign (`FieldTheoryResults.BVBFV.isGaussianPairing_testState_iff`).

See more: cmr-perturbative-quantum-gauge p.31
See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.51
Convention: a formal integral for `d ≥ 2`, degree by degree in the fields (the sum over `k` may diverge); no residual fields, so numbers for half-densities; composite fields do not enter (p.53); where `F` depends on `𝔹` the fields change roles and `N` has the opposite orientation. -/
def IsGaussianPairing [Fintype ι] (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)
    (G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ) (z : ℕ → LaurentSeries ℂ) :
    Prop :=
  ∀ k : ℕ, ∃ (m : ℤ) (κ κ' : (Fin k → Bool) → (Fin k → ι) → ℤ → List (PointForm n N k)),
    (∀ b i e, (e ∈ Set.Iio m → κ b i e = [] ∧ κ' b i e = []) ∧
      HasPrincipalForms oN F b i e (κ b i e) ∧
      HasPrincipalForms oN G (fun a => !b a) i e (κ' b i e)) ∧
    (∀ b i e e', ∀ x ∈ κ b i e, ∀ x' ∈ κ' b i e',
      IsConfigurationIntegrable (emptyOrientation n) oN (x.mul x')) ∧
    ∀ e : ℤ, (z k).coeff e = (Complex.I * (-1) ^ n) ^ k / (k.factorial : ℂ) *
      ∑ b, ∑ i, ∑ e₁ ∈ Finset.Icc m (e - k - m),
        ((κ b i e₁ ×ˢ κ' b i (e - k - e₁)).map fun x => x.1.contraction oN b x.2).sum

end FieldTheoryResults.BVBFV
