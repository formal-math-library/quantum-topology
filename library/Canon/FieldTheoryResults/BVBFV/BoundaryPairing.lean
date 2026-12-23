/-
The pairing of the states of a polarised closed manifold with those of the reversed one.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.FieldTheory.BVBFV.SeamPairing

/-!
# The pairing of two spaces of states

Reversing the orientation of a polarised closed manifold and exchanging its two parts gives a
manifold whose boundary fields are conjugate to the given ones at every point.  In each polynomial
degree the principal parts of two states, the dependence on one-letter fields at distinct points,
are paired by Wick's rule for the Gaussian weight `exp ((i/ħ) (-1)^d ∫ ⟨𝔹, 𝔸⟩)`.

## Main definitions

* `FieldTheoryResults.BVBFV.IsPrincipalKernel`: a form gives one order of a principal part.
* `FieldTheoryResults.BVBFV.pairingSign`: the sign of Wick's rule.
* `FieldTheoryResults.BVBFV.IsDegreePairing`: the pairing, degree by degree.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {k : ℕ}

/-- A complex form on configurations of `k` points of `N`: its degree and its real and imaginary
parts. -/
abbrev ComplexKernel (n : ℕ) (N : Type) (k : ℕ) : Type :=
  Σ r : ℕ, ((Fin k → N) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ) ×
    ((Fin k → N) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ)

/-- The kind of a one-letter field. -/
def oneLetter (inA : Bool) (i : ι) {m : ℕ} (q : Fin m) : FieldKind ι :=
  (inA, ⟨[i], List.cons_ne_nil _ _⟩, (q : ℕ))

/-- The product of a complex kernel with forms at the points of a configuration standing to its
right, as an integrand. -/
def kernelPairing {k : ℕ} (fs : (Fin k → N) → List (HomForm (PowerVector n k)))
    (κ : ComplexKernel n N k) :
    (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
  (wedgeValue (⟨κ.1, κ.2.1 y⟩ :: fs y) (fun a => (w a).2) : ℂ) +
    Complex.I * (wedgeValue (⟨κ.1, κ.2.2 y⟩ :: fs y) fun a => (w a).2 : ℂ)

/-- The product of two complex kernels in this order, as an integrand. -/
def kernelsProduct {k : ℕ} (κ κ' : ComplexKernel n N k) :
    (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun x y w =>
  kernelPairing (fun y => [⟨κ'.1, κ'.2.1 y⟩]) κ x y w +
    Complex.I * kernelPairing (fun y => [⟨κ'.1, κ'.2.2 y⟩]) κ x y w

/-- A form on configurations of points of `N` is smooth at distinct points, in products of charts. -/
def IsSmoothAtDistinctPoints {q : ℕ} (κ : (Fin k → N) → PowerVector n k [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ c : Fin k → N, ContDiffOn ℝ ∞
    (fun u : PowerVector n k =>
      (κ fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap
        (ContinuousLinearMap.pi fun v =>
          (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            tangentCoordChange (𝓡 n) (c v) ((extChartAt (𝓡 n) (c v)).symm (u v))
              ((extChartAt (𝓡 n) (c v)).symm (u v))).comp (ContinuousLinearMap.proj v)))
    {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
      Function.Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)}

/-- The complex form `κ` is the **principal kernel** of order `e` in `ħ` of `F`, a state on the
boundary manifold `N` alone, that is a functional of its boundary fields, for one-letter fields of
representations `b`, components `i` and degrees `q`: it lives on the configurations with every
point in the part of its field, has at each point the degree complementary to the field there, and
the coefficient of `ħ ^ e` of `F` on fields with disjoint supports is the integral over
configurations of distinct points of `κ` times the fields, in this order; what `F` has on
diagonals, where several fields sit at one point, is no part of it.  Without residual
fields its values are numbers where those of the state of a manifold with boundary are
half-densities on the residual fields.

The kernels of the source come from smooth forms on compactified configurations.  This is not
asked here, so the notion is wider; `IsPrincipalPart` is the narrower one, and its forms give such
kernels.

See more: cmr-perturbative-quantum-gauge p.42
See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.55
Convention: setting: H_Σ (p.42), no residual fields, so numbers for half-densities; κ smooth at distinct points (p.53), as from effective actions; diagonal parts (fields at one point, p.55) left out, so disjoint supports test κ, unique up to a null set; asked integrable with all fields; κ left of the fields. -/
def IsPrincipalKernel (aPart : Set N) (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)
    (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (n + 1)) (e : ℤ)
    (κ : ComplexKernel n N k) : Prop :=
  (∀ y, ¬ (∀ a, y a ∈ bif b a then aPart else aPartᶜ) → κ.2.1 y = 0 ∧ κ.2.2 y = 0) ∧
  (∀ (y : Fin k → N) (c : Fin k → ℝ) (w : Fin κ.1 → PowerVector n k),
    κ.2.1 y (fun a r => c r • w a r) = (∏ r, c r ^ (n - (q r : ℕ))) * κ.2.1 y w ∧
      κ.2.2 y (fun a r => c r • w a r) = (∏ r, c r ^ (n - (q r : ℕ))) * κ.2.2 y w) ∧
  (IsSmoothAtDistinctPoints κ.2.1 ∧ IsSmoothAtDistinctPoints κ.2.2) ∧
  ∀ β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a)),
    IsConfigurationIntegrable (emptyOrientation n) oN
      (kernelPairing (fun y => List.ofFn fun a =>
        (⟨(q a : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a : ℕ)]→L[ℝ] ℝ from
          (β a).1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
            HomForm (PowerVector n k))) κ) ∧
    ((∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
    (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e =
      configurationIntegral (emptyOrientation n) oN
        (kernelPairing (fun y => List.ofFn fun a =>
          (⟨(q a : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a : ℕ)]→L[ℝ] ℝ from
            (β a).1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
              HomForm (PowerVector n k))) κ))

/-- The parity of the parameter of a one-letter field: its total degree, `1` for `𝔸` and `d - 2`
for `𝔹`, plus its form degree. -/
def pairingParity (n : ℕ) (inA : Bool) (q : Fin (n + 1)) : ℤ :=
  (if inA then 1 else (n : ℤ) + 1) + (q : ℕ)

/-- The sign of Wick's rule for `k` pairs of conjugate fields of which those of the first
functional have representations `b` and degrees `q`, with that of gathering the kernels: a pair
of parity `π` gives `(-1) ^ (π (1 + q))` and a further `(-1) ^ n` if the first field is an `𝔸`,
and two pairs exchange with the product of their parities. -/
def pairingSign (n : ℕ) {k : ℕ} (b : Fin k → Bool) (q : Fin k → Fin (n + 1)) : ℂ :=
  ((((∑ a, ((pairingParity n (b a) (q a)) * (1 + (q a : ℕ)) + if b a then (n : ℤ) else 0)) +
    ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
      pairingParity n (b a) (q a) * pairingParity n (b a') (q a')).negOnePow : ℤˣ) : ℤ) *
    interleavingSign n q

/-- The family `z` is the **pairing** `∗_Σ`, degree by degree, of the principal parts of two states
of one closed boundary manifold `N`, functionals of its boundary fields: `F` for the orientation
`oN` with `A`-part `aPart` and `G` for the opposite orientation with the parts exchanged, so that
the two polarisations are transversal.  It is the Gaussian integral over the boundary fields of the
product of these parts times the exponential of the weight as a formal sum over the polynomial
degree `k`, with `z k` its part of degree `k`: principal kernels give both, and the coefficient of
`ħ ^ e` of `z k` is `(i (-1)^d)^k / k!` times the sum over representations, components, degrees and
divisions of `e - k` of the sign of Wick's rule times the integral of the product of the kernels.
Degree `k` of a state can begin at `ħ ^ (-k)`, so the terms need not add up in Laurent series and
the sum over `k` stays formal.  For states only finitely many divisions of `e - k` contribute.  For
a clopen `aPart` the kernels are determined at distinct points, so `z` does not depend on their
choice; a kernel for `-oN` is `(-1) ^ k` times one for `oN`.

**This is not the integral of the whole states.**  Their parts on diagonals, where several fields
sit at one point, are left out, as the source leaves them out when it glues (p.51).  The Gaussian
integral of `∫ γ 𝔸 𝔸'` and `∫ u 𝔹 ∫ v 𝔹'` is a multiple of `∫ γ u v`, but their pairing here is
zero.  On states it is the pairing `IsGaussianPairing`.

See more: cmr-perturbative-quantum-gauge p.31
See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.51
Convention: setting: H_Σ, no residual or other boundary fields; ∗_Σ = formal sum of degree-k terms z k (may diverge); both kernels for the first orientation; weight per part (i/ħ)(-1)^d ∫𝔹𝔸 oriented as the 𝔹 side = p.43's (-1)^(d-1) as the 𝔸 side; only b, q sums need converge; e₁ sum finite for states. -/
def IsDegreePairing [Fintype ι] (aPart : Set N) (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)
    (G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ) (z : ℕ → LaurentSeries ℂ) :
    Prop :=
  ∀ k : ℕ,
  ∃ (κ κ' : (Fin k → Bool) → (Fin k → ι) → (Fin k → Fin (n + 1)) → ℤ → ComplexKernel n N k),
    (∀ b i q e, IsPrincipalKernel aPart oN F b i q e (κ b i q e) ∧
      IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e (κ' b i q e)) ∧
    (∀ i e e', IsConfigurationIntegrable (emptyOrientation n) oN fun x y w =>
      ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
        pairingSign n b q * kernelsProduct (κ b i q e) (κ' b i q e') x y w) ∧
    ∀ e : ℤ, (z k).coeff e = (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
      ∑ i : Fin k → ι, ∑ᶠ e₁ : ℤ,
        configurationIntegral (emptyOrientation n) oN fun x y w =>
          ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
            pairingSign n b q * kernelsProduct (κ b i q e₁) (κ' b i q (e - e₁ - k)) x y w

end FieldTheoryResults.BVBFV
