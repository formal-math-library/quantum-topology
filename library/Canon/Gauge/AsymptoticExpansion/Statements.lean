/-
The asymptotic expansion conjecture for the quantum invariants of 3-manifolds: statements.
-/
import Canon.Gauge.ChernSimons
import Canon.Gauge.ChernSimonsValues
import Canon.Gauge.TwistedCohomology
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.Irreducible
import Canon.Gauge.SpectralFlow
import Canon.Gauge.ReidemeisterTorsion
import Canon.Gauge.CartanType
import Canon.Gauge.SimpleGroup
import Canon.Gauge.DynkinIndex
import Canon.AlgebraicTopology.BettiNumber
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.MappingTorusQuotient
import Canon.Surface.Basic
import Canon.RootSystem.Highest
import Canon.RootSystem.LacingNumber
import Canon.QuantumInvariant.WRT
import Canon.WRT.Normalized
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The asymptotic expansion conjecture

The quantum invariants of a closed oriented 3-manifold `M` are expected to behave, as the level
grows, like the stationary phase expansion of the path integral of Chern and Simons: a finite sum
over the values of the Chern-Simons functional on the flat connections of `M`, each with a phase,
a power of the level and a power series in the inverse of the level.

* `Gauge.tendsto_wittenValue_sub_semiclassical`: the leading term for `SU(2)` proposed by Freed
  and Gompf, when all flat connections are isolated (open).
* `Gauge.tendsto_wittenValue_sub_semiclassical_of_seifertFibration`: the same leading term for
  manifolds with a Seifert fibration.
* `Gauge.exists_asymptotic_expansion_quantumInvariant`: a weaker form, which differs from our first reading, of the
  conjecture of Andersen, the existence of a full expansion for a compact simple simply connected
  group, with polynomials in the logarithm of the level for coefficients (open).
* `Gauge.exists_asymptotic_expansion_quantumInvariant_mappingTorus`: the expansion for `SU(n)`
  and the mapping torus of a diffeomorphism of finite order of a surface.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Gauge

/-- The semi-classical approximation of Freed and Gompf for the quantum `SU(2)` invariant, an
open conjecture.

Let `M` be a closed oriented 3-manifold and `g` a Riemannian metric on `M`.  Suppose that
`H¹(M, d_A) = 0` for every flat `SU(2)`-connection `A` on `M`, and that some flat connection
is irreducible.  Then `M` has a quantum `SU(2)` invariant at every level `k ≥ 1`, in the
normalisation of Witten in which the 3-sphere has the value `√(2/r) sin(π/r)` with `r = k + 2`,
and every irreducible flat connection `A` has a spectral flow modulo `8` for the metric `g` and,
for an invariant inner product of the Lie algebra, a Reidemeister torsion that is a number: the
spaces `H^q(M, d_A)` vanish in every degree `q` (they have empty bases), so that the torsion
needs no basis of the cohomology.  Let `S` be a set of irreducible flat connections that meets
every gauge equivalence class of irreducible flat connections in exactly one connection.  Then
`S` is finite; and whenever `Z k` is the quantum invariant of `M` at level `k`, and `sf A` is
the spectral flow modulo `8` of `A` for `g` and `τ A` the Reidemeister torsion of `A`, for any
invariant inner product of the Lie algebra and in the empty bases of its cohomology, for `A` in
`S`,

`Z k - (1/2) exp(-3πi (1 + b¹(M)) / 4) ∑_{A ∈ S} exp(2πi r CS(A)) r ^ ((h¹_A - h⁰_A) / 2)
  exp(-2πi (I_A / 4 + h⁰_A / 8)) √(τ A)`

tends to `0` as `k → ∞`.  Here `CS(A)` is the Chern-Simons invariant, `h⁰_A` and `h¹_A` are the
dimensions of `H⁰(M, d_A)` and `H¹(M, d_A)`, `I_A = sf A`, and `b¹(M)` is the first Betti number.

Catalogue: qt-prop-witten-s-asymptotic-expansion-conjecture-for-the-chern-simon
Convention: closed: compact, Hausdorff, connected; the sum over gauge classes is over any set `S` of representatives; invariant, torsions (any invariant inner product: same number) and spectral flows (straight path, any metric `g`) are claimed to exist, the limit is for all their values; `I_A` is in `0, …, 7`.
First proved or stated (we believe): Witten (1989), Quantum field theory and the Jones polynomial; Freed, Gompf (1991), Computer calculation of Witten's 3-manifold invariant. -/
theorem tendsto_wittenValue_sub_semiclassical
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hirr : ∃ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible) :
    (∀ k : ℕ, 1 ≤ k → ∃ z : ℂ, WRT.IsWittenValue (k + 2) M o z) ∧
    (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible →
        (∃ i : ZMod 8, IsSpectralFlow g o A i) ∧
          ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ),
            IsReidemeisterTorsion A B h t) ∧
    ∀ S : Set (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible) →
      (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        A.IsFlat → A.IsIrreducible → ∃! B, B ∈ S ∧ GaugeEquivalent A B) →
      S.Finite ∧
      ∀ Z : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (Z k)) →
      ∀ sf : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ZMod 8,
        (∀ A ∈ S, IsSpectralFlow g o A (sf A)) →
      ∀ τ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ,
        (∀ A ∈ S, ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)),
          IsReidemeisterTorsion A B h (τ A)) →
        Filter.Tendsto
          (fun k : ℕ => Z k - 1 / 2 *
            Complex.exp (-3 * Real.pi * Complex.I *
              (1 + (AlgebraicTopology.bettiNumber 1 M).toNat) / 4) *
            ∑ᶠ A ∈ S,
              Complex.exp (2 * Real.pi * Complex.I * (k + 2) * chernSimons o A) *
              (((k + 2 : ℝ) ^ (((Module.finrank ℝ (A.twistedCohomology 1) : ℝ) -
                  Module.finrank ℝ (A.twistedCohomology 0)) / 2) : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I *
                (((sf A).val : ℂ) / 4 + (Module.finrank ℝ (A.twistedCohomology 0) : ℂ) / 8)) *
              (Real.sqrt (τ A) : ℂ))
          Filter.atTop (nhds 0) :=
  sorry

/-- The leading asymptotics of the quantum `SU(2)` invariant of a Seifert fibred manifold.

Let `M` be a closed oriented 3-manifold that has a Seifert fibration, and let `g` be a
Riemannian metric on `M`.  Suppose that the flat `SU(2)`-connections on `M` fall into finitely
many gauge equivalence classes, that `H¹(M, d_A) = 0` for every flat connection `A`, and that
some flat connection is irreducible.  Then `M` has a quantum `SU(2)` invariant at every level
`k ≥ 1`, in the normalisation of Witten, and every irreducible flat connection `A` has a
spectral flow modulo `8` for the metric `g` and, for an invariant inner product of the Lie
algebra, a Reidemeister torsion that is a number: the spaces `H^q(M, d_A)` vanish in every
degree `q` (they have empty bases), so that the torsion needs no basis of the cohomology.  Let
`S` be a set of irreducible flat connections that meets every gauge equivalence class of
irreducible flat connections in exactly one connection.  Whenever `F k` is the quantum invariant
of `M` at level `k`, and `sf A` is the spectral flow modulo `8` of `A` for `g` and `τ A` the
Reidemeister torsion of `A`, for any invariant inner product of the Lie algebra and in the empty
bases of its cohomology, for `A` in `S`,

`F k - (1/2) exp(-3πi / 4) ∑_{A ∈ S} exp(2πi CS(A) (k + 2)) exp(-2πi I_A / 4) √(τ A)`

tends to `0` as `k → ∞`, where `CS(A)` is the Chern-Simons invariant and `I_A = sf A`.

Catalogue: qt-lem-proved-special-cases-of-the-asymptotic-expansion-conjecture
Convention: closed: compact, Hausdorff, connected; the sum over gauge classes is over any set `S` of representatives; invariant, torsions (any invariant inner product: same number) and spectral flows (straight path, any metric `g`) are claimed to exist, the limit is for all their values; `I_A` is in `0, …, 7`.
First proved or stated (we believe): Rozansky (1995), A large k asymptotics of Witten's invariant of Seifert manifolds. -/
theorem tendsto_wittenValue_sub_semiclassical_of_seifertFibration
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hM : Nonempty (Manifold3.SeifertFibration M))
    (hfin : ∃ T : Finset (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
        ∃ B ∈ T, GaugeEquivalent A B)
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hirr : ∃ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible) :
    (∀ k : ℕ, 1 ≤ k → ∃ z : ℂ, WRT.IsWittenValue (k + 2) M o z) ∧
    (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible →
        (∃ i : ZMod 8, IsSpectralFlow g o A i) ∧
          ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ),
            IsReidemeisterTorsion A B h t) ∧
    ∀ S : Set (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible) →
      (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        A.IsFlat → A.IsIrreducible → ∃! B, B ∈ S ∧ GaugeEquivalent A B) →
      ∀ F : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (F k)) →
      ∀ sf : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ZMod 8,
        (∀ A ∈ S, IsSpectralFlow g o A (sf A)) →
      ∀ τ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ,
        (∀ A ∈ S, ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)),
          IsReidemeisterTorsion A B h (τ A)) →
        Filter.Tendsto
          (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) *
            ∑ᶠ A ∈ S,
              Complex.exp (2 * Real.pi * Complex.I * chernSimons o A * (k + 2)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((sf A).val : ℂ) / 4) *
              (Real.sqrt (τ A) : ℂ))
          Filter.atTop (nhds 0) :=
  sorry

/-- A form of the asymptotic expansion conjecture of Andersen that differs from the printed one as we read it: an open conjecture, and a
weaker claim than the printed one.

In print the coefficients are constants.  The value `c_j` of the Chern-Simons functional has the
term `exp(2πi r c_j) r ^ d_j exp(πi I_j / 4) v_j (1 + ∑_{e ≥ 1} a_j^e r ^ (-e))`, where `d_j` and
`I_j` are rational, `v_j` is positive and the `a_j^e` are complex numbers, and the error after the
order `E` is at most a constant times `r ^ (max_j d_j - E - 1)`.  That claim, as we read and formalise it, fails in Lean for `SU(2)`,
even with arbitrary complex numbers, zero among them, for the amplitudes
(`Disproofs.not_forall_exists_rational_expansion`), and also with half-integers for the
exponents and steps of `1/2` (`Disproofs.not_forall_exists_half_integral_expansion`): there is
a closed 3-manifold whose invariants grow like a power of `r` times `log r`.

In the form below polynomials in `log r`, which may be zero, take the place of the constants, the
powers of `r` go down in steps of `1/2`, and the bound for the error has a power of `1 + log r` as a
further factor.  It therefore claims less: an invariant that grows like `log r` would satisfy it,
but has no expansion with constant coefficients.

Let `G` be a compact, simple, simply connected Lie group, given as a group of complex matrices, let
`C` be the Cartan datum of its complexified Lie algebra, a simple one, and let `h` be the dual
Coxeter number of `C`.  Let `M` be a closed oriented 3-manifold and `N` an oriented smooth manifold
diffeomorphic to `S¹ × S²`.  For every integer `r ≥ h`, that is, for `r = k + h` with a level
`k ≥ 0`, both `M` and `N` have a quantum invariant for `C` at the root of unity
`exp(2πi / (2 d D r))`, where `d` is the lacing number and `D` the determinant of the Cartan matrix,
in the normalisation of Habiro and Le, and the invariant of `N` does not vanish; another
normalisation would change only the `d_j` and `b_j^e` below.  The Chern-Simons functional, in the
basic inner product of the Lie algebra, takes finitely many values in `ℝ/ℤ` on the flat
`G`-connections on `M`: there are real numbers `c 0 = 0, c 1, …, c m` that represent these values
without repetition.  And there are half-integers `d_j / 2` and complex polynomials `b_j^e`, for
`0 ≤ j ≤ m` and `e ≥ 0`, such that for every `E ≥ 0` there are constants `c_E` and `p_E` with

`|z / z₀ - ∑_j exp(2πi r c_j) r ^ (d_j / 2) ∑_{e = 0}^{E} b_j^e(log r) r ^ (-e / 2)|
  ≤ c_E (1 + log r) ^ p_E r ^ (max_j d_j / 2 - (E + 1) / 2)`

for all integers `r ≥ h`, where `z` and `z₀` are the quantum invariants of `M` and of `N` at the
root of unity above.

Catalogue: qt-thm-andersen-s-asymptotic-expansion-conjecture
Convention: `G` is a matrix group, `C` its Cartan type, `N` any oriented manifold diffeomorphic to `S¹ × S²`; closed: compact, Hausdorff, connected; level `r` is the root `exp(2πi / (2 d D r))`; the invariants (Habiro, Le; rescaling alters `d_j, b_j^e`) are claimed to exist, the bound is for all their values.
First proved or stated (we believe): Andersen (1995), The Witten invariant of finite order mapping tori I. -/
theorem exists_asymptotic_expansion_quantumInvariant
    {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) (hG : IsCompactSimplyConnectedSimple G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (C : QuantumGroup.CartanDatum ι) (hC : C.IsSimple)
    (hGC : HasCartanType G C.cartan)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
      Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (∀ r : ℕ, C.dualCoxeterNumber ≤ r →
      (∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
        (2 * C.rootLengthRatio * C.index * r))) M o z) ∧
      (∃ z₀ : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
        (2 * C.rootLengthRatio * C.index * r))) N oN z₀) ∧
      ∀ z₀ : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
        (2 * C.rootLengthRatio * C.index * r))) N oN z₀ → z₀ ≠ 0) ∧
    ∃ (m : ℕ) (c : Fin (m + 1) → ℝ), c 0 = 0 ∧
      Function.Injective (fun j => (c j : AddCircle (1 : ℝ))) ∧
      Set.range (fun j => (c j : AddCircle (1 : ℝ))) = flatChernSimonsValues o G ∧
      ∃ (d : Fin (m + 1) → ℤ) (b : Fin (m + 1) → ℕ → Polynomial ℂ),
        ∀ E : ℕ, ∃ cE pE : ℝ, ∀ r : ℕ, C.dualCoxeterNumber ≤ r → ∀ z z₀ : ℂ,
          WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
            (2 * C.rootLengthRatio * C.index * r))) M o z →
          WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
            (2 * C.rootLengthRatio * C.index * r))) N oN z₀ →
          ‖z / z₀ -
              ∑ j, Complex.exp (2 * Real.pi * Complex.I * r * c j) *
                (((r : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) *
                ∑ e ∈ Finset.range (E + 1),
                  (b j e).eval (Real.log r : ℂ) * (((r : ℝ) ^ (-(e : ℝ) / 2) : ℝ) : ℂ)‖ ≤
            cE * (1 + Real.log r) ^ pE *
              (r : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (E + 1) / 2) :=
  sorry

/-- The asymptotic expansion of the quantum `SU(n)` invariants of the mapping torus of a
diffeomorphism of finite order (Andersen and Himpel).

Let `S` be a closed oriented surface of genus at least `2`, let `f` be a diffeomorphism of `S`
that preserves the orientation and has finite order, and let `M` be its mapping torus, a closed
3-manifold with the projection `p : S × ℝ → M`, oriented so that `p` carries the product of the
orientation of `S` and the standard orientation of the line to the orientation of `M`.  Let
`n ≥ 2` and let `C` be the Cartan datum of type `A_{n-1}`.  Then `M` has, for every level
`k ≥ 1`, a quantum invariant for `C` at the root of unity `exp(2πi / (2 d D (k + h)))`, where
`d = 1` is the lacing number, `D = n` the determinant of the Cartan matrix and `h = n` the dual
Coxeter number.  The Chern-Simons functional takes finitely many values in `ℝ/ℤ` on the flat
`SU(n)`-connections on `M`, among them `0`: there are real numbers `q 0 = 0, q 1, …, q N` that
represent these values without repetition.  And whenever `Z k` is the quantum invariant of `M`
at level `k`, for every `k ≥ 1`, there are half-integers `d_j / 2`, complex numbers `b_j` and
complex numbers `a_j^l`, for `0 ≤ j ≤ N` and `l ≥ 1`, such that for every `L ≥ 0`

`Z k - ∑_j exp(2πi k q_j) k ^ (d_j / 2) b_j (1 + ∑_{l = 1}^{L} a_j^l k ^ (-l / 2))`

is `O(k ^ (max_j d_j / 2 - (L + 1) / 2))` as `k → ∞`.

Catalogue: qt-thm-newst-009
Convention: the group is `SU(n)`, where the surgery invariant, used here, is the gauge-theoretic one of Andersen and Himpel (Andersen, Ueno); level `k` is at the root `exp(2πi / (2 n (k + n)))`; the invariant, `1` on the 3-sphere, is claimed to exist; other normalisations change only `b_j`, `d_j`, `a_j^l`.
First proved or stated (we believe): Andersen (1995), The Witten-Reshetikhin-Turaev invariants of finite order mapping tori I [preprint, published 2013]; Andersen, Ueno (2015), Construction of the Witten-Reshetikhin-Turaev TQFT from conformal field theory. -/
theorem exists_asymptotic_expansion_quantumInvariant_mappingTorus
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (f : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) (hf : oS.Preserves oS f)
    (hfin : ∃ m : ℕ, 1 ≤ m ∧ ∀ x, f^[m] x = x)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (p : S × ℝ → M)
    (hp : Manifold3.IsMappingTorusQuotient (𝓡 3) f p)
    (hpo : (oS.prod Manifold3.realLineOrientation).Preserves o p)
    (n : ℕ) (hn : 2 ≤ n)
    (C : QuantumGroup.CartanDatum (Fin (n - 1))) (hC : C.cartan = CartanMatrix.A (n - 1))
    (hCs : C.IsSimple) :
    (∀ k : ℕ, 1 ≤ k → ∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
      (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o z) ∧
    ∃ (N : ℕ) (q : Fin (N + 1) → ℝ), q 0 = 0 ∧
      Function.Injective (fun j => (q j : AddCircle (1 : ℝ))) ∧
      Set.range (fun j => (q j : AddCircle (1 : ℝ))) =
        flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin n) ℂ) ∧
      ∀ Z : ℕ → ℂ,
        (∀ k : ℕ, 1 ≤ k → WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o (Z k)) →
        ∃ (d : Fin (N + 1) → ℤ) (b : Fin (N + 1) → ℂ) (a : Fin (N + 1) → ℕ → ℂ),
          ∀ L : ℕ,
            (fun k : ℕ => Z k - ∑ j, Complex.exp (2 * Real.pi * Complex.I * k * q j) *
                (((k : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) * b j *
                (1 + ∑ l ∈ Finset.Icc 1 L, a j l * (((k : ℝ) ^ (-(l : ℝ) / 2) : ℝ) : ℂ)))
              =O[Filter.atTop] fun k : ℕ => (k : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (L + 1) / 2) :=
  sorry

end Gauge
