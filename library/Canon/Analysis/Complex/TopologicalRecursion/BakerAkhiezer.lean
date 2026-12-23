import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

noncomputable section

open Filter Topology Polynomial Manifold
open scoped ContDiff

namespace TopologicalRecursion

/-- Formal series `Σ_a e^{N a} f_a(1/N)` (finite sums, `f_a ∈ ℂ⟦1/N⟧`);
`single a f = e^{N a} f(1/N)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
abbrev WKBSeries := AddMonoidAlgebra (PowerSeries ℂ) ℂ

/-- The substitution `N ↦ -N`, a ring automorphism: `e^{N a} f(1/N) ↦ e^{-N a} f(-1/N)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-5).
Catalogue: qt-not-notation-phi-alpha-n. -/
def WKBSeries.negN : WKBSeries →+* WKBSeries :=
  (AddMonoidAlgebra.mapRingHom ℂ (PowerSeries.rescale (-1 : ℂ))).comp
    (AddMonoidAlgebra.mapDomainRingHom (PowerSeries ℂ) (-AddMonoidHom.id ℂ))

/-- A spectral curve read on its fundamental domain `U` in a coordinate `z`: `x`, `y dx` and the
prime form `E(p, q) = primeForm z(p) z(q) · (dz(p) dz(q))^{-1/2}`. The chart of a spectral
curve `S` in a coordinate `F : S.FundamentalChart κ` is `F.toSpectralCurveChart`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
structure SpectralCurveChart where
  /-- The fundamental domain `U`, in the coordinate `z`. -/
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  isSimplyConnected_domain : IsSimplyConnected domain
  /-- The function `x`, as a function of `z`. -/
  x : ℂ → ℂ
  meromorphicOn_x : MeromorphicOn x domain
  /-- The differential `y dx = ydx(z) dz`. -/
  ydx : ℂ → ℂ
  meromorphicOn_ydx : MeromorphicOn ydx domain
  /-- The prime form in the coordinate `z`. -/
  primeForm : ℂ → ℂ → ℂ
  analyticOnNhd_primeForm : ∀ q ∈ domain, AnalyticOnNhd ℂ (primeForm · q) domain
  primeForm_swap : ∀ p ∈ domain, ∀ q ∈ domain, primeForm q p = -primeForm p q
  primeForm_eq_zero_iff : ∀ p ∈ domain, ∀ q ∈ domain, primeForm p q = 0 ↔ p = q
  hasDerivAt_primeForm : ∀ q ∈ domain, HasDerivAt (primeForm · q) 1 q

namespace SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {ι : Type*}

/-- A coordinate `z` on the fundamental domain of the spectral curve `S`, for a symmetric matrix
`κ` (`isSymm`; the source requires `κ` to be symmetric, §3.1.7, p. 15): a holomorphic embedding
`φ` of an open, simply connected `U ⊆ ℂ` into `X`, and the prime form `e` in that coordinate,
with the laws of `SpectralCurveChart` and tied to `S` and `κ` by
`∂_z ∂_w ln e(z, w) = B_κ(φ z, φ w)` in `dz dw`, i.e.
`S.modifiedBergman κ (φ z) (φ w) · (x ∘ φ)'(z) · (x ∘ φ)'(w)` (`B_κ`, the modified Bergman kernel
(3-27), is stored against `dx dx`), for `z ≠ w` where `x ∘ φ` is analytic with `(x ∘ φ)' ≠ 0`.
`φ(U)` plays the part of the fundamental domain `fundamentalDomain A B` (a `SpectralCurve`
carries no cycles `A`, `B`).
WHICH PRIME FORM. `e` is the `z`-reading of the modified prime form NORMALISED ON THE DIAGONAL
(`hasDerivAt_primeForm`: `∂_z e(z, w) = 1` at `z = w`); with the other laws this determines `e`.
Write `E₀` for the prime form (3-16), which the print underlines (`PrimeFormData.primeForm`),
and `u` for the Abel map. Then `e` reads `E₀(p, q) e^{-iπ (u(p) - u(q))ᵗ κ (u(p) - u(q))}`, which
is the modified prime form printed in (3-30), `E₀(p, q) e^{2iπ uᵗ(p) κ u(q)}`
(`PrimeFormData.modifiedPrimeForm`), times `e^{-iπ uᵗ(p) κ u(p)}` and times
`e^{-iπ uᵗ(q) κ u(q)}`, one factor at each point. At `κ = 0` it is the reading
`E₀(φ z, φ w) √(dζ(φ z)/dz) √(dζ(φ w)/dw)` of the prime form (3-16). For `κ ≠ 0` it is NOT the
formula printed in (3-30): that formula has derivative `e^{2iπ uᵗ(q) κ u(q)}` on the diagonal and
is the `primeForm` of no chart, unless `uᵗ κ u` is an integer on `U`. These identifications are
not proved in this library: a `SpectralCurve` carries the forms `du_j`
and no Abel map `u`, so (3-30) cannot be stated over it.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1);
§3.1.7–§3.1.9, Eq. (3-27), (3-30), pp. 15–16.
Catalogue: qt-def-formal-kernel-k-n. -/
structure FundamentalChart (S : SpectralCurve X ι) [Fintype ι]
    (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) where
  /-- `κ` is symmetric: the source's ⸤symmetric matrix⸥ (§3.1.7, p. 15). -/
  isSymm : κ.IsSymm
  /-- The domain `U` of the coordinate `z`. -/
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  isSimplyConnected_domain : IsSimplyConnected domain
  /-- The embedding `φ : U → X`, the inverse of the coordinate `z`. -/
  embedding : ℂ → X
  contMDiffOn_embedding : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω embedding domain
  injOn_embedding : Set.InjOn embedding domain
  /-- The prime form in the coordinate `z`. -/
  primeForm : ℂ → ℂ → ℂ
  analyticOnNhd_primeForm : ∀ q ∈ domain, AnalyticOnNhd ℂ (primeForm · q) domain
  primeForm_swap : ∀ p ∈ domain, ∀ q ∈ domain, primeForm q p = -primeForm p q
  primeForm_eq_zero_iff : ∀ p ∈ domain, ∀ q ∈ domain, primeForm p q = 0 ↔ p = q
  /-- The normalisation on the diagonal: `∂_z e(z, w) = 1` at `z = w`. -/
  hasDerivAt_primeForm : ∀ q ∈ domain, HasDerivAt (primeForm · q) 1 q
  /-- `∂_z ∂_w ln e(z, w) = B_κ(φ z, φ w) (x ∘ φ)'(z) (x ∘ φ)'(w)` off the diagonal, away from
  the poles and branch points of `x ∘ φ`; `B_κ` is the modified Bergman kernel (3-27). -/
  deriv_logDeriv_primeForm : ∀ z ∈ domain, ∀ w ∈ domain, z ≠ w →
    AnalyticAt ℂ (S.x ∘ embedding) z → deriv (S.x ∘ embedding) z ≠ 0 →
    AnalyticAt ℂ (S.x ∘ embedding) w → deriv (S.x ∘ embedding) w ≠ 0 →
    deriv (fun z' => logDeriv (primeForm z') w) z =
      S.modifiedBergman κ (embedding z) (embedding w) * deriv (S.x ∘ embedding) z *
        deriv (S.x ∘ embedding) w

namespace FundamentalChart

variable [Fintype ι] {S : SpectralCurve X ι} {κ : Matrix (Fin S.genus) (Fin S.genus) ℂ}
  (F : S.FundamentalChart κ)

/-- The chart of `S` in the coordinate `z`: `x := S.x ∘ φ` and `y dx := (S.y ∘ φ) · (S.x ∘ φ)' dz`.
With `F.correlatorFamily` as `W` (the correlators of the chart's `κ`), its `formalKernel` is
`K_N` of `S` and `κ` read with the modified prime form normalised on the diagonal (see
`FundamentalChart`): the kernel with the normalisation near the diagonal stated in the source
(p. 44). For `κ ≠ 0` it is (9-1) read with the modified prime form as printed in (3-30), times
`e^{iπ (uᵗ(ξ) κ u(ξ) + uᵗ(η) κ u(η))}` (`u` the Abel map; not proved in this library);
at `κ = 0` the two readings agree. Its `bakerAkhiezer` is `ψ_{α,N}` of `S` and `κ`, read with
the same prime form ((9-5), p. 45, prints `E(ξ, α)` where (9-1) prints `E(ξ, η)`; so the same
remark holds with `α` for `η`, again not proved here),
when `α.localParam` is the source's `ζ_α` (`x^{-1/d_α}` at a pole of `x` of degree
`d_α`, or `(x - x(α))^{1/d_α}`); another local parameter changes `ψ` by an `N`-dependent constant
factor (`ζ ↦ c ζ` multiplies it by `e^{-N t_α ln c} c^{-1/2}`). The base point `o` must differ
from `α` (at `o = α` the terms `V_α(o) - t_α ln z_α(o)` are junk).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def toSpectralCurveChart : SpectralCurveChart where
  domain := F.domain
  isOpen_domain := F.isOpen_domain
  isSimplyConnected_domain := F.isSimplyConnected_domain
  x := S.x ∘ F.embedding
  meromorphicOn_x := by
    have key : ∀ {f : X → ℂ},
        (∀ p, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) →
        MeromorphicOn (f ∘ F.embedding) F.domain := fun {f} hf z hz => by
      obtain ⟨hc, hd⟩ := contMDiffAt_iff.1
        (F.contMDiffOn_embedding.contMDiffAt (F.isOpen_domain.mem_nhds hz))
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        modelWithCornersSelf_coe, Set.range_id, Function.comp_id, id_eq,
        contDiffWithinAt_univ] at hd
      refine ((hf (F.embedding z)).comp_analyticAt
        (g := extChartAt 𝓘(ℂ) (F.embedding z) ∘ F.embedding) hd.analyticAt).congr
        (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
      filter_upwards
        [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (F.embedding z))] with w hw
      exact congrArg f ((extChartAt 𝓘(ℂ) (F.embedding z)).left_inv hw)
    exact key S.meromorphicAt_x
  ydx := (S.y ∘ F.embedding) * deriv (S.x ∘ F.embedding)
  meromorphicOn_ydx := by
    have key : ∀ {f : X → ℂ},
        (∀ p, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) →
        MeromorphicOn (f ∘ F.embedding) F.domain := fun {f} hf z hz => by
      obtain ⟨hc, hd⟩ := contMDiffAt_iff.1
        (F.contMDiffOn_embedding.contMDiffAt (F.isOpen_domain.mem_nhds hz))
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        modelWithCornersSelf_coe, Set.range_id, Function.comp_id, id_eq,
        contDiffWithinAt_univ] at hd
      refine ((hf (F.embedding z)).comp_analyticAt
        (g := extChartAt 𝓘(ℂ) (F.embedding z) ∘ F.embedding) hd.analyticAt).congr
        (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
      filter_upwards
        [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (F.embedding z))] with w hw
      exact congrArg f ((extChartAt 𝓘(ℂ) (F.embedding z)).left_inv hw)
    exact (key S.meromorphicAt_y).mul (key S.meromorphicAt_x).deriv
  primeForm := F.primeForm
  analyticOnNhd_primeForm := F.analyticOnNhd_primeForm
  primeForm_swap := F.primeForm_swap
  primeForm_eq_zero_iff := F.primeForm_eq_zero_iff
  hasDerivAt_primeForm := F.hasDerivAt_primeForm

/-- The correlators `W_l^(g)` of `S` in the coordinate `z`, the `W` of `formalKernel` and
`bakerAkhiezer`: `W g (k+1) (z_0, …, z_k) = S.correlator κ g k (φ(z_0), …, φ(z_k)) ·
Π_i (x ∘ φ)'(z_i)`, the coefficient of `dz_0 ⋯ dz_k` in `W_{k+1}^(g)`, with the `κ` of the chart:
the matrix of the correlators is the matrix of the chart's law for the prime form. `W g 0 := 0`
is never read: `quantumCorrection` uses only `l ≥ 1`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def correlatorFamily : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ
  | _, 0, _ => 0
  | g, k + 1, z => S.correlator κ g k (F.embedding ∘ z) * ∏ i, deriv (S.x ∘ F.embedding) (z i)

end FundamentalChart

end SpectralCurve

/-- `∫_γ f(z) dz` along a path `γ` in `U ⊆ ℂ`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def pathIntegral {U : Set ℂ} {a b : U} (γ : Path a b) (f : ℂ → ℂ) : ℂ :=
  ∫ᶜ p in γ.map continuous_subtype_val, f p • ContinuousLinearMap.id ℂ ℂ

/-- `∫_γ ⋯ ∫_γ w(p_1, …, p_l) dp_1 ⋯ dp_l`, every variable along `γ`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def iteratedPathIntegral {U : Set ℂ} {a b : U} (γ : Path a b) :
    (l : ℕ) → ((Fin l → ℂ) → ℂ) → ℂ
  | 0, w => w Fin.elim0
  | l + 1, w => pathIntegral γ fun p => iteratedPathIntegral γ l fun ps => w (Fin.cons p ps)

/-- `exp(Σ_{2g-2+l>0} N^{2-2g-l}/l! ∫_γ ⋯ ∫_γ W_l^(g))` in `X = 1/N`: the exponent's coefficient
of `X^k`, `k ≥ 1`, collects `l = k + 2 - 2g ≥ 1`.
SIGN. The sum has a plus sign. A minus sign before it, as we read (9-1), differs from the sign that goes with the factor
`e^{-N ∫ y dx}` and the correlators of the source's recursion, which are those of this library
(`SpectralCurve.correlator`): on the Airy curve `x = z²`, `y = z` the first correction, for a path
from the pole `∞` to `z`, is then `5/(48 N z³)`, while the Airy function has `-5/(48 N z³)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def quantumCorrection (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ) {U : Set ℂ} {a b : U}
    (γ : Path a b) : PowerSeries ℂ :=
  PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else
    ∑ g ∈ Finset.range ((k + 1) / 2 + 1), ((k + 2 - 2 * g).factorial : ℂ)⁻¹ *
      iteratedPathIntegral γ (k + 2 - 2 * g) (W g (k + 2 - 2 * g))) (PowerSeries.exp ℂ)

namespace SpectralCurveChart

/-- `√(dx(ξ)/dx(η))` continued along `γ : η ⇝ ξ`, as `exp(½ ∫_γ x''/x' dz)`.
REGIME. The source states the conditions under which this root is taken (p. 44). This
is the root continued along `γ` when `γ` is `C¹` and `x` is analytic with `x' ≠ 0` at every point
of `γ` (no pole and no zero of `dx` on the path). The definition is total, wider than the print:
on a path along which `x''/x'` is not integrable the integral is `0` by Mathlib's convention and
the value is `1` (so on a `C¹` path through a simple zero of `dx`, where `x''/x'` has a simple
pole: a remark, not proved in this library). That `1` is a convention of this library; it is
not the print's root, and no sentence of the source gives it a meaning.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def sqrtDxRatio (C : SpectralCurveChart) {a b : C.domain} (γ : Path a b) : ℂ :=
  Complex.exp (pathIntegral γ (fun p => deriv (deriv C.x) p / deriv C.x p) / 2)

/-- The formal kernel `K_N(ξ, η) = e^{-N ∫_η^ξ y dx} / √(E(ξ,η)² dx(ξ) dx(η)) · exp(-Σ_{2g-2+l>0}
N^{2-2g-l}/l! ∫_η^ξ ⋯ ∫_η^ξ W_l^(g))`, all integrals along `γ : η ⇝ ξ`.
REGIME. The source states the conditions under which the kernel is defined (pp. 44–45).
The definition is the printed kernel for
`ξ ≠ η` and a `C¹` path `γ` in the domain along which `x` is analytic with `x' ≠ 0`. It is total,
wider than the print, and outside that regime its values are conventions of this library that
say nothing of the source: `0` on the diagonal `ξ = η`, where the print has a simple pole
(`primeForm ξ ξ = 0` and `0⁻¹ = 0`); `0` when `η` is a zero of `dx`; and on a path through a
zero of `dx` the factor `sqrtDxRatio γ` is the conventional `1`. The source treats the kernel
at a branch point separately (p. 45): the printed kernel at a branch point is not this
formula's value there.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1).
Catalogue: qt-def-formal-kernel-k-n. -/
def formalKernel (C : SpectralCurveChart) (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ)
    {ξ η : C.domain} (γ : Path η ξ) : WKBSeries :=
  AddMonoidAlgebra.single (-pathIntegral γ C.ydx)
    ((C.primeForm ξ η * deriv C.x η * C.sqrtDxRatio γ)⁻¹ • quantumCorrection W γ)

/-- `y dx - dV_α + t_α dz_α/z_α` in the coordinate `z`, where `z_α = 1/ζ_α` and `V_α = P(z_α)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1,
Eq. (9-5), (9-6).
Catalogue: qt-def-baker-akhiezer-function. -/
def regularizedForm (C : SpectralCurveChart) (ζ : ℂ → ℂ) (P : ℂ[X]) (t : ℂ) (p : ℂ) : ℂ :=
  C.ydx p - deriv (fun q => P.eval (ζ q)⁻¹) p - t * (deriv ζ p / ζ p)

/-- A pole `α` of `y dx`: a local parameter `ζ_α` at `α` (`z_α = 1/ζ_α`), the potential
`V_α = P(z_α)` with `P(0) = 0`, and `t_α`, such that `y dx - dV_α + t_α dz_α/z_α` is holomorphic
at `α`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1,
Eq. (9-5), (9-6).
Catalogue: qt-def-baker-akhiezer-function. -/
structure PoleData (C : SpectralCurveChart) where
  /-- The pole `α`. -/
  point : C.domain
  /-- The local parameter `ζ_α = 1/z_α`. -/
  localParam : ℂ → ℂ
  analyticAt_localParam : AnalyticAt ℂ localParam point
  localParam_point : localParam point = 0
  deriv_localParam_ne_zero : deriv localParam point ≠ 0
  /-- `V_α = potential(z_α)`. -/
  potential : ℂ[X]
  coeff_potential_zero : potential.coeff 0 = 0
  /-- The parameter `t_α`. -/
  temperature : ℂ
  regular : ∃ h : ℂ → ℂ, AnalyticAt ℂ h point ∧
    C.regularizedForm localParam potential temperature =ᶠ[𝓝[≠] (point : ℂ)] h

/-- The formal Baker–Akhiezer function, with base point `o`, `γ₀ : α ⇝ o`, `γ : o ⇝ ξ`:
`ψ_{α,N}(ξ) = e^{-N(∫_o^ξ y dx + ∫_α^o (y dx - dV_α + t_α dz_α/z_α) + V_α(o) - t_α ln z_α(o))}
/ √(E(ξ,α)² dx(ξ) dζ_α(α)) · exp(-Σ_{2g-2+l>0} N^{2-2g-l}/l! ∫_α^ξ ⋯ ∫_α^ξ W_l^(g))`.
REGIME. The source (p. 45) defines the function by (9-5) and continues it to the whole curve
by (9-6). The
definition is the printed function for `ξ ≠ α`, a base point `o ≠ α`, and `C¹` paths in the
domain with `x` analytic and `x' ≠ 0` along `γ`. It is total, wider than the print, and outside
that regime its values are conventions of this library that say nothing of the source: `0` at
`ξ = α` (`primeForm α α = 0` and `0⁻¹ = 0`), where the printed function has the factor
`1/E(ξ, α)`; at `o = α` the terms `V_α(o) - t_α ln z_α(o)` are `0` (`0⁻¹ = 0`,
`Complex.log 0 = 0`), where the printed terms have no value; and on a path `γ` through a zero
of `dx` the factor `sqrtDxRatio γ` is the conventional `1`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1,
Eq. (9-5), (9-6).
Catalogue: qt-def-baker-akhiezer-function. -/
def bakerAkhiezer (C : SpectralCurveChart) (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ)
    (α : C.PoleData) {o ξ : C.domain} (γ₀ : Path α.point o) (γ : Path o ξ) : WKBSeries :=
  AddMonoidAlgebra.single
    (-(pathIntegral γ C.ydx + pathIntegral γ₀ (C.regularizedForm α.localParam α.potential
        α.temperature) + α.potential.eval (α.localParam o)⁻¹ -
      α.temperature * Complex.log (α.localParam o)⁻¹))
    ((C.primeForm ξ α.point *
        Complex.exp (Complex.log (deriv C.x o * deriv α.localParam α.point) / 2) *
        C.sqrtDxRatio γ)⁻¹ • quantumCorrection W (γ₀.trans γ))

/-- The notation `φ_{α,N}(ξ) = ψ_{α,-N}(ξ)`.
REGIME. That of `bakerAkhiezer`: the printed `φ_{α,N}` for `ξ ≠ α`, a base point `o ≠ α` and
paths as there. It is total, wider than the print: outside that regime it is `negN` of the
conventional values of `bakerAkhiezer` (`0` at `ξ = α`), which say nothing of the source.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-5).
Catalogue: qt-not-notation-phi-alpha-n. -/
def dualBakerAkhiezer (C : SpectralCurveChart) (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ)
    (α : C.PoleData) {o ξ : C.domain} (γ₀ : Path α.point o) (γ : Path o ξ) : WKBSeries :=
  WKBSeries.negN (C.bakerAkhiezer W α γ₀ γ)

/-- `dS_{ξ,η}(p) = d_p ln(E(p,ξ)/E(p,η))`, the third-kind differential with residues `+1` at `ξ`,
`-1` at `η` and the prime form's (vanishing) `A`-periods, as a function of `z(p)`. On
`F.toSpectralCurveChart`, `F : S.FundamentalChart κ`, it is, by `deriv_logDeriv_primeForm`,
`∫_η^ξ B_κ(p, q)` in `z`: the `z`-reading of the printed modified third-type differential
(3-31), (3-34) for the chart's `κ`, `modifiedThirdKindDifferential B du κ γ`
(`TopologicalRecursion.BergmanKernel`); read on the page, (3-32), p. 16: its integrals over the
modified cycles `𝒜_i` of `κ` vanish. The factors by which the chart's prime form differs from the
formula printed in (3-30)
do not show here: in `E(p, ξ)/E(p, η)` they cancel up to a factor constant in `p` (not
proved in this library).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.2, Eq. (9-8).
Catalogue: qt-con-rank-one-perturbation-of-a-spectral-curve-e-r-xi-eta. -/
def thirdKindDifferential (C : SpectralCurveChart) (ξ η p : ℂ) : ℂ :=
  deriv (C.primeForm · ξ) p / C.primeForm p ξ - deriv (C.primeForm · η) p / C.primeForm p η

/-- The rank-one perturbation `E + r[ξ,-η] = (x, y + r dS_{ξ,η}/dx)`: `y dx ↦ y dx + r dS_{ξ,η}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.2, Eq. (9-8).
Catalogue: qt-con-rank-one-perturbation-of-a-spectral-curve-e-r-xi-eta. -/
def rankOnePerturbation (C : SpectralCurveChart) (r : ℂ) (ξ η : C.domain) :
    SpectralCurveChart :=
  { C with
    ydx := fun p => C.ydx p + r * C.thirdKindDifferential ξ η p
    meromorphicOn_ydx := fun z hz => by
      have := C.meromorphicOn_ydx z hz
      have := ((C.analyticOnNhd_primeForm ξ ξ.2) z hz).meromorphicAt
      have := ((C.analyticOnNhd_primeForm ξ ξ.2).deriv z hz).meromorphicAt
      have := ((C.analyticOnNhd_primeForm η η.2) z hz).meromorphicAt
      have := ((C.analyticOnNhd_primeForm η η.2).deriv z hz).meromorphicAt
      unfold thirdKindDifferential
      fun_prop }

end SpectralCurveChart

end TopologicalRecursion
