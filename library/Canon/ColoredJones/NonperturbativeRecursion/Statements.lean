/-
Topological recursion and the asymptotics of quantum knot invariants: the statement.
-/
import Canon.Analysis.Complex.TopologicalRecursion.ContinuedFactor
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Canon.ColoredJones.AnalyticVolume
import Canon.ColoredJones.NonperturbativeRecursion
import Canon.ColoredJones.OfLink
import Canon.FurtherTheory.RamifiedRoot
import Canon.Homfly.TorusKnotCurve
import Canon.Homfly.TorusKnotExpansion
import Canon.Hyperbolic.ConeVolume
import Canon.Knot.GeometricCurve
import Canon.Knot.Hyperbolic
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The conjecture of Borot and Eynard

The coloured Jones polynomials of a hyperbolic knot are predicted from topological recursion on
its A-polynomial curve, and the coloured HOMFLY-PT invariants of a torus knot from the recursion
on the curve of Brini, Eynard and Mariño.
-/

noncomputable section

namespace ColoredJones

open Filter LaurentPolynomial TopologicalRecursion Homfly.TorusKnot FurtherNotions.TopologicalRecursion
open scoped Topology Manifold ContDiff Real

/-- The conjecture of Borot and Eynard.

Part (a) with the formula of p.27 for the series `J^np` written out is
`ColoredJones.asymptotics_eq_topologicalRecursion.iff_explicitKernel`: an exponential, prime forms,
and theta functions to which differential operators are applied.  These are made of the forms
`ω^h_n` of pp.20-21, `S.form`, with the kernel as printed, which has the factor `-1/2`.  The forms
are taken at `-ħ`: the formula comes from special geometry, p.22, which needs the other sign of the
kernel, see `EynardOrantin.SpectralCurve.hasDerivAt_form_zero_two` for `ω^0_2`.  Numerically this is
also the sign for which the figure-eight knot agrees with its Kashaev invariant.

Part (a).  For a hyperbolic knot `K` there is the smooth model `X` of the geometric component of
its A-polynomial in the variables `m ^ 2` and `ℓ` (that `Knot.IsGeometricCurve` says this is
`Knot.isGeometricCurve_iff`), with the point `c` of the complete structure and the involution `σ`
over `(m, ℓ) ↦ (1/m, 1/ℓ)`.  Suppose that the zeros of `d(m ^ 2) / m ^ 2`, the
ramification points of `u = log m`, are simple, and that `v = log ℓ` is regular there and `dv` is
not zero, that is, neither `ℓ` has a zero or pole at them nor `dℓ` a zero.  The recursion needs
this: it divides by `dv` there.  Then `X` has symplectic bases of cycles.  For each of them there
are homologous cycles `A`, `B`, which avoid these points and the zeros and poles of `m` and `ℓ`, the
spectral curve `S` of `u` and `v` with these cycles, branches of `v` along them, vectors `μ`, `ν`, a
determination near `c` and a ramification point `o` such that the following holds for `u ≠ iπ` near
`iπ`, `P u` being the point of the determination with `log m = u`, along each path from `o` to
`P u`.  (For `u = iπ` the points `P u = c` and `σ (P u)` agree, and the kernel has no value.)
Homologous cycles are those with the same normalised forms `η` and the same Riemann matrix `τ`.

* The integrals of `v du` over the cycles, on which the arguments of the theta functions depend, are
  multiples of `2π²/k` for a positive integer `k`.  As `v` is many-valued, they depend on the cycles
  and not only on their classes.
* The integral of `v du`, which is `ħ` times the exponent in the leading term of `J^np`, is
  `(i/2) (Vol_a + i CS_a)` up to a constant.  The function `Vol_a` is at `u = iπ(1 + a)`, `a` real
  and small, the volume of the hyperbolic structure on the complement of `K` with rotation `2πa`
  about `K` less that of the complete one, which selects the geometric branch among the two complex
  conjugate ones.
* For `ħ = u / N` and `q = exp (2ħ)` it is `J_N(K; q) ∼ C_ħ B(u) J^np(P u)` to all orders as
  `N → ∞`, where `J^np` is the square root of `ψ^[2|2](p, o; σ p, σ o)`, made of the forms `ω^h_n`
  that obey the special geometry of p.22, the integrals from `o` and `σ o` being taken as their
  finite parts, `B(u)` does not depend on `ħ` and `C_ħ` does not depend on `u`.  The root is
  continued along the path from `o` to `P u`, which leaves one sign for all `N`
  (`TopologicalRecursion.exists_forall_existsUnique_isContinuedFactor`).

In the last clause `N` avoids the resonances: at `ħ = iπ/M` with an integer `M ≠ N` the number `q`
is the root of unity `exp (2πi/M)`, and by Murakami's theorem on the figure-eight knot the growth is
lost.  So `N` runs through the sequences along which the distance of `iπ/ħ` from these `M` is at
least a power of `1/N`.  These are all sequences if `u` is not on the imaginary axis or if `iπ/u` is
irrational and no Liouville number, and for `u = iπ a/b` in lowest terms those that avoid the
multiples of `a`, see `FurtherNotions.Resonance`.

The paths are smooth and embedded, in the sheet of the determination except for `o`, and miss their
images under `σ`, which keeps the integrals of the Bergman kernel over both finite.

Part (b).  For the torus knot `T(P, Q)` in framing `P Q`, with `q = exp ħ`, `a = λ = l²`, the
part with `n` traces of `log ∑_R H_R s_R` has only the powers `ħ^(2g-2+n)`, and its coefficient
`F_(g,n)` is `1/n!` times the integrals of `ω_(g,n)` on the curve of Brini, Eynard and Mariño
expanded in `X = ξ^P` at `0`, summed over the `P` branches of the root, with `(0,1)` read off
from `ω_(0,1) = log Y dlog X` and `(0,2)` from the regularised bidifferential.  The curve is the
mirror curve `1 - U - V + λ U V = 0` of the resolved conifold with `U = s`, transformed by the
matrix with the rows `(P, -Q)` and `(c, d)`: its functions are `X = λ^((P-Q)/2) U^P V^(-Q)` and
`Y = U^c V^d`.  Left out are `λ = 1`, where the mirror curve is reducible, and
`(P + Q)² λ = (P - Q)²`, where the two ramification points coincide.  The recursion kernel that
belongs to `ω_(0,1)` is half the integral of the bidifferential from `p̄` to `p`, divided by
`ω_(0,1)(p) - ω_(0,1)(p̄)`, and its forms are `(-1)^n S.form`.  Brini, Eynard and Mariño have `1/V`
and `1/Y` for `V` and `Y`.  With their functions and their kernel, p.13, the same is true without a
sign, by `RefinedNotions.TopologicalRecursion.mirrorCurve_amplitudes`.  This part is a theorem,
`RefinedNotions.TopologicalRecursion.torusKnot_amplitudes`.

In part (a) the statement is equivalent to the one in which `J^np` is written out by the formula of
p.27, for the forms of the recursion of p.21 with the recursion kernel that special geometry needs,
by `RefinedNotions.TopologicalRecursion.asymptotics_eq_topologicalRecursion_iff`.  This kernel is minus
the one that is printed on p.20, with which the law of p.22 would hold with a minus, by
`RefinedNotions.TopologicalRecursion.hasSpecialGeometry_iff`.  The pages define the kernels by
quotients of partition functions and derive the formula from this law, which is done in
`RefinedNotions.TopologicalRecursion.nonperturbativeKernel_snd_eq_quotient`.  The law is proved for the
Bergman kernel, which fixes the recursion kernel, and cited for the other forms.

In `J^np` the sum over points on the paths and on the cycles `B` is, for symmetric forms, the double
sum of p.27, by `RefinedNotions.TopologicalRecursion.formSeries_iteratedFinitePart_eq`.  If a form has
a primitive that is odd at `o`, the finite part of its integral from `o` is the value of that
primitive at the end, by `RefinedNotions.TopologicalRecursion.finitePart_eq_of_odd`.  On the curves of
p.45 these are the primitives with `C_i = 0`, which the examples on pp.47 to 50 take.  Near `o` the
first correction in `J^np` is the one of the Airy function, by
`RefinedNotions.TopologicalRecursion.tendsto_coeff_one_of_isRamifiedRoot`.

Catalogue: qt-thm-w-topological-recursion-on-the-a-polynomial-curve
First proved or stated (we believe): Borot, Eynard (2012), All-order asymptotics of hyperbolic knot invariants from non-perturbative topological recursion of A-polynomials [conjecture]; Brini, Eynard, Mariño (2011), Torus knots and mirror symmetry [torus knots, proposed]; Borot, Eynard, Orantin (2013), Abstract loop equations, topological recursion and applications [torus knots, proved].
See more: borot-eynard-all-order-asymptotics p.35
See more: borot-eynard-all-order-asymptotics p.11
See more: bem-torus-knots-mirror p.10
Convention: u ≠ iπ: p_u = ι p_u there; N avoids the resonances ħ = iπ/M, M ≠ N: growth fails (p.33); cycles in their classes, with quantised ∮ v du, branches, sheet, o chosen; ℓ ≠ 0, ∞ and dℓ ≠ 0 at ramification; (b) kernel ½∫B/Δω_(0,1), minus that of S: ω_(g,n) = (-1)^n S.form; disc. ≠ 0; sum over X = ξ^P. In full: cycles chosen in their classes with quantised periods of v du, as log ℓ is many-valued, off ramification, zeros and poles; branches, sheet, o chosen; ℓ ≠ 0, ∞ at ramification, and dℓ ≠ 0 there, as the recursion divides by dv; (b) discriminant ≠ 0: simple ramification; sum over roots of X = ξ^P; the page gives no recursion kernel for ω_(0,1) = log Y dlog X, and the one that belongs to it has the other sign than that of the forms of S (p.20). -/
theorem asymptotics_eq_topologicalRecursion :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.Link.IsHyperbolic K →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
        (_ : CompactSpace X) (_ : ConnectedSpace X) (mSq ℓ : X → ℂ) (c : X) (σ : X → X)
        (hσ : IsInversion mSq ℓ σ), Knot.IsGeometricCurve K mSq ℓ c ∧
        ((∀ a r, meromorphicOrderAt (logDeriv (mSq ∘ (chartAt ℂ a).symm)) (chartAt ℂ a a) = r →
            0 < r → r = 1 ∧ logDeriv (ℓ ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0) →
          (∃ (g : ℕ) (A B : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A B η τ) ∧
          ∀ (g : ℕ) (A₀ B₀ : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A₀ B₀ η τ →
            ∃ (A B : Fin g → ℝ → X) (S : EynardOrantin.SpectralCurve mSq ℓ A B)
              (hη : IsPeriodData A B η τ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
              (D : Determination mSq ℓ) (o : X) (Vol CS : X → ℝ) (K₀ : ℂ) (C Bu : ℂ → ℂ),
              (∀ i t, ∀ p ∈ ({A i t, B i t} : Set X),
                mSq p * ℓ p ≠ 0 ∧ p ∉ S.ramification) ∧
              (∃ k : ℕ, 0 < k ∧ ∀ i, ∀ w ∈ ({(A i, vA i), (B i, vB i)} : Set ((ℝ → X) × (ℝ → ℂ))),
                ∃ s : ℤ, ∫ t in (0 : ℝ)..1,
                  w.2 t * (deriv (mSq ∘ w.1) t / (2 * mSq (w.1 t))) = 2 * π ^ 2 / k * s) ∧
              2 * π * Complex.I ∈ D.range ∧ D.point (2 * π * Complex.I) = c ∧ o ∈ S.ramification ∧
              D.IsAnalyticVolume K c Vol CS ∧
              (∀ᶠ a : ℝ in 𝓝 0, Vol (D.point (2 * π * Complex.I * (1 + a))) =
                (Hyperbolic.deformedVolume (Sing := K.carrier) a).toReal -
                  (Hyperbolic.deformedVolume (Sing := K.carrier) 0).toReal) ∧
              ∀ᶠ u in 𝓝[≠] (π * Complex.I), ∃ P : Set (ℝ → X),
                (∀ γ, γ ∈ P ↔ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ γ 0 = o ∧ γ 1 = D.point (2 * u) ∧
                  Set.InjOn γ unitInterval ∧ (∀ t ∈ Set.Ioc 0 1, γ t ∈ D.sheet) ∧
                  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, σ (γ s) ≠ γ t) ∧
                P.Nonempty ∧ ∀ γ ∈ P, ∃ v z : ℝ → ℂ, v 1 = D.logL (γ 1) ∧
                  ∫ t in (0 : ℝ)..1, v t * (deriv (mSq ∘ γ) t / (2 * mSq (γ t))) =
                    Complex.I / 2 * (Vol (γ 1) + Complex.I * CS (γ 1)) + K₀ ∧
                  ∃ (E : ℂ) (r : ℕ → ℂ) (J : ℕ → PowerSeries ℂ),
                    (∀ᶠ N : ℕ in atTop, FurtherTheory.IsRamifiedRoot S hη hσ vA vB μ ν γ v z
                      (u / N) (r N) (J N) ∧
                        IsContinuedFactor S η τ σ vA vB μ ν γ v E (u / N) (r N)) ∧
                    ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
                      (∃ k : ℕ, ∀ᶠ i in atTop, ∀ M : ℤ, M ≠ N i →
                        ((N i : ℝ) ^ k)⁻¹ ≤ ‖π * Complex.I / (u / N i) - M‖) →
                      HasAllOrderExpansion
                        (fun i => eval₂ (Int.castRingHom ℂ)
                          (Units.mk0 (Complex.exp (u / N i / 2)) (Complex.exp_ne_zero _))
                          (ofLink K (N i)))
                        (fun i => C (u / N i) * Bu u * r (N i)) (fun i => u / N i)
                        fun i => J (N i))) ∧
    ∀ P Q : ℕ, 0 < P → 0 < Q → P.Coprime Q → ∀ c d : ℤ, (P : ℤ) * d + (Q : ℤ) * c = 1 → ∀ l : ℂˣ,
      (∀ n : ℕ, 0 < n → ∀ (w : Fin n → ℕ+) (e : ℤ),
        (connectedCorrelator (colouredTorusKnot P Q l) w).coeff e ≠ 0 →
          ∃ g : ℕ, e = 2 * (g : ℤ) - 2 + n) ∧
      ((l : ℂ) ^ 2 ≠ 1 →
        ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 ≠ (P - Q) ^ 2 →
        ∃ (V : ℂ → ℂ) (T : Set GenusZeroCurve), (∀ s, V s = (1 - s) / (1 - (l : ℂ) ^ 2 * s)) ∧
          (∀ S, S ∈ T ↔ S.Y = (fun s => s ^ c * V s ^ d) ∧
            S.X = fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))) ∧
          T.Nonempty ∧ (∃ s, IsLocalCoordinate P Q l s) ∧
          ∀ S ∈ T, ∀ s, IsLocalCoordinate P Q l s →
            (∃ a : ℕ → ℂ,
              (∀ᶠ z in 𝓝[≠] 0, HasSum (fun k => a k * z ^ k) (S.dy (s z) * deriv s z - c / z)) ∧
              ∀ w : ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) ![w]).coeff (-1) / (w : ℂ) =
                a (P * w - 1) / (w : ℂ) ^ 2) ∧
            (∃ b : (Fin 2 → ℕ) → ℂ,
              (∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 → HasSum (fun e => b e * ∏ i, ξ i ^ e i)
                (S.form 0 2 (fun i => s (ξ i)) * ∏ i, deriv s (ξ i) - 1 / (ξ 0 - ξ 1) ^ 2)) ∧
              ∀ w : Fin 2 → ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) w).coeff 0 =
                b (fun i => P * w i - 1)) ∧
            ∀ g n : ℕ, 0 < n → 2 < 2 * g + n → ∀ᶠ ξ in 𝓝 (0 : Fin n → ℂ), HasSum
              (fun w : Fin n → ℕ+ => (n.factorial : ℂ)⁻¹ *
                ((connectedCorrelator (colouredTorusKnot P Q l) w).coeff (2 * (g : ℤ) - 2 + n) /
                  ∏ i, (w i : ℂ)) * ∏ i, ξ i ^ (P * (w i : ℕ)))
              ((n.factorial : ℂ)⁻¹ *
                ∑ ζ ∈ Fintype.piFinset fun _ : Fin n => Polynomial.nthRootsFinset P (1 : ℂ),
                  potential ((-1) ^ n • S.form g n) fun i => s (ζ i * ξ i))) := by
  sorry

end ColoredJones

end
