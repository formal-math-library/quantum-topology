/-
The non-perturbative kernels of a spectral curve in exponential variables.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Geometry.Manifold.RiemannSurface.ThetaFunction
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The non-perturbative kernels `ψ^[n|n](p₁, o₁; …; pₙ, oₙ)`

Borot and Eynard correct the partition function `exp (∑ ħ^(2h-2) F_h)` of a spectral curve by a sum
over the lattice of filling fractions.  The kernel is the factor by which the corrected function
changes if `ħ ∑ dS` is added to `v du`, where the form `dS` has simple poles at `o_k` and `p_k`.
The square root of the kernel with two pairs, `p`, `o` and their images under the involution
`(m, ℓ) ↦ (1/m, 1/ℓ)`, is their candidate for the asymptotic series of the coloured Jones
polynomial.

A pair `p_k`, `o_k` is given by a path from `o_k` to `p_k`, with a branch of `v = log ℓ` along it.

The free energies of the curve cancel in the kernel, so `0` is taken for them.  Its theta functions
have the argument `ζ` of p.19 of the source.  With the cycles `A` and `B` interchanged, as p.25
prints `ζ`, they would not come from the sum over the filling fractions
(`TopologicalRecursion.NonperturbativeKernelSanity.not_exists_sum_fillingFractions_interchanged`).

The sign of `ħ` in the series is that of Airy's equation: near a ramification point the kernel has
the first correction of its solutions.  It agrees with knot theory: for the figure-eight knot at
`u = iπ`, with a real ramification point as `o` and the real even characteristic, the first
correction of the square root is numerically `-11 i ħ / (36 √3)`, that of the Kashaev invariant; for
the other sign of `ħ` it is the negative of this.

## Main definitions

* `TopologicalRecursion.thetaArgument`: the argument `ζ` of the theta functions.
* `TopologicalRecursion.partitionFunction`: the partition function of the changed curve.
* `TopologicalRecursion.nonperturbativeKernel`: the leading factor and the series of the kernels.
* `TopologicalRecursion.IsInversion`: the involution of the curve.
* `TopologicalRecursion.IsNonperturbativeRoot`: the square root at a pair and its image.
-/

noncomputable section

open Filter Set
open scoped Manifold ContDiff Real Topology

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x ℓ : X → ℂ} {g : ℕ}

/-- The argument `ζ` at `ħ` of the theta functions, for a one-form with the integrals `a i` over
the cycles `A i` and `b i` over the cycles `B i`.  If the vectors `w_A = a / (2πiħ)` and
`w_B = b / (2πiħ)` are real, it is `frac w_B - τ frac w_A`
(`TopologicalRecursion.thetaArgument_eq_fract_sub_fract`), where `frac` takes the representative
modulo `1` in `[0, 1)`.  In general `w_B - τ w_A = r - τ s` for unique real vectors `r` and `s`, and
it is `frac r - τ frac s` (`TopologicalRecursion.eq_thetaArgument_iff_existsUnique`).  In another
basis of cycles it is multiplied by the factor of the Abel map, up to periods:
`TopologicalRecursion.exists_thetaArgument_changeOfCycles`.

See more: borot-eynard-all-order-asymptotics p.19
Convention: the page takes `frac` of vectors that are real where it uses them, as for `ħ = iπ/k`; for others the value is the representative modulo `ℤ^g + τ ℤ^g` in the same cell; `τ` is to have positive definite imaginary part; for a singular one the value is `frac` of `Re (w_B - τ w_A)`; at `ħ = 0` it is `0`. -/
def thetaArgument (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) (ħ : ℂ) : Fin g → ℂ :=
  let w : Fin g → ℂ := (2 * π * Complex.I * ħ)⁻¹ • (b - τ.mulVec a)
  let s : Fin g → ℝ := -(τ.map Complex.im)⁻¹.mulVec fun i => (w i).im
  let r : Fin g → ℝ := fun i => (w i + τ.mulVec (fun j => (s j : ℂ)) i).re
  (fun i => ((Int.fract (r i) : ℝ) : ℂ)) - τ.mulVec fun i => ((Int.fract (s i) : ℝ) : ℂ)

/-- The one-form `η` along the curve `γ`. -/
def formAlong (η : X → ℂ) (γ : ℝ → X) (t : ℝ) : ℂ :=
  η (γ t) * velocity γ t

/-- The function `v` on `[0, 1]` is a branch of `log ℓ` along the path `γ`. -/
def IsLogBranch (ℓ : X → ℂ) (γ : ℝ → X) (v : ℝ → ℂ) : Prop :=
  ContinuousOn v (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (v t) = ℓ (γ t)

/-- The integral of a form in `n` points, the first over the path `γ 0`, the second over `γ 1`, … -/
def iteratedIntegral : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | n + 1, γ, f => integralAlong
      (fun p => iteratedIntegral n (Fin.tail γ) fun q => f (Fin.cons p q)) (γ 0)

/-- The map `σ` is the involution `(m, ℓ) ↦ (1/m, 1/ℓ)` of the curve with the functions
`x = m ^ 2` and `ℓ`.  There is at most one if the functions separate all but finitely many points:
`FurtherNotions.InversionForms.eq_of_isInversion`.  Then there is one exactly if the inversion takes all
but finitely many points of the curve to points of the curve:
`TopologicalRecursion.existsUnique_isInversion_iff`.

See more: borot-eynard-all-order-asymptotics p.35
Convention: functions have the value `0` at their poles, so that the equations hold at these also. -/
structure IsInversion [RiemannSurface X] (x ℓ : X → ℂ) (σ : X → X) : Prop where
  /-- It is holomorphic. -/
  contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ
  /-- It is an involution. -/
  involutive : Function.Involutive σ
  /-- It inverts `m ^ 2`. -/
  map_x : ∀ p, x (σ p) = (x p)⁻¹
  /-- It inverts `ℓ`. -/
  map_ℓ : ∀ p, ℓ (σ p) = (ℓ p)⁻¹

/-- The branch `-v` along the image of a path. -/
theorem IsLogBranch.neg [RiemannSurface X] {σ : X → X} (hσ : IsInversion x ℓ σ) {γ : ℝ → X}
    {v : ℝ → ℂ} (h : IsLogBranch ℓ γ v) : IsLogBranch ℓ (σ ∘ γ) (-v) :=
  ⟨h.1.neg, fun t ht => by simp [Complex.exp_neg, h.2 t ht, hσ.map_ℓ]⟩

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {A B : Fin g → ℝ → X}

/-- The holomorphic forms `da_j` of the curve, the only ones that are dual to the cycles `A`. Any
forms with this property are these (`FurtherTheory.normalisedForm_eq`). -/
def normalisedForm (S : EynardOrantin.SpectralCurve x ℓ A B) : Fin g → X → ℂ :=
  (FurtherTheory.Marking.exists_isPeriodData S.isMarking : ∃ η τ, IsPeriodData A B η τ).choose

/-- The number `1 / (E(p, o) √(du(p) du(o)))` for the prime form `E` and points `o = γ a` and
`p = γ b` of a path, through its expression
`exp (½ ∫∫ (B - du du' / (u - u') ^ 2)) / (u(p) - u(o))` by integrals of the Bergman kernel `B` and
of `du` over the part of the path from `o` to `p`.

Where `u` takes a value twice on this part, the integrals can diverge, and then the result is not
this number.  On the paths of the conjecture of Borot and Eynard `u` takes no value twice:
`ColoredJones.Determination.integral_du_ne_zero`. -/
def inversePrimeForm (S : EynardOrantin.SpectralCurve x ℓ A B) (γ : ℝ → X) (a b : ℝ) : ℂ :=
  Complex.exp ((∫ s in a..b, ∫ t in a..b,
      (formAlong (fun p => formAlong (S.bergman p) γ t) γ s -
        formAlong S.du γ s * formAlong S.du γ t / (∫ r in t..s, formAlong S.du γ r) ^ 2)) / 2) /
    ∫ t in a..b, formAlong S.du γ t

/-- The factor
`∏_(k < l) E(p_k, p_l) E(o_k, o_l) / (E(p_k, o_l) E(o_k, p_l)) / ∏_k E(p_k, o_k) √(du(p_k) du(o_k))`
made of prime forms.  The first product is that of the `exp ∫∫ B`.  The expression for the second is
taken for the part of each path over `[ε, 1 - ε]`, and `ε` tends to `0`: for the whole path it has
no value if `u` is the same at `o_k` and `p_k`.

Let `E (p, o) = ϑ (a p - a o) / √(dh p dh o)` for an odd theta function `ϑ`, the Abel map `a` and
the form `dh` given by the derivative of `ϑ` at `0`.  Then the formula holds for disjoint paths that
avoid the zeros of `du` and `dh`, if `u` is injective on each of them
(`TopologicalRecursion.primeFactor_eq`).  Where `u` takes a value twice along a path, the integrals
can diverge, and then the factor is not the source's.  It is `0` if `u (γ ε) = u (γ (1 - ε))` for
all small `ε`. -/
def primeFactor (S : EynardOrantin.SpectralCurve x ℓ A B) {N : ℕ} (γ : Fin N → ℝ → X) : ℂ :=
  (∏ k, ∏ l ∈ Finset.Ioi k, Complex.exp
    (iteratedIntegral 2 ![γ k, γ l] fun p => S.bergman (p 0) (p 1))) *
    ∏ k, limUnder (𝓝[>] 0) fun ε => inversePrimeForm S (γ k) ε (1 - ε)

/-- The exponential of the series `∑ X^(2h-2+n) / n! ∫_c ⋯ ∫_c ω^h_n` over all `h` and `n` with
`2h - 2 + n > 0`, for the chain `c = ∑ i, w i • γ i`.  At `X^χ` it is `n = χ + 2 - 2h`.  The forms
are those of `S.form`, whose recursion kernel is minus the one that belongs to `v du`, so that the
variable `X` stands for `-ħ`. -/
def chainSeries (S : EynardOrantin.SpectralCurve x ℓ A B) {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (γ : ι → ℝ → X) : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
      ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
        iteratedIntegral (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h)))

/-- The mean of the series `F (p + μ)`, weighted with the terms of the theta function at `z`, as a
series in `ħ`, where the variable of `F` stands for `-ħ`. -/
def thetaMean (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν z : Fin g → ℂ)
    (F : (Fin g → ℂ) → PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.evalNegHom (PowerSeries.mk fun χ =>
    (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p *
      PowerSeries.coeff χ (F fun i => p i + μ i)) / RiemannSurface.thetaWithCharacteristic τ μ ν z)

/-- The non-perturbative partition function at `ħ` of the spectral curve on which `v du` is changed
by `ħ ∑ dS_(o_k, p_k)`, where the path `γ k` leads from `o_k` to `p_k`; without paths it is that of
the curve itself.  It is a pair: a number `L` and a series `S` in powers of `ħ`, for which it is
`L S`.
The numbers `F h` are the free energies of the curve.  By special geometry the change adds
`∑ ħ^n / n! ∫ ⋯ ∫ ω^h_n`, integrated over all paths, to `F h`, and likewise to its derivatives in
the filling fractions, which are integrals over the cycles `B`.  The second derivatives of `F 0` are
`2πi τ` with the period matrix `τ`.  To the argument `ζ` of the theta functions (`thetaArgument`)
the change adds the integrals `a` of the holomorphic forms `da_j`.  For `v du` special geometry
holds with minus the recursion kernel of `S.form`.  Its forms are `(-1)^n ω^h_n`, and therefore the
series that is made of the forms `ω^h_n` is taken at `-ħ`.

So `L` consists of `exp (ħ⁻² F 0 + F 1 + ħ⁻¹ ∑ ∫ v du)`, of the factor made of prime forms, which
comes from `ω^0_2`, and of `ϑ[μ, ν](ζ + a)`.  For `S` the operator
`exp (∑ ħ^(2h-2+n+d) / (n! d!) ∫ ⋯ ∫ ω^(h,(d))_n (∇ / 2πi)^d)` is applied to the theta function, on
whose term at `p` the gradient `∇ / 2πi` is `p + μ`, and divided by this function. -/
def partitionFunction (S : EynardOrantin.SpectralCurve x ℓ A B) (vA vB : Fin g → ℝ → ℂ)
    (μ ν : Fin g → ℂ) (F : ℕ → ℂ) (ħ : ℂ) {N : ℕ} (γ : Fin N → ℝ → X) (v : Fin N → ℝ → ℂ) :
    ℂ × PowerSeries ℂ :=
  let τ := RiemannSurface.periodMatrix A B (normalisedForm S)
  let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  let z : Fin g → ℂ :=
    thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ +
      fun i => ∑ k, integralAlong (normalisedForm S i) (γ k)
  (Complex.exp (F 0 / ħ ^ 2 + F 1 + (∑ k, action (γ k) (v k)) / ħ) * primeFactor S γ *
      RiemannSurface.thetaWithCharacteristic τ μ ν z,
    (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 ∨ Odd χ then 0 else F (χ / 2 + 1)) *
      thetaMean τ μ ν z fun p => chainSeries S (Sum.elim (fun _ => 1) p) (Sum.elim γ B))

/-- The kernel `ψ^[n|n](p₁, o₁; …; pₙ, oₙ)` at `ħ` of the spectral curve of `u = log m` and
`v = log ℓ` with a symplectic basis of cycles `A`, `B`: the partition function of the curve on which
`v du` is changed by `ħ ∑ dS_(o_k, p_k)`, divided by that of the curve itself.  The quotient is the
same for all free energies, so that they can be taken to be `0`
(`FurtherTheory.nonperturbativeKernel_eq_partitionFunction`).  It is `L S` for a number `L` and a
series `S` in powers of `ħ` with constant term `1`.  The path `γ k` leads from `o_k` to `p_k`, and
`v k`, `vA i`, `vB i` are branches of `log ℓ` along the paths and the cycles.

Where the theta functions do not vanish, `L S` is the explicit formula with prime forms and
operators on theta functions (`TopologicalRecursion.nonperturbativeKernel_eq_explicit`).  On generic
paths the prime forms are those of odd theta functions (`TopologicalRecursion.primeFactor_eq`).

Convention: the series of the forms is taken at `-ħ`, as special geometry, p.22, needs minus the kernel of p.20 for `v du`; terms with `d = 0` occur, as the quotient on p.30 gives them; `ζ` as on p.19 (p.25 interchanges `A` and `B`); defaults at `ħ = 0`, at zeros of `ϑ` and where something diverges. In full: a default without meaning at `ħ = 0`, at zeros of `ϑ` and where integrals, sums or limits diverge; `ζ` as on p.19, whose spinor is the leading factor of the kernel by p.26 (p.25 interchanges `A` and `B`, which fits neither this spinor nor the sum over the filling fractions); terms with `d = 0` from the quotient on p.30, free energies from special geometry, p.22, which for `v du` needs minus the recursion kernel of p.20, so that the series of the forms with this kernel is taken at `-ħ`, prime forms from p.18, with the sign of `E` there, as limits over the inner part of a path, on which their sign depends; `x / 0` and diverging integrals are `0`.

The argument `ζ` comes from the sum over filling fractions
(`TopologicalRecursion.exists_sum_fillingFractions_eq`), the sign of `ħ` in the series from Airy's
equation (`TopologicalRecursion.exists_tendsto_coeff_one_kernel`).

See more: borot-eynard-all-order-asymptotics p.27
See more: borot-eynard-all-order-asymptotics p.18
See more: borot-eynard-all-order-asymptotics p.30 -/
def nonperturbativeKernel (S : EynardOrantin.SpectralCurve x ℓ A B) {vA vB : Fin g → ℝ → ℂ}
    {N : ℕ} {γ : Fin N → ℝ → X} {v : Fin N → ℝ → ℂ}
    (_ : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (_ : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin g → ℂ) (ħ : ℂ) : ℂ × PowerSeries ℂ :=
  partitionFunction S vA vB μ ν 0 ħ γ v * (partitionFunction S vA vB μ ν 0 ħ ![] ![])⁻¹

/-- `J^np(p) = r T`, the square root of `ψ^[2|2](p, o; σ p, σ o) = L K`, that Borot and Eynard
compare with the coloured Jones polynomials: `r² = L`, `r ≠ 0`, and `T` is the series with
`T² = K` and constant term `1`.  The path `γ` leads from `o` to `p`, its image under the
involution `σ` from `σ o` to `σ p`, and `v`, `-v`, `vA i`, `vB i` are branches of `log ℓ` along
both and along the cycles.  So `r T` is `exp (∑_(χ ≥ -1) j_χ ħ^χ)` with the leading exponent
`j_(-1) = ∫_o^p v du`: `TopologicalRecursion.isNonperturbativeRoot_iff_exp`.

See more: borot-eynard-all-order-asymptotics p.35
Convention: the branch of the square root of the number is not fixed, as on the page; that of the series is the one with constant term 1; there is none where the number of the kernel is zero; `u` and `v` change sign under `σ`, so that both paths have the same integral of `v du`, as on the page. -/
def IsNonperturbativeRoot (S : EynardOrantin.SpectralCurve x ℓ A B) {σ : X → X}
    (hσ : IsInversion x ℓ σ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ) (γ : ℝ → X) (v : ℝ → ℂ)
    (ħ r : ℂ) (T : PowerSeries ℂ) : Prop :=
  ∃ (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v),
    let K := nonperturbativeKernel S (γ := ![γ, σ ∘ γ]) (v := ![v, -v]) h
      (Fin.forall_fin_two.2 ⟨hv, hv.neg hσ⟩) μ ν ħ
    r ≠ 0 ∧ r ^ 2 = K.1 ∧ T ^ 2 = K.2 ∧ PowerSeries.constantCoeff T = 1

end TopologicalRecursion

end
