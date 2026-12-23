/-
The non-perturbative root with its base point at a ramification point.
-/
import Canon.FurtherTheory.FinitePart

/-!
# Base points at ramification points

The series that Borot and Eynard compare with the coloured Jones polynomials is the square root of a
kernel with any base point.  In their examples this is a ramification point, and the integrals from
it are replaced by their finite parts.

## Main definition

* `FurtherTheory.IsRamifiedRoot`: this series.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}

/-- The mean of the series `F`, weighted with the terms of the theta function at `ζ + a`, divided by
that of the series `G`, weighted with those at `ζ`.  It is a series in `ħ`, like that of the kernel,
and the variable of `F` and `G` stands for `-ħ`. -/
def IsRamifiedRoot.thetaQuotient (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν ζ a : Fin g → ℂ)
    (F G : (Fin g → ℂ) → PowerSeries ℂ) : PowerSeries ℂ :=
  thetaMean τ μ ν (ζ + a) F * (thetaMean τ μ ν ζ G)⁻¹

/-- `J^np(p) = r T`, the square root of the kernel `K = ψ^[2|2](p, o; σ p, σ o)`, which is a pair of
a number and a series: `(r, T)² = K`, `r ≠ 0`, and `T` has constant term `1`.

In its examples the source takes `o` at a branchpoint, on the curves `y ^ 2 = P(x)` of p.45 with
`x = m ^ 2`, and integrates with the constants `C_i = 0` (p.47).  There this is the same series:
`TopologicalRecursion.PalindromicCurve.isRamifiedRoot_iff_constants`.  The curve of the figure-eight
knot is one of them: `FurtherTheory.FigureEightCurve.isModel`.  The numbers `r` at two points `p`
have, up to the sign, the quotient that base points near `o` give in the limit:
`TopologicalRecursion.tendsto_div_sq_of_isRamifiedRoot`.  For other curves the source does not say
how integrals from a branchpoint are taken, and finite parts are our choice.  They are the values of
the primitives that are odd at the branchpoint, also without constants:
`TopologicalRecursion.isRamifiedRoot_iff_branchIntegral`.

On the curves of p.45 ordinary integrals give `T` as well, half of those from `q, σ q` to `p, σ p`
for the other point `q` over `m ^ 2`:
`TopologicalRecursion.PalindromicCurve.sq_eq_of_isRamifiedRoot`, and together with the other
conditions on the root `TopologicalRecursion.isRamifiedRoot_iff_halfChain`.  The explicit formula
with theta functions is `TopologicalRecursion.isRamifiedRoot_iff`.

Convention: if o is a branchpoint, integrals from o are finite parts in √(u - u(o)) (0 if none exists), so that all C_i of p.46 vanish, as p.47 asks, and the number is multiplied by √(u - u(o)); the root of the number has either sign; the path is smooth and meets no branchpoint after o. 

The smooth path `γ` leads from the base point `o` to `p` and meets no ramification point after `o`,
its image under the involution `σ` leads from `σ o` to `σ p`; `v`, `-v`, `vA i`, `vB i` are branches
of `log ℓ` along both and along the cycles, and `z` is `√(u - u(o))` along `γ`.

If the base point is no ramification point, `K` is the kernel as it stands.  If it is one, so that
`z` is a coordinate near it, then each integral from `o` or `σ o` is taken as its finite part.  The
integrals of `v du` and of the holomorphic forms converge.  That of the form `ω^0_2` diverges like a
logarithm, so that the number of the kernel with base point `γ s` grows like `1 / z s`, and the
number of `K` is the limit of its product with `z s`.  The series of `K` is that of the kernel with
the finite parts of the integrals of the other forms.

See more: borot-eynard-all-order-asymptotics p.35
See more: borot-eynard-all-order-asymptotics p.38
See more: borot-eynard-all-order-asymptotics p.45
See more: borot-eynard-all-order-asymptotics p.46
See more: borot-eynard-all-order-asymptotics p.47
See more: borot-eynard-all-order-asymptotics p.27 -/
def IsRamifiedRoot (S : EynardOrantin.SpectralCurve x ℓ A B) {η : Fin g → X → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X} (_ : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ)
    (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ) (γ : ℝ → X) (v z : ℝ → ℂ) (ħ r : ℂ)
    (T : PowerSeries ℂ) : Prop :=
  ∃ (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v)
    (K : ℂ × PowerSeries ℂ),
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) ∧
      ContinuousOn z (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
      (γ 0 ∉ S.ramification → K = nonperturbativeKernel S (γ := ![γ, σ ∘ γ]) (v := ![v, -v]) h
        (Fin.forall_fin_two.2 ⟨hv, hv.neg hσ⟩) μ ν ħ) ∧
      (γ 0 ∈ S.ramification →
        Tendsto (fun s => z s * (nonperturbativeKernel S (γ := ![cut s γ, σ ∘ cut s γ])
          (v := ![cut s v, -cut s v]) h (Fin.forall_fin_two.2
            ⟨isLogBranch_cut hv s, (isLogBranch_cut hv s).neg hσ⟩) μ ν ħ).1) (𝓝[>] 0) (𝓝 K.1) ∧
        K.2 = IsRamifiedRoot.thetaQuotient τ μ ν ζ a
          (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B))
          (fun p => chainSeries S p B)) ∧
      r ≠ 0 ∧ (r, T) ^ 2 = K ∧ PowerSeries.constantCoeff T = 1

end FurtherTheory

end
