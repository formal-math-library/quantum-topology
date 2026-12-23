import Canon.Geometry.Manifold.ChernSimons.Functional
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Complex
open scoped Manifold ContDiff Real

noncomputable section
attribute [local instance] LieRing.ofAssociativeRing Matrix.normedAddCommGroup Matrix.normedSpace

/-- The co-adjoint orbit through `P` of a matrix group `G ≤ GL n R`: the conjugation class
`{g⁻¹ P g | g ∈ G}` (the source takes `P` diagonal, `T = g⁻¹ P g`).
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.11)-(2.13).
Catalogue: qt-def-co-adjoint-orbit. -/
def Matrix.coadjointOrbit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (GL n R)) (P : Matrix n n R) : Set (Matrix n n R) :=
  range fun g : G ↦ (((g⁻¹ : G) : GL n R) : Matrix n n R) * P * ((g : GL n R) : Matrix n n R)

namespace ChernSimons
variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

/-- The integral `∫ e^{2π√-1 k CS(A)} DA` for a given measure `DA` on the gauge fields `A` of the
trivial bundle over a closed oriented 3-manifold `M` (compact; the model `𝓡 3` has no boundary),
`2π k CS(A)` being the Chern–Simons action `chernSimonsAction` of the real field `A` at level `k`
and `s = 0`.

This is **not Witten's invariant**, which no definition can give: his integral is a formal one over
gauge classes of connections, for which no measure is known. Here `DA` is any measure on all fields,
smooth or not, and no gauge classes are formed; the Lie algebra need not be that of a compact
semi-simple group. The value depends on `DA`, and is `0` where the integral does not converge.
See more: ohtsuki-problems-invariants, §7.1, unnumbered, equation (36) (p. 471).
See more: dijkgraaf-witten-topological-gauge-theories, §1, eq. (1.2).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.4).
See more: le-murakami-ohtsuki, p. 2, prose.
See more: freed-remarks-chern-simons, §2, unnumbered (equation 2.2).
Catalogue: qt-def-witten-s-quantum-invariant-chern-simons-partition-function. -/
def wittenPartitionFunction [CompactSpace M]
    [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))) (k : ℕ+) : ℂ :=
  ∫ A, exp (I * chernSimonsAction tr V (k : ℕ) 0 ⟨A, 0⟩) ∂DA

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The geometric (Kirillov–Kostant–Souriau) action `S_I(g) = Tr ∫ P dg g⁻¹` of a `G`-valued
field `g` along the time interval `[t₀, t₁]`, parametrising the orbit of `P` by `T = g⁻¹ P g`.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.15).
Catalogue: qt-def-geometric-action-kirillov-kostant-souriau-action. -/
def geometricAction (P : Matrix n n ℂ) (g : ℝ → G) (t₀ t₁ : ℝ) : ℂ :=
  ∫ t in t₀..t₁, (P * deriv (fun s ↦ ((g s : GL n ℂ) : Matrix n n ℂ)) t *
    (((g t)⁻¹ : G) : GL n ℂ)).trace

/-- A vertical Wilson line in `S × ℝ` (time second): its contour is parallel to the time axis,
`t ↦ (z, t)`, and it carries the orbit point `P` of its representation `I`: a diagonal matrix, the
highest weight of `I` in the fundamental representation being `w_I = P - ρ` (2.13)-(2.14).
Not imposed: that `P - ρ` be integral and dominant, so `P` need not come from a representation.
See more: alekseev-grosse-schomerus-i, §2.2, prose.
Catalogue: qt-def-vertical-wilson-line-and-marked-point. -/
structure VerticalWilsonLine (S : Type*) (n : Type*) [Fintype n] where
  /-- The contour `Γ`. -/
  contour : ℝ → S × ℝ
  vertical (t : ℝ) : contour t = ((contour 0).1, t)
  /-- The orbit point `P` of the representation `I` of the line. -/
  weight : Matrix n n ℂ
  /-- `P` is diagonal. -/
  weight_isDiag : weight.IsDiag

/-- The marked point `z ∈ S` where a vertical Wilson line crosses the zero-time surface.
See more: alekseev-grosse-schomerus-i, §2.2, prose.
Catalogue: qt-def-vertical-wilson-line-and-marked-point. -/
def VerticalWilsonLine.markedPoint {S : Type*} (W : VerticalWilsonLine S n) : S := (W.contour 0).1

/-- The exponent `S_I(g) + ∫ A₀^a T^a dt`, `T = g⁻¹ P g`, of a vertical Wilson line on `[t₀, t₁]`
for the time component `a₀` of the gauge field along the line.
The components are those in a basis with `Tr(t_a t_b) = -δ_ab`, as for compact groups, so that
`A₀^a T^a = -Tr(A₀ T)`. With this sign the exponent is invariant under the gauge transformations
`A₀ ↦ h⁻¹ A₀ h + h⁻¹ dh/dt`, `g ↦ g h`, which the source requires of observables. Equation (2.19)
writes the coupling as `Tr(A₀ T)`; with that sign the exponent is not invariant.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.16).
Catalogue: qt-def-vertical-wilson-line-observable-as-a-functional-integral. -/
def lineAction (P : Matrix n n ℂ) (a₀ : ℝ → Matrix n n ℂ) (g : ℝ → G) (t₀ t₁ : ℝ) : ℂ :=
  geometricAction P g t₀ t₁ - ∫ t in t₀..t₁,
    (a₀ t * ((((g t)⁻¹ : G) : GL n ℂ) * P * ((g t : GL n ℂ) : Matrix n n ℂ))).trace

/-- The vertical Wilson line observable `W_I = ∫ e^{i(S_I(g) + ∫ A₀^a T^a dt)} Dg`.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.16).
Catalogue: qt-def-vertical-wilson-line-observable-as-a-functional-integral. -/
def wilsonObservable [MeasurableSpace (ℝ → G)] (Dg : Measure (ℝ → G)) (P : Matrix n n ℂ)
    (a₀ : ℝ → Matrix n n ℂ) (t₀ t₁ : ℝ) : ℂ :=
  ∫ g, exp (I * lineAction P a₀ g t₀ t₁) ∂Dg

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (σ : HQFT.ManifoldOrientation (𝓡 2) S)

/-- The loop `Γ` of radius `r` around `z`, positively oriented for `σ`, in the chart at `z`.

Regime: AGS take a small loop around `z` (§2.2). This is the case `0 < r` with the closed disc
of radius `r` about `z` inside the chart at `z`. The function is typed for every real `r`. For
other `r` the curve is not a loop surrounding `z`: for `r = 0` it is constant, for `r < 0` it is
the circle of radius `|r|` run from the opposite point, and for a large `r` it leaves the chart.
See more: alekseev-grosse-schomerus-i, §2.2, prose before eq. (2.23).
Catalogue: qt-def-monodromy-holonomy-around-a-loop. -/
def loopAround (z : S) (r t : ℝ) : S :=
  (extChartAt (𝓡 2) z).symm (extChartAt (𝓡 2) z z + r • (Real.cos (2 * π * t) •
    EuclideanSpace.single 0 1 + (((σ.sign z : ℤ) : ℝ) * Real.sin (2 * π * t)) •
      EuclideanSpace.single 1 1))

/-- The monodromy `M = U(1)` of the matrix connection `A` along `loopAround σ z r`: `U(0) = 1`,
`U' = U · A(Γ')` (later times to the right, as `wilsonLine`).

Regime: AGS take the monodromy along a small loop around the marked point `z` (§2.2). That is
the case `0 < r` with the closed disc of radius `r` inside the chart at `z`. The definition is
typed for every real `r`, and outside that case it is not the monodromy of the source.
Gauge covariance of the holonomy does not need the curve to surround `z` and holds for every
`r` with the closed disc of radius `|r|` in the chart.
See more: alekseev-grosse-schomerus-i, §2.2, prose before eq. (2.23).
Catalogue: qt-def-monodromy-holonomy-around-a-loop. -/
def monodromy (A : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ) (z : S) (r : ℝ) :
    Matrix n n ℂ :=
  Classical.epsilon (fun U : ℝ → Matrix n n ℂ ↦ U 0 = 1 ∧ ∀ t, HasDerivAt U
    (U t * A (loopAround σ z r t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loopAround σ z r) t (1 : ℝ))) t) 1

/-- The modified flatness constraint `F + (2π/k) Σ_i T_i δ(z - z_i) = 0` as currents: for every
test function `f` supported in a chart, `∫ ± (f (A₁A₂ - A₂A₁) - (∂₁f A₂ - ∂₂f A₁)) + (2π/k)
Σ_i f(z_i) T_i = 0` (integrand integrable), the sign at each point that of the chart for `σ`
there (`σ.sign` times the sign of the transition determinant), so a chart with disconnected
source may be oriented differently by `σ` on different components.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.20)-(2.21).
Catalogue: qt-def-modified-flatness-constraint-with-marked-points. -/
def IsModifiedFlat (k : ℕ+) (A : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ) {m : ℕ}
    (z : Fin m → S) (T : Fin m → Matrix n n ℂ) : Prop :=
  ∀ (x : S) (f : S → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
    tsupport f ⊆ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source →
    let φ := extChartAt (𝓡 2) x
    let a : EuclideanSpace ℝ (Fin 2) → Fin 2 → Matrix n n ℂ := fun y i ↦ A (φ.symm y)
      (tangentCoordChange (𝓡 2) x (φ.symm y) (φ.symm y) (EuclideanSpace.single i 1))
    let d : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y i ↦
      fderiv ℝ (f ∘ φ.symm) y (EuclideanSpace.single i 1)
    let F : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ := fun y ↦ f (φ.symm y) •
      (a y 0 * a y 1 - a y 1 * a y 0) - (d y 0 • a y 1 - d y 1 • a y 0)
    let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ((σ.sign (φ.symm y) : ℤ) : ℝ) *
      (SignType.sign (tangentCoordChange (𝓡 2) x (φ.symm y) (φ.symm y)).toLinearMap.det : ℝ)
    (∀ i j, IntegrableOn (fun y ↦ F y i j) φ.target) ∧
      (∫ y in φ.target, s y • F y) + (2 * π / (k : ℕ)) • ∑ i, f (z i) • T i = 0

/-- Auxiliary: a point of `ℑ(I_1, …, I_n)` with the algebra `L` of the connection a free argument:
an `L`-valued connection on `S`, smooth off the marked points `z_i`, with orbit coordinates
`T_i ∈ O(P_i)`, satisfying the modified flatness constraint.
See more: alekseev-grosse-schomerus-i, §2.2, prose following eq. (2.22) (auxiliary; the printed
notion is `MarkedConnectionOf`, `L` the Lie algebra of `G`).
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
@[ext]
structure MarkedConnection (G : Subgroup (GL n ℂ)) (L : Submodule ℝ (Matrix n n ℂ)) (k : ℕ+)
    {m : ℕ} (z : Fin m ↪ S) (P : Fin m → Matrix n n ℂ) where
  /-- The connection `A`. -/
  conn : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ
  mem (x : S) (v : TangentSpace (𝓡 2) x) : conn x v ∈ L
  contMDiffOn (i j : n) : ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℂ) ∞
    (fun v : TangentBundle (𝓡 2) S ↦ conn v.1 v.2 i j) {v | v.1 ∉ range z}
  /-- The orbit coordinates `T_i`. -/
  orbitPt : Fin m → Matrix n n ℂ
  mem_orbit (i : Fin m) : orbitPt i ∈ Matrix.coadjointOrbit G (P i)
  flat : IsModifiedFlat σ k conn z orbitPt

/-- The Lie algebra of `G ≤ GL n ℂ`, read off its one-parameter subgroups: the real span of the
`X` with `exp (t X) ∈ G` for every real `t`. The span is ours: closing that set under `+` by
itself needs the Lie–Trotter formula and a closed `G`.
See more: alekseev-grosse-schomerus-i, §2.2, prose following eq. (2.22).
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
def lieAlgOf (G : Subgroup (GL n ℂ)) : Submodule ℝ (Matrix n n ℂ) :=
  Submodule.span ℝ {X | ∀ t : ℝ, ∃ g ∈ G, ((g : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • X)}

/-- A point of `ℑ(I_1, …, I_n)` for the matrix group `G`: a connection on `S` with values in the
Lie algebra `lieAlgOf G` of `G`, smooth off the marked points `z_i`, with orbit coordinates
`T_i ∈ O(P_i)`, satisfying the modified flatness constraint; the orbit points `P_i` lie in
`lieAlgOf G`. `P_i` stands in for the representation `I_i` (`w_{I_i} = P_i - ρ`).
For unitary `G` (e.g. `SU(n)`) `lieAlgOf G` is skew-Hermitian, so a nonzero real diagonal `P_i`
is excluded; the source prints no Hermitian convention. The regularity
(smooth off the `z_i`, the constraint taken weakly) is this library's choice. This is the
subspace `ℑ`, not its quotient `M_{g,n}` by gauge transformations; for moduli spaces of flat
connections with holonomies in given conjugacy classes see `FlatConnection.boundaryGaugeModuli`.
Convention: `lieAlgOf` uses `exp (t X)` (no `√-1`), so for unitary `G` (e.g. `SU(n)`)
`lieAlgOf G` is skew-Hermitian and `P_i` is `√-1` times the source's real diagonal `P`; the
source prints no convention.
See more: alekseev-grosse-schomerus-i, §2.2, prose following eq. (2.22).
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
abbrev MarkedConnectionOf (G : Subgroup (GL n ℂ)) (k : ℕ+) {m : ℕ} (z : Fin m ↪ S)
    (P : Fin m → Matrix n n ℂ) (_hP : ∀ i, P i ∈ lieAlgOf G) : Type _ :=
  MarkedConnection σ G (lieAlgOf G) k z P

variable (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix n n ℂ) (e : S × ℝ → M)

/-- The matrix `ρ(A(Γ'(t)))`, `Γ = e ∘ W.contour`, the time component `A₀(z, t)` along the line.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.17)-(2.19).
Catalogue: qt-def-chern-simons-correlation-function-wilson-line-correlator. -/
def lineComponent (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))
    (W : VerticalWilsonLine S n) (t : ℝ) : Matrix n n ℂ :=
  ∑ a, A (e (W.contour t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ W.contour) t (1 : ℝ)) a • ρ (tr.basis a)

/-- The total action `S^tot = CS(A) + Σ_i (S_{I_i}(g_i) + ∫ A₀^a(z_i) T_i^a dt)`, with the coupling
`A₀^a T^a = -Tr(A₀ T)` of `lineAction`; (2.19) writes `Tr(A₀ T)`.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.17)-(2.19).
Catalogue: qt-def-chern-simons-correlation-function-wilson-line-correlator. -/
def totalAction (k : ℕ+) {m : ℕ} (W : Fin m → VerticalWilsonLine S n) (t₀ t₁ : ℝ)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (g : Fin m → ℝ → G) : ℂ :=
  chernSimonsAction tr V (k : ℕ) 0 ⟨A, 0⟩ +
    ∑ j, lineAction (W j).weight (lineComponent tr ρ e A (W j)) (g j) t₀ t₁

/-- The correlator `Z_k(I_1, …, I_n) = ∫ DA e^{iCS(A)} W_{I_1} ⋯ W_{I_n}` of vertical Wilson lines.
See more: alekseev-grosse-schomerus-i, §2.2, eq. (2.17)-(2.19).
Catalogue: qt-def-chern-simons-correlation-function-wilson-line-correlator. -/
def correlator [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    [MeasurableSpace (ℝ → G)] (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)))
    (Dg : Measure (ℝ → G)) (k : ℕ+) {m : ℕ} (W : Fin m → VerticalWilsonLine S n) (t₀ t₁ : ℝ) : ℂ :=
  ∫ A, exp (I * chernSimonsAction tr V (k : ℕ) 0 ⟨A, 0⟩) *
    ∏ j, wilsonObservable Dg (W j).weight (lineComponent tr ρ e A (W j)) t₀ t₁ ∂DA

end ChernSimons
