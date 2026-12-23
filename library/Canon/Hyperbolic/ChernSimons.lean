/-
The Chern–Simons invariant of an oriented hyperbolic 3-manifold of finite volume.
-/
import Canon.Hyperbolic.Cusp
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The Chern–Simons invariant of a hyperbolic 3-manifold

Let `M = H³/Γ` be an oriented hyperbolic 3-manifold of finite volume.  A map `g : H³ → SL(2, ℂ)`
that is equivariant up to sign, `g (γ p) = ± γ g (p)`, trivialises the flat bundle of the holonomy,
and `g⁻¹ dg` descends to `M`.  Near a cusp `g` is asked to take its values in one coset of the
upper triangular group, so that the form `tr ((g⁻¹ dg)³)` vanishes there.  Then
`-1/6 ∫_M tr ((g⁻¹ dg)³) = i (Vol M + i CS M)`, so `CS M` is minus the real part of the integral.
It does not depend on the choices modulo `π²`, and in this normalisation it is `2π²` times the
invariant of Chern and Simons of the hyperbolic metric.  The definition asks for the same class
for all choices; the tests show that a group with cusp coordinates gives one class for all gauges
and fundamental domains, and compute it for the Whitehead link.

## Main definitions

* `Hyperbolic.CompleteStructure.IsPositive S o`: the projection `H³ → M` preserves orientation.
* `Hyperbolic.CompleteStructure.IsGauge S g`: `g` trivialises the bundle of the holonomy, triangular
  at the cusps.
* `Hyperbolic.chernSimonsIntegral g F`: the integral of `-1/6 tr ((g⁻¹ dg)³)` over `F`.
* `Hyperbolic.chernSimonsClass g F`: minus the real part of that integral, modulo `π²`.
* `Hyperbolic.IsChernSimonsInvariant o c`: the real number `c` is the Chern–Simons invariant of
  the oriented manifold `(M, o)` modulo `π²`.
-/

open scoped Manifold ContDiff MatrixGroups Real
open MeasureTheory

noncomputable section

namespace Hyperbolic

/-- A map of `H³` to `SL(2, ℂ)` read as a matrix-valued function of the coordinates `(z, t)`, zero
outside the half-space. -/
def gaugeEntries (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : Fin 2 → Fin 2 → ℂ :=
  if h : 0 < x.2 then fun i j => g (UpperHalfSpace.mk x.1 x.2 h) i j else 0

/-- The coefficient of `dx dy dt` of the 3-form `-1/6 tr (A ∧ A ∧ A)`, `A = g⁻¹ dg`, in the
coordinates `(x + iy, t)`: it is `-1/2 tr (A_x [A_y, A_t])`. -/
def chernSimonsDensity (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℂ :=
  let A : ℂ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun v =>
    (Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v);
  -(1 / 2) * (A (1, 0) * (A (Complex.I, 0) * A (0, 1) - A (0, 1) * A (Complex.I, 0))).trace

/-- The integral of the 3-form `-1/6 tr ((g⁻¹ dg)³)` over a region `F` of `H³`, oriented by the
coordinates `(x, y, t)`. -/
def chernSimonsIntegral (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace) : ℂ :=
  ∫ x in (fun p : UpperHalfSpace => (p.z, p.t)) '' F, chernSimonsDensity g x

/-- Minus the real part of the integral of `-1/6 tr ((g⁻¹ dg)³)` over `F`, as a class modulo
`π²`. -/
def chernSimonsClass (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace) : AddCircle (π ^ 2) :=
  ((-(chernSimonsIntegral g F).re : ℝ) : AddCircle (π ^ 2))

namespace CompleteStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The hyperbolic structure `S` is positive on the oriented manifold `(M, o)`: the projection
`H³ → M` has invertible differential and carries the orientation of the coordinates `(x, y, t)` to
`o`.  The projection is read in the coordinates `(x, y, log t)`, which have the same orientation. -/
def IsPositive (S : CompleteStructure M) (o : Manifold.Orientation I M) : Prop :=
  (Manifold.Orientation.euclidean 3).Preserves o fun x =>
    S.proj (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))

/-- The map `g : H³ → SL(2, ℂ)` is a gauge of the hyperbolic structure `S`: it is smooth, it is
equivariant up to sign for the group of `S`, and outside the translates of some compact set every
point has a horoball around it on which `g` takes its values in one coset `h B` of the group `B`
of upper triangular matrices.  The last condition is empty when the manifold is compact. -/
def IsGauge {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (g : UpperHalfSpace → SL(2, ℂ)) : Prop :=
  ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2} ∧
    (∀ γ ∈ S.Γ, ∀ p, moebius (g (γ p)) = γ * moebius (g p)) ∧
    ∃ K, IsCompact K ∧ ∀ p, (∀ γ ∈ S.Γ, γ p ∉ K) →
      ∃ h : SL(2, ℂ), p ∈ horoball h ∧
        ∀ q ∈ horoball h, ((h⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0

end CompleteStructure

/-- The real number `c` is a value of the Chern–Simons invariant of the oriented hyperbolic
3-manifold `(M, o)` of finite volume, which is a class modulo `π²`: for every positive complete
hyperbolic structure of finite volume on `M`, every gauge `g` and every fundamental domain `F`,
`c` is congruent modulo `π²` to minus the real part of `-1/6 ∫_F tr ((g⁻¹ dg)³)`, and there are
such a structure, gauge and domain.

In this normalisation `Vol M + i c` is the complex volume, and `c / 2π²` is modulo `1/2` the
invariant of Chern and Simons of the hyperbolic metric.

See more: chen-yang-volume-conjectures-rt-tv p.3
See more: gukov-a-polynomial p.9
Convention: `CS = 2π² cs` mod `π²`, from the holonomy: `i (Vol + i CS) = -1/6 ∫ tr ((g⁻¹ dg)³)`, `g` upper triangular near the cusps, in place of a frame of the Levi-Civita connection; `H³` oriented by `(x, y, t)`; no value when `M` has no complete hyperbolic structure of finite volume. -/
def IsChernSimonsInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (c : ℝ) : Prop :=
  (∃ (S : CompleteStructure M) (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace),
      S.IsPositive o ∧ S.volume ≠ ⊤ ∧ S.IsGauge g ∧ IsFundamentalDomain S.Γ F) ∧
    ∀ (S : CompleteStructure M) (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace),
      S.IsPositive o → S.volume ≠ ⊤ → S.IsGauge g → IsFundamentalDomain S.Γ F →
      (c : AddCircle (π ^ 2)) = chernSimonsClass g F

end Hyperbolic
