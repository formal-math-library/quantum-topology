/-
The perturbative expansion of the SL(2, ℂ) Chern–Simons partition function on a knot complement.
-/
import Mathlib.Data.NNReal.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Canon.Geometry.Manifold.ChernSimons.SaddlePoint

/-!
# The perturbative expansion for `SL(2, ℂ)` on a knot complement

Let `K` be a knot in `S³`, `M = S³ ∖ K` and `T` a tube of `K`.  As `k, σ → ∞` the partition
function of `SL(2, ℂ)` Chern–Simons theory on `M`, with the eigenvalue `e^u` of the meridian
holonomy held fixed, is expected to have the expansion
`∑_α √(T α) e^{i I(α)} (1 + ∑_{m,n ≥ 1} b_{m,n}(α) / (k^m σ^n))` over the flat connections `α`.

## Main definitions

* `ChernSimons.PerturbativeExpansion T u`: the data of the expansion.
* `ChernSimons.PerturbativeExpansion.Saddle T u`: the gauge classes of flat connections over
  which it sums.
* `ChernSimons.PerturbativeExpansion.action`: the action
  `I = ((k + σ) S + (k - σ) conj S) / 8π`.
* `ChernSimons.PerturbativeExpansion.partialSum`: the sum through given orders.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace ChernSimons

/-- The unit sphere of `ℝ⁴`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The knot complement is locally compact, being open in the sphere. -/
local instance : LocallyCompactSpace K.complement := K.complement.isOpen.locallyCompactSpace

namespace PerturbativeExpansion

/-- The group `SL(2, ℂ)`, as the matrices of determinant one. -/
abbrev sl2Group : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)

/-- The number `e^u` is an eigenvalue of the matrix `g`. -/
def HasEigenvalueExp (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (g - Complex.exp u • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0

/-- The flat `SL(2, ℂ)` connections on the knot complement whose holonomy around the meridian of
`T` has the eigenvalue `e^u`. -/
abbrev FlatConnectionWithHolonomy (T : Knot.Tube K) (u : ℂ) : Type :=
  {A : Gauge.Connection (𝓡 3) K.complement sl2Group //
    A.IsFlat ∧ ∃ g, A.HasHolonomyAlong (SaddlePointExpansion.meridianLoop T) g ∧
      HasEigenvalueExp u g}

/-- The gauge classes of flat `SL(2, ℂ)` connections on the knot complement whose meridian
holonomy has the eigenvalue `e^u`. -/
def Saddle (T : Knot.Tube K) (u : ℂ) : Type :=
  Quot fun A A' : FlatConnectionWithHolonomy T u => Gauge.GaugeEquivalent A.1 A'.1

/-- The class of a flat connection. -/
def Saddle.mk {T : Knot.Tube K} {u : ℂ} (A : FlatConnectionWithHolonomy T u) : Saddle T u :=
  Quot.mk _ A

/-- The one-form `((u/2π) dθ + c dt) diag (1, -1)` at the point `(t, w)` of the punctured tube,
`θ` being the angle of `w`, on the tangent vector `v`. -/
def boundaryForm (u c : ℂ) (w : ℂ) (v : ℝ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (u / (2 * Real.pi) * (v.2 / w).im + c * v.1) • Matrix.diagonal ![(1 : ℂ), -1]

/-- The connection `A` is in the fixed gauge near the knot: on the punctured open solid torus of
`T` it is `((u/2π) dθ + c dt) diag (1, -1)` for a complex number `c`. -/
def IsInBoundaryGauge (T : Knot.Tube K) (u : ℂ)
    (A : Gauge.Connection (𝓡 3) K.complement sl2Group) : Prop :=
  ∃ c : ℂ, ∀ (t : ℝ) (w : ℂ) (hw : w ∈ SaddlePointExpansion.puncturedDisc) (v : ℝ × ℂ),
    A ⟨T 0 (t, w), T.mem_complement 0 t hw.1⟩
        ![mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, w) v] =
      boundaryForm u c w v

/-- The integral `∫_M trace (A ∧ dA + (2/3) A ∧ A ∧ A)` over the knot complement, oriented from
the standard orientation of `S³`. -/
def traceIntegral (A : Gauge.Connection (𝓡 3) K.complement sl2Group) : ℂ :=
  Manifold.integral (𝓡 3) ((Manifold.sphereOrientation 3).restrictOpens K.complement)
    (Gauge.chernSimons.form A)

/-- The action `I = t/8π ∫ trace (A ∧ dA + (2/3) A³) + t̄/8π ∫ trace (Ā ∧ dĀ + (2/3) Ā³)` with
`t = k + σ` and `t̄ = k - σ`, in terms of `S = ∫ trace (A ∧ dA + (2/3) A³)`: for the real form
`SU(2)` the second integral is the complex conjugate of the first. -/
def action (k : ℤ) (σ S : ℂ) : ℂ :=
  ((k + σ) * S + (k - σ) * (starRingEnd ℂ) S) / (8 * Real.pi)

/-- The contribution `√T e^{iI} (1 + ∑_{m,n=1}^N b_{m,n} / (k^m σ^n))` of one flat connection. -/
def term (k : ℤ) (σ : ℂ) (S : ℂ) (T : ℝ) (b : ℕ → ℕ → ℂ) (N : ℕ) : ℂ :=
  (Real.sqrt T : ℂ) * Complex.exp (Complex.I * action k σ S) *
    (1 + ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, b m n / ((k : ℂ) ^ m * σ ^ n))

end PerturbativeExpansion

open PerturbativeExpansion in
/-- The perturbative expansion of the `SL(2, ℂ)` Chern–Simons partition function of the knot
complement `M = S³ ∖ K`, the eigenvalue `e^u` of the meridian holonomy held fixed: for every
gauge class `α` of flat `SL(2, ℂ)` connections on `M` with this boundary condition, the integral
`S α = ∫_M trace (A ∧ dA + (2/3) A ∧ A ∧ A)` of a representative `A` in the fixed gauge near the
knot, which determines the action `I(α)`, the number `T α ≥ 0` in the place of the
Reidemeister–Ray–Singer torsion of `α`, and the perturbative coefficients `b_{m,n}(α)`.  The
torsion and the coefficients are data: neither the analytic torsion of the open manifold nor the
Feynman diagrams are constructed, and the expansion is not asserted to equal the partition
function, which is formal.

See more: gukov-a-polynomial p.30
Convention: torsion and `b` are data, the torsion only nonnegative; meridian eigenvalue `e^u`; the gauge near the knot is read in the given tube; `S` is fixed up to periods by this gauge, and is unconstrained for a class without such a representative. -/
structure PerturbativeExpansion (T : Knot.Tube K) (u : ℂ) where
  /-- The integral `S α` that gives the action. -/
  classicalValue : Saddle T u → ℂ
  /-- The torsion `T α`. -/
  torsion : Saddle T u → NNReal
  /-- The coefficient `b_{m,n}(α)`, read for `m, n ≥ 1`. -/
  coeff : Saddle T u → ℕ → ℕ → ℂ
  /-- The classical value is the integral of a representative in the fixed gauge. -/
  classicalValue_eq : ∀ α, (∃ A, IsInBoundaryGauge T u A.1 ∧ Saddle.mk A = α) →
    ∃ A, IsInBoundaryGauge T u A.1 ∧ Saddle.mk A = α ∧ classicalValue α = traceIntegral A.1

/-- The expansion through the orders `m, n ≤ N` at the couplings `k` and `σ`: the sum over the
gauge classes `α` of `√(T α) e^{i I(α)} (1 + ∑_{m,n=1}^N b_{m,n}(α) / (k^m σ^n))`.

See more: gukov-a-polynomial p.30
Convention: the double series is cut after `N` in each index; `σ` is a complex number, `t = k + σ`; `k` and `σ` are not zero; the sum is the finite sum over the classes, and zero by default when infinitely many summands are nonzero. -/
def PerturbativeExpansion.partialSum {T : Knot.Tube K} {u : ℂ} (E : PerturbativeExpansion T u)
    (k : ℤ) (σ : ℂ) (N : ℕ) : ℂ :=
  ∑ᶠ α, PerturbativeExpansion.term k σ (E.classicalValue α) (E.torsion α) (E.coeff α) N

end ChernSimons
