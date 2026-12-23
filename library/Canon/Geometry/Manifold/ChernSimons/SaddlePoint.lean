/-
The stationary-phase decomposition of the SU(2) Chern–Simons path integral with a Wilson loop
along a knot in the three-sphere.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.UnitaryGroup
import Canon.Gauge.ChernSimons
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.HolonomyRepresentation
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Sphere

/-!
# The saddle-point decomposition on a knot complement

Let `K` be a knot in `S³`, `M = S³ ∖ K` and `T` a tube of `K`.  In the limit `k → ∞` with
`a = N / k` fixed, the `SU(2)` Chern–Simons path integral with the Wilson loop of the
`N`-dimensional representation along `K` is expanded as a sum over the gauge classes of flat
`SU(2)` connections on `M` whose holonomy around the meridian is conjugate to
`diag (e^{iπa}, e^{-iπa})`.  The summand of a class `α` is the formal series
`exp (ik/4π (S α + ∑ₙ (2π/k)^n Sₙ α))`, where `S α` is the classical action
`∫_M trace (A ∧ dA + (2/3) A ∧ A ∧ A)` of a representative `A` in a fixed gauge near the knot.

## Main definitions

* `ChernSimons.SaddlePointExpansion T a`: the data of the decomposition.
* `ChernSimons.SaddlePointExpansion.Saddle T a`: the gauge classes of flat connections over which
  it sums.
* `ChernSimons.SaddlePointExpansion.partialSum`: its sum through a given order.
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

namespace SaddlePointExpansion

/-- The meridian `s ↦ T (0, e^{2πis})` of a tube `T` of the knot, as a loop in the complement. -/
def meridianLoop (T : Knot.Tube K) (s : ℝ) : K.complement :=
  ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
    T.mem_complement 0 0 (Complex.exp_ne_zero _)⟩

/-- The matrix `diag (e^{iπa}, e^{-iπa})`. -/
def meridianPhase (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Real.pi * a * Complex.I), Complex.exp (-(Real.pi * a * Complex.I))]

/-- The holonomy of the connection `A` around the meridian of `T` is conjugate in `SU(2)` to
`diag (e^{iπa}, e^{-iπa})`, the abelian holonomy of the Wilson line with parameter `a`. -/
def HasMeridianHolonomy (T : Knot.Tube K) (a : ℝ)
    (A : Gauge.Connection (𝓡 3) K.complement (Matrix.specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  ∃ h : Matrix.specialUnitaryGroup (Fin 2) ℂ,
    A.HasHolonomyAlong (meridianLoop T)
      ((h : Matrix (Fin 2) (Fin 2) ℂ) * meridianPhase a * star (h : Matrix (Fin 2) (Fin 2) ℂ))

/-- The flat `SU(2)` connections on the knot complement with meridian holonomy given by `a`. -/
abbrev FlatConnectionWithHolonomy (T : Knot.Tube K) (a : ℝ) : Type :=
  {A : Gauge.Connection (𝓡 3) K.complement (Matrix.specialUnitaryGroup (Fin 2) ℂ) //
    A.IsFlat ∧ HasMeridianHolonomy T a A}

/-- The gauge classes of flat `SU(2)` connections on the knot complement whose holonomy around
the meridian is given by `a`: the saddle points of the decomposition. -/
def Saddle (T : Knot.Tube K) (a : ℝ) : Type :=
  Quot fun A A' : FlatConnectionWithHolonomy T a => Gauge.GaugeEquivalent A.1 A'.1

/-- The class of a flat connection. -/
def Saddle.mk {T : Knot.Tube K} {a : ℝ} (A : FlatConnectionWithHolonomy T a) : Saddle T a :=
  Quot.mk _ A

/-- The one-form `((a/2) dθ + b dt) diag (i, -i)` at the point `(t, w)` of the punctured tube,
`θ` being the angle of `w`, on the tangent vector `(s, u)`. -/
def boundaryForm (a b : ℝ) (w : ℂ) (v : ℝ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a / 2 * (v.2 / w).im + b * v.1) • Matrix.diagonal ![Complex.I, -Complex.I]

/-- The punctured open unit disc of `ℂ`. -/
def puncturedDisc : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < 1}

/-- The connection `A` is in the fixed gauge near the knot: on the punctured open solid torus of
`T` it is `((a/2) dθ + b dt) diag (i, -i)` for a real number `b`.  The Chern–Simons form of such
a connection vanishes there. -/
def IsInBoundaryGauge (T : Knot.Tube K) (a : ℝ)
    (A : Gauge.Connection (𝓡 3) K.complement (Matrix.specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  ∃ b : ℝ, ∀ (t : ℝ) (w : ℂ) (hw : w ∈ puncturedDisc) (v : ℝ × ℂ),
    A ⟨T 0 (t, w), T.mem_complement 0 t hw.1⟩
        ![mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, w) v] =
      boundaryForm a b w v

/-- The classical action `∫_M trace (A ∧ dA + (2/3) A ∧ A ∧ A)` of an `SU(n)` connection on an
oriented three-manifold, a real number. -/
def classicalAction {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
    (o : Manifold.Orientation (𝓡 3) M)
    (A : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)) : ℝ :=
  (Manifold.integral (𝓡 3) o (Gauge.chernSimons.form A)).re

end SaddlePointExpansion

open SaddlePointExpansion in
/-- The stationary-phase decomposition of the `SU(2)` Chern–Simons path integral with a Wilson
loop along the knot `K` in `S³`, for the parameter `a = N / k` held fixed: for every gauge class
`α` of flat `SU(2)` connections on the complement `M = S³ ∖ K` whose holonomy around the meridian
is conjugate to `diag (e^{iπa}, e^{-iπa})`, a classical value `S α` and perturbative coefficients
`Sₙ α`.  The classical value is `∫_M trace (A ∧ dA + (2/3) A ∧ A ∧ A)` of a representative `A` of
`α` in the gauge `((a/2) dθ + b dt) diag (i, -i)` near the knot, for the standard orientation of
`S³`.  The coefficients are the data of the perturbative expansion, which this structure does
not compute, and the decomposition is not asserted to equal the path integral, which is formal.

See more: gukov-a-polynomial p.48
Convention: `a` stands for `N/k`; the meridian holonomy is `e^{±iπa}`; the gauge near the knot is read in the given tube; the classical value is that of one representative in this gauge, so it is fixed up to periods, and is unconstrained for a class without one. -/
structure SaddlePointExpansion (T : Knot.Tube K) (a : ℝ) where
  /-- The classical value `S α`. -/
  classicalValue : Saddle T a → ℝ
  /-- The coefficient `Sₙ α`, read for `n ≥ 1`. -/
  loop : Saddle T a → ℕ → ℂ
  /-- The classical value is the action of a representative in the fixed gauge. -/
  classicalValue_eq : ∀ α, (∃ A, IsInBoundaryGauge T a A.1 ∧ Saddle.mk A = α) →
    ∃ A, IsInBoundaryGauge T a A.1 ∧ Saddle.mk A = α ∧
      classicalValue α = classicalAction
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) A.1

namespace SaddlePointExpansion

/-- The contribution `exp (ik/4π (S + ∑_{j=1}^n (2π/k)^j c_j))` of one saddle point through
order `n`, for its classical value `S` and its coefficients `c`. -/
def term (k : ℤ) (S : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * k / (4 * Real.pi) *
    (S + ∑ j ∈ Finset.Icc 1 n, (2 * Real.pi / k) ^ j * c j))

/-- The decomposition through order `n` at the level `k`: the sum over the gauge classes `α` of
flat connections of `exp (ik/4π (S α + ∑_{j=1}^n (2π/k)^j Sⱼ α))`.

See more: gukov-a-polynomial p.48
Convention: the formal series in the exponent is cut after order `n`; `k` is the renormalised level, not zero; the sum is the finite sum over the classes, and zero by default when there are infinitely many. -/
def partialSum {T : Knot.Tube K} {a : ℝ} (E : SaddlePointExpansion T a) (k : ℤ) (n : ℕ) : ℂ :=
  ∑ᶠ α, term k (E.classicalValue α) (E.loop α) n

end SaddlePointExpansion

end ChernSimons
