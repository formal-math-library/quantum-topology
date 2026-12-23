/-
Spectral curves of genus zero in `ℂ* × ℂ*`.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Spectral curves of genus zero

A mirror curve of genus zero is the projective line with two meromorphic functions `X` and `Y`.  The
topological recursion for `x = log X` and `y = log Y` makes it a spectral curve.

## Main definitions

* `FurtherNotions.TopologicalRecursion.GenusZeroCurve`: the spectral curves of this kind, with their
  differentials `ω_(g,n)`.
-/

noncomputable section

namespace FurtherNotions.TopologicalRecursion

open _root_.TopologicalRecursion

/-- The function `f`, given in an affine coordinate `s`, is meromorphic on the projective line, that
is, in both of its charts, the planes of `s` and of `s⁻¹`. -/
def IsMeromorphic (f : ℂ → ℂ) : Prop :=
  RiemannSurface.MeromorphicOn f Set.univ ∧
    RiemannSurface.MeromorphicOn (fun w => f w⁻¹) Set.univ

/-- A spectral curve of genus zero: the projective line with two meromorphic functions `X` and `Y`,
written in an affine coordinate, and the differentials `ω_(g,n)` that the recursion of Eynard and
Orantin assigns to `x = log X` and `y = log Y`.  Two functions `X` and `Y` have such a curve exactly
under the conditions of `FurtherNotions.TopologicalRecursion.GenusZeroCurve.exists_iff`, and they
determine its ramification points and stable differentials
(`FurtherNotions.TopologicalRecursion.GenusZeroCurve.form_eq`).

The zeros and poles of `X`, where `X` may ramify too, are no ramification points of `x`.  If there are
no ramification points then `Y` may be any meromorphic function.  The differential
`ω_(0,1) = log Y dX / X` is many-valued, and its field may hold anything.

See more: bem-torus-knots-mirror p.13
Convention: ramification points are those of `log X`, no zeros or poles of `X`; none lies at infinity, `dY / Y` is regular and not zero at them; without any, `Y` may be 0; `dX / X`, `dY / Y` are 0 at their poles; free are `ω_(0,1)`, `ω_(g,0)`, the other `ω_(g,n)` at their poles, and `conj` elsewhere. 
In full: no ramification point lies at infinity, and `dY / Y` is regular and not zero at them; `dX / X` and `dY / Y` have the value 0 at their poles; `ω_(0,1) = log Y dX / X` is many-valued, its field and the values of the other `ω_(g,n)` at their poles are free. -/
structure GenusZeroCurve where
  /-- The function `X`. -/
  X : ℂ → ℂ
  /-- The function `Y`. -/
  Y : ℂ → ℂ
  /-- The differential of `x = log X`, without the factor `ds`. -/
  dx : ℂ → ℂ
  /-- The differential of `y = log Y`, without the factor `ds`. -/
  dy : ℂ → ℂ
  /-- The ramification points of `x`. -/
  ramification : Finset ℂ
  /-- The conjugation of the two sheets near a ramification point. -/
  conj : ℂ → ℂ → ℂ
  /-- The differentials `ω_(g,n)`, without the factors `ds`. -/
  form : (g n : ℕ) → (Fin n → ℂ) → ℂ
  /-- The function `X` is meromorphic. -/
  isMeromorphic_X : IsMeromorphic X
  /-- The function `Y` is meromorphic. -/
  isMeromorphic_Y : IsMeromorphic Y
  /-- The first differential is `dX / X`. -/
  dx_eq : dx = logDeriv X
  /-- The second differential is `dY / Y`. -/
  dy_eq : dy = logDeriv Y
  /-- The differentials satisfy the recursion. -/
  isGenusZeroInvariants : IsGenusZeroInvariants dx dy ramification conj form

end FurtherNotions.TopologicalRecursion
