/-
Spectral flow of a path of bounded self-adjoint operators on a real or complex Hilbert space.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.UnitInterval

/-!
# Spectral flow of a path of bounded self-adjoint operators

Let `B t`, for `t` in `[0, 1]`, be a path of bounded self-adjoint operators on a Hilbert space
over `𝕜 = ℝ` or `ℂ`, continuous for the operator norm.  Its spectral flow is the net number of
eigenvalues that pass from negative to non-negative values as `t` runs from `0` to `1`.  It is
counted in the manner of Phillips: cut `[0, 1]` into finitely many pieces and give each piece a
level `a > 0` such that all along the piece `±a` stay out of the spectrum and the spectrum
inside `[-a, a]` consists of finitely many eigenvalues of finite multiplicity; then add up, over
the pieces, the change of the number of eigenvalues in `[0, a)` between the two ends.

## Main definitions

* `ContinuousLinearMap.IsSpectralFlow.IsWindow T a`: the level `a` can be used for `T`.
* `ContinuousLinearMap.IsSpectralFlow.count T a`: the number of eigenvalues of `T` in `[0, a)`,
  with multiplicity.
* `ContinuousLinearMap.IsSpectralFlow B n`: the integer `n` is the spectral flow of the path `B`.
-/

open Set

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

/-- The real number `a` is a level with a window for the operator `T`: neither `a` nor `-a` is
in the spectrum of `T`, only finitely many reals of `[-a, a]` are in the spectrum of `T`, and
the eigenspace of `T` for every real of `[-a, a]` is finite-dimensional. -/
def IsSpectralFlow.IsWindow (T : 𝓗 →L[𝕜] 𝓗) (a : ℝ) : Prop :=
  (a : 𝕜) ∉ spectrum 𝕜 T ∧ ((-a : ℝ) : 𝕜) ∉ spectrum 𝕜 T ∧
    {μ : ℝ | μ ∈ Icc (-a) a ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite ∧
    ∀ μ ∈ Icc (-a) a,
      FiniteDimensional 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜))

/-- The number of eigenvalues of the operator `T` in the half-open interval `[0, a)`, each
counted as often as its multiplicity: the dimension over the scalar field `𝕜` of the span of
the eigenspaces of `T` for the reals of `[0, a)`.  (By Mathlib's convention for `finrank` it is
zero if that span is not finite-dimensional, which does not happen when `a` is a level with a
window for `T`.) -/
def IsSpectralFlow.count (T : 𝓗 →L[𝕜] 𝓗) (a : ℝ) : ℕ :=
  Module.finrank 𝕜
    ↥(⨆ μ ∈ Ico 0 a, Module.End.eigenspace (T : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜))

/-- The integer `n` is the spectral flow of the path `B t`, `t ∈ [0, 1]`, of bounded operators
on the Hilbert space `𝓗` over `𝕜 = ℝ` or `ℂ`, counted on a subdivision as Phillips does.  The
path is continuous for the operator norm and every `B t` is self-adjoint.  There are a
subdivision `0 = t 0 ≤ t 1 ≤ ⋯ ≤ t k = 1` and positive reals `a 0, …, a (k - 1)` such that, for
every `i < k` and every `s` in `[t i, t (i + 1)]`, the reals `a i` and `-a i` are not in the
spectrum of `B s` and the part of the spectrum of `B s` in `[-a i, a i]` is a finite set of
eigenvalues of finite multiplicity (`ContinuousLinearMap.IsSpectralFlow.IsWindow`).  And `n` is
the sum over `i < k` of `N i (t (i + 1)) - N i (t i)`, where `N i s` is the number of
eigenvalues of `B s` in `[0, a i)`, counted with multiplicity
(`ContinuousLinearMap.IsSpectralFlow.count`).  So `n` is the net number of eigenvalues that
pass from negative to non-negative values as `t` runs from `0` to `1`; an eigenvalue zero at an
end counts as non-negative.

See more: bohn-intro-sw-3-manifolds p.141; bohn-intro-sw-3-manifolds p.141
Convention: Phillips' count on the windows `[0, a)`, as the page takes it; a relation, since the page picks a subdivision: no integer is a spectral flow unless the path is continuous, self-adjoint and has such a subdivision; Fredholm is not asked apart, the windows give it. -/
def IsSpectralFlow (B : unitInterval → 𝓗 →L[𝕜] 𝓗) (n : ℤ) : Prop :=
  Continuous B ∧ (∀ t, IsSelfAdjoint (B t)) ∧
    ∃ (k : ℕ) (t : Fin (k + 1) → unitInterval) (a : Fin k → ℝ),
      t 0 = 0 ∧ t (Fin.last k) = 1 ∧ Monotone t ∧
      (∀ i, 0 < a i ∧
        ∀ s ∈ Icc (t i.castSucc) (t i.succ), IsSpectralFlow.IsWindow (B s) (a i)) ∧
      n = ∑ i, ((IsSpectralFlow.count (B (t i.succ)) (a i) : ℤ) -
        IsSpectralFlow.count (B (t i.castSucc)) (a i))

end ContinuousLinearMap
