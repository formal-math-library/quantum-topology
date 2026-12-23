import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

namespace LieAlgebra

variable (k : Type*) [CommRing k] {L : Type*} [LieRing L] [LieAlgebra k L]

/-- Older form of the grading: the degree-`d` part of `𝔤((t))` for the `(L₀ + ρ̌)`-grading,
`L₀ = t∂_t`, `ρ̌` acting by `ad h`:
`x t^m` with `[h, x] = jx` has degree `m + j`, so `f` has degree `d` iff each `f_m` lies in the
`ad h`-eigenspace of eigenvalue `d - m`. It is defined as the intersection over all `m : ℤ` of
the preimages, under the `m`-th coefficient map, of the eigenspace of `ad h` for `d - m`. -/
def loopRotationGradingOld (h : L) (d : ℤ) : Submodule k (LaurentSeries L) :=
  ⨅ m : ℤ, (Module.End.eigenspace (ad k L h) ((d - m : ℤ) : k)).comap
    (HahnSeries.coeff.linearMap (R := k) m)

end LieAlgebra

namespace LoopRotationSanity

section Grading

variable (k : Type*) [CommRing k] {L : Type*} [LieRing L] [LieAlgebra k L]

/-- As it stood:
For `e` of `ρ̌`-weight `1`, `e t⁻¹` has `(L₀ + ρ̌)`-degree `0` (the source's generators
of `ψ`). -/
theorem single_neg_one_mem_grading_zero_old (h e : L)
    (he : e ∈ Module.End.eigenspace (LieAlgebra.ad k L h) 1) :
    HahnSeries.single (-1) e ∈ LieAlgebra.loopRotationGradingOld k h 0 := by
  refine Submodule.mem_iInf _ |>.2 fun m => ?_
  show (HahnSeries.single (-1 : ℤ) e).coeff m ∈
    Module.End.eigenspace (LieAlgebra.ad k L h) ((0 - m : ℤ) : k)
  rw [HahnSeries.coeff_single]
  split_ifs with hm
  · subst hm
    simp only [zero_sub, neg_neg, Int.cast_one]
    exact he
  · exact zero_mem _

/-- As it stood:
A nonzero `e` of `ρ̌`-weight `1` is not of degree `0` as a constant loop. -/
theorem single_zero_not_mem_grading_zero_old (h e : L)
    (he : e ∈ Module.End.eigenspace (LieAlgebra.ad k L h) 1) (hne : e ≠ 0) :
    HahnSeries.single 0 e ∉ LieAlgebra.loopRotationGradingOld k h 0 := fun hmem => by
  have h0 : (HahnSeries.single (0 : ℤ) e).coeff 0 ∈
      Module.End.eigenspace (LieAlgebra.ad k L h) ((0 - 0 : ℤ) : k) :=
    Submodule.mem_iInf _ |>.1 hmem 0
  rw [HahnSeries.coeff_single_same, sub_self, Int.cast_zero, Module.End.mem_eigenspace_iff,
    zero_smul] at h0
  rw [Module.End.mem_eigenspace_iff, one_smul, h0] at he
  exact hne he.symm

end Grading

end LoopRotationSanity
