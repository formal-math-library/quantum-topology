/-
The inclusion of open surfaces in open–closed surfaces.
-/
import Canon.ChainFactorization.OpenCategory

/-!
# The inclusion `O^d_Λ → OC^d_Λ`

The inclusion of the open boundary types is a symmetric monoidal dg functor, and it is h-split.

## Main definitions

* `ChainFactorization.openInclusion`: the inclusion.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory

variable (K : Type w) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The inclusion of `O^d_Λ` in `OC^d_Λ`, a symmetric monoidal dg functor with identity comparison
maps.

See more: costello-tcft-calabi-yau p.28
Convention: `OC^d_Λ` is the cellular model of pp. 33–36 with incoming circles marked once; the source compares its open part, the domain of the inclusion, with the chains on moduli (Lemma 6.1.7), and this comparison is not proved here. -/
def openInclusion : DGSymmetricMonoidalFunctor K (Open K d L) (OpenClosed K d L) :=
  fullInclusion _ OpenClosed.hasNoClosed_tensorObj

/-- The inclusion is h-split. -/
theorem isHSplit_openInclusion : (openInclusion K d L).IsHSplit :=
  isHSplit_fullInclusion _ OpenClosed.hasNoClosed_tensorObj

end ChainFactorization

end
