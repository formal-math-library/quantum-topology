/-
The target face of the model of a mate over the lines of the collars.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateShape

/-!
# The target of a mate

In the model of a mate the target, a band over the end `A`, the piece `g` and the backward piece
`g'`, lies over the lines of the matching points of `F`, as the source does.  So sets made of
lines, such as the halves of `F`, are read off on the target piece by piece.

## Main results

* `MateData.tgt_band_mem_iff`, `MateData.tgt_left_mem_iff`, `MateData.tgt_right_mem_iff`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Rigidity

variable {m : ℕ} {M A N : ClosedOrientedManifold m} {R : BordismB A M} {f f' : BordismB M A}
  {g : BordismB A N} {g' : BordismB N A} {D : MateData R f f' g g'}
  {Z : Set (glue f g).carrier}

namespace MateData

/-- The band of the target lies over the points of the end `A` of `f`. -/
theorem tgt_band_mem_iff (hZ : D.IsLineSet Z) (z : (cylinder A).carrier) :
    (D.tgt (glueL (cylinder A) (glue g g') z)).2 ∈ Z ↔
      glueL f g (f.outCollar (halfLineMk 0, (cylinderDiffeomorph A z).2)) ∈ Z := by
  rw [tgt_glueL]
  exact D.upperHalfData.placeS_mem_iff hZ.1 _ _

/-- The target over `g` lies over the lines of its points. -/
theorem tgt_left_mem_iff (hZ : D.IsLineSet Z) (q : g.carrier) :
    (D.tgt (glueR (cylinder A) (glue g g') (glueL g g' q))).2 ∈ Z ↔ glueR f g q ∈ Z := by
  rw [tgt_glueR, slabAbove_glueL]
  exact D.upperHalfData.placeT_mem_iff hZ.1 _ _

/-- The target over `g'` lies over the lines of the matching points of `g`, read through the
middle homeomorphism. -/
theorem tgt_right_mem_iff (hZ : D.IsLineSet Z) (q : g'.carrier) :
    (D.tgt (glueR (cylinder A) (glue g g') (glueR g g' q))).2 ∈ Z ↔
      D.c (glueR f' g (D.rg.symm q)) ∈ Z := by
  rw [tgt_glueR, slabAbove_glueR]
  exact D.lowerHalfData.placeS_mem_iff hZ.lower _ _

end MateData

end BordismPresentation.Rigidity
