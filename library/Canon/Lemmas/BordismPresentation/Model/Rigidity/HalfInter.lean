/-
Intersections of halves.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfPieces

/-!
# Intersections of halves

The halves of the circle, of the pants, of gluings and of disjoint unions meet in the real points,
and reversing a bordism keeps its real points.

## Main results

* `BordismPresentation.Rigidity.isRealSet_inter`, `isRealSet_reverse`.
* `glueSet_inter`, `sumSet_inter`, `halfCircle_inter`, `pantsHalf_inter`: the intersections.
-/

open scoped Manifold ContDiff
open Set BordismB
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

/-- Two sets of real points meet in one. -/
theorem isRealSet_inter {m : ℕ} {M N : ClosedOrientedManifold m} {f : BordismB M N}
    {RM RM' : Set M.carrier} {RN RN' : Set N.carrier} {H H' : Set f.carrier}
    (h : IsRealSet RM RN f H) (h' : IsRealSet RM' RN' f H') :
    IsRealSet (RM ∩ RM') (RN ∩ RN') f (H ∩ H') where
  inCollar_mem t x := and_congr (h.inCollar_mem t x) (h'.inCollar_mem t x)
  outCollar_mem t y := and_congr (h.outCollar_mem t y) (h'.outCollar_mem t y)

/-- A reversed bordism has the same real points. -/
theorem isRealSet_reverse {m : ℕ} {M N : ClosedOrientedManifold m} {f : BordismB M N}
    {RM : Set M.carrier} {RN : Set N.carrier} {H : Set f.carrier} (h : IsRealSet RM RN f H) :
    IsRealSet RN RM (BordismB.reverse f) H where
  inCollar_mem := h.outCollar_mem
  outCollar_mem := h.inCollar_mem

/-- Real points of gluings meet in those of the intersections. -/
theorem glueSet_inter {m : ℕ} {M N P : ClosedOrientedManifold m} {f : BordismB M N}
    {g : BordismB N P} {RM RM' : Set M.carrier} {RN RN' : Set N.carrier} {RP RP' : Set P.carrier}
    {A A' : Set f.carrier} {B B' : Set g.carrier}
    (hA : IsRealSet RM RN f A) (hA' : IsRealSet RM' RN' f A')
    (hB : IsRealSet RN RP g B) (hB' : IsRealSet RN' RP' g B') :
    glueSet A B ∩ glueSet A' B' = glueSet (A ∩ A') (B ∩ B') := by
  ext z
  have hA₀ := isRealSet_inter hA hA'
  have hB₀ := isRealSet_inter hB hB'
  rcases glue_cases f g z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rw [mem_inter_iff, glueL_mem_glueSet hA hB, glueL_mem_glueSet hA' hB',
      glueL_mem_glueSet hA₀ hB₀, mem_inter_iff]
  · rw [mem_inter_iff, glueR_mem_glueSet hA hB, glueR_mem_glueSet hA' hB',
      glueR_mem_glueSet hA₀ hB₀, mem_inter_iff]

/-- Real points of disjoint unions meet in those of the intersections. -/
theorem sumSet_inter {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {f : BordismB M N}
    {g : BordismB M' N'} (A A' : Set f.carrier) (B B' : Set g.carrier) :
    sumSet A B ∩ sumSet A' B' = sumSet (A ∩ A') (B ∩ B') := by
  ext (p | p) <;> rfl

/-- The two half planes meet in the real axis. -/
theorem halfPlane_inter : halfPlane true ∩ halfPlane false = {z : ℂ | z.im = 0} := by
  ext z
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- The half planes are closed. -/
theorem isClosed_halfPlane (b : Bool) : IsClosed (halfPlane b) := by
  cases b
  exacts [isClosed_le Complex.continuous_im continuous_const,
    isClosed_le continuous_const Complex.continuous_im]

/-- The half circles meet in the real points of the circle. -/
theorem halfCircle_inter : halfCircle true ∩ halfCircle false = {w | (circleVal w).im = 0} :=
  (preimage_inter).symm.trans (congrArg (circleVal ⁻¹' ·) halfPlane_inter)

/-- The halves of the pants meet in the real points. -/
theorem pantsHalf_inter {W : BordismB (circle.sum circle) circle} (ι : W.carrier → ℂ) :
    pantsHalf ι true ∩ pantsHalf ι false = {p | (ι p).im = 0} :=
  (preimage_inter).symm.trans (congrArg (ι ⁻¹' ·) halfPlane_inter)

/-- The halves of the pants are closed. -/
theorem isClosed_pantsHalf {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (h : IsStandardPants W ι) (b : Bool) : IsClosed (pantsHalf ι b) :=
  (isClosed_halfPlane b).preimage h.1.2.1.continuous

/-- A set of points of a gluing made of closed sets of the pieces is closed. -/
theorem isClosed_glueSet {m : ℕ} {M N P : ClosedOrientedManifold m} {f : BordismB M N}
    {g : BordismB N P} {A : Set f.carrier} {B : Set g.carrier} (hA : IsClosed A)
    (hB : IsClosed B) : IsClosed (glueSet A B) :=
  (hA.isCompact.image (isGluing_glueL_glueR f g).continuous_left).isClosed.union
    (hB.isCompact.image (isGluing_glueL_glueR f g).continuous_right).isClosed

/-- A set of points of a disjoint union made of closed sets of the summands is closed. -/
theorem isClosed_sumSet {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {f : BordismB M N}
    {g : BordismB M' N'} {A : Set f.carrier} {B : Set g.carrier} (hA : IsClosed A)
    (hB : IsClosed B) : IsClosed (sumSet A B) :=
  isClosed_sum_iff.2 ⟨hA, hB⟩

/-- The segments over a closed set are closed. -/
theorem isClosed_segmentSet {m : ℕ} {M : ClosedOrientedManifold m} {A : Set M.carrier}
    (hA : IsClosed A) : IsClosed (segmentSet A) :=
  hA.preimage (continuous_snd.comp (cylinderDiffeomorph M).continuous)

end BordismPresentation.Rigidity
