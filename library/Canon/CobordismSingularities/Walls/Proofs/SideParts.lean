import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Walls.Proofs.Translation

/-!
# The two parts of a manifold on one side of a wall

A framed bordism put on the positive side is its own positive part and has no negative part.  Put
on the negative side and sheared, it has no positive part, and its negative part is the translate
of its shift to the positive side, with the last value negated.

## Main definitions

* `CobordismSingularities.Walls.negValue`: a triple with the last value negated.

## Main results

* `CobordismSingularities.Walls.plus_sideTrue`, `minus_sideTrue`: the parts on the positive side.
* `CobordismSingularities.Walls.plus_shearSideFalse`, `minus_shearSideFalse`: the parts on the
  negative side.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherCat HigherBord CobordismProgram
  CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {n d l : ℕ}

/-- A triple with the last value negated. -/
def negValue (z : FrGraph n d l) : FrGraph n d l :=
  (z.1, TotalSpace.mk' _ PUnit.unit (negLast n (frameCoord z)))

/-- Negating the first entry of a shifted sequence negates the entry in front. -/
theorem reflSeq_shiftInf (a : ℝ) (v : ℕ → ℝ) : reflSeq (shiftInf a v) = shiftInf (-a) v := by
  funext i
  cases i <;> simp [reflSeq, shiftInf]

/-- The reflection turns a shear into the opposite one. -/
theorem reflSeq_shearSeq {c : ℕ} (hc : c ≠ 0) (t : ℝ) (v : ℕ → ℝ) :
    reflSeq (shearSeq c t v) = shearSeq c (-t) (reflSeq v) := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [reflSeq, shearSeq, hc.symm]
  · by_cases hic : i = c <;> simp [reflSeq, shearSeq, hi, hic, hc]

/-- The reflection of a shifted triple. -/
theorem reflTriple_shift (a : ℝ) (z : FrGraph n d l) :
    reflTriple (GraphInf.shift a z) = GraphInf.shift (-a) (negValue z) := by
  refine Prod.ext (Prod.ext (Prod.ext (reflSeq_shiftInf a _) rfl) (Prod.ext ?_ rfl)) rfl
  exact (reflSeq_shiftInf 0 _).trans (by rw [neg_zero]; rfl)

/-- The reflection of a sheared shifted triple. -/
theorem reflTriple_shear_shift {c : ℕ} (hc : c ≠ 0) (t a : ℝ) (z : FrGraph n d l) :
    reflTriple (seqMove (fun _ => shearSeq c t) (GraphInf.shift a z)) =
      seqMove (fun _ => shearSeq c (-t)) (GraphInf.shift (-a) (negValue z)) := by
  rw [← reflTriple_shift]
  exact Prod.ext (Prod.ext (Prod.ext (reflSeq_shearSeq hc t _) rfl)
    (Prod.ext (reflSeq_shearSeq hc t _) rfl)) rfl

variable {M : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (p : (((PBordFrGamma (n + 1) (n + 1)).obj M).obj K).obj L) (β : Fin M)

/-- The positive part on the positive side is the shifted bordism. -/
theorem plus_sideTrue :
    ((((wallSideInclusion n true ≫ PBordFrWallGamma.plusPart n (n + 1)).app M).app K).app L
        p).1.1.2 β = GraphInf.shift 1 '' p.1.2 β := by
  show GraphInf.shift (if true = true then (1 : ℝ) else -1) '' p.1.2 β ∩ _ = _
  rw [if_pos rfl, Set.inter_eq_left]
  exact GraphInf.shift_subset_halfSpace_of_nonneg zero_le_one _

/-- The negative part on the positive side is empty. -/
theorem minus_sideTrue :
    ((((wallSideInclusion n true ≫ minusPart n (n + 1)).app M).app K).app L p).1.1.2 β = ∅ := by
  show reflTriple '' (GraphInf.shift (if true = true then (1 : ℝ) else -1) '' p.1.2 β) ∩ _ = _
  rw [if_pos rfl, Set.image_image, Set.image_congr fun z _ => reflTriple_shift (1 : ℝ) z,
    ← Set.image_image (GraphInf.shift (-1 : ℝ)) negValue]
  exact GraphInf.shift_inter_halfSpace_of_neg (by norm_num) _

variable {c : ℕ} (hc : c ≠ 0)

/-- The positive part of a sheared bordism on the negative side is empty. -/
theorem plus_shearSideFalse :
    ((((wallSideInclusion n false ≫ shearWall n (n + 1) hc ≫
        PBordFrWallGamma.plusPart n (n + 1)).app M).app K).app L p).1.1.2 β = ∅ := by
  show ((((shearWall n (n + 1) hc).app M).app K).app L
    ((((wallSideInclusion n false).app M).app K).app L p)).1.1.2 β ∩ _ = ∅
  rw [shearWall_apply]
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨_, ⟨z, -, rfl⟩, rfl⟩, h0⟩
  have h : (0 : ℝ) ≤ shearSeq c 1 (shiftInf (if false = true then (1 : ℝ) else -1) z.1.1.1) 0 := h0
  rw [shearSeq_apply_zero hc, if_neg Bool.false_ne_true] at h
  change (0 : ℝ) ≤ -1 at h
  norm_num at h

/-- The negative part of a sheared bordism on the negative side: the bordism shifted to the
positive side, translated, with the last value negated. -/
theorem minus_shearSideFalse :
    ((((wallSideInclusion n false ≫ shearWall n (n + 1) hc ≫
        minusPart n (n + 1)).app M).app K).app L p).1.1.2 β =
      seqMove (fun _ => shearSeq c (-1)) '' (GraphInf.shift 1 '' (negValue '' p.1.2 β)) := by
  show reflTriple '' (((((shearWall n (n + 1) hc).app M).app K).app L
    ((((wallSideInclusion n false).app M).app K).app L p)).1.1.2 β) ∩ _ = _
  rw [shearWall_apply]
  show reflTriple '' (seqMove (fun _ => shearSeq c 1) ''
    (GraphInf.shift (if false = true then (1 : ℝ) else -1) '' p.1.2 β)) ∩ _ = _
  rw [if_neg Bool.false_ne_true]
  simp only [Set.image_image, reflTriple_shear_shift hc, neg_neg]
  rw [Set.inter_eq_left]
  rintro _ ⟨z, -, rfl⟩
  show (0 : ℝ) ≤ shearSeq c (-1) (shiftInf 1 (negValue z).1.1.1) 0
  rw [shearSeq_apply_zero hc]
  exact zero_le_one

end CobordismSingularities.Walls
