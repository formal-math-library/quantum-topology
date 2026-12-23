/-
The slab under the target of a fold, in the coordinates of its pieces.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.EndCollars
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Pieces

/-!
# The slab under the target

The target of a fold is covered by the upper edges of the two square pieces and the two ends of
the middle piece.  In the slab of height `1 / 8` under it the U-turns are straight: on the left
half a point of a square piece is the point of the middle piece at the same height, on the right
half at the height measured from the other end.  The middle of the upper edge over `N` is
parametrised by the real line, as the seam of the two halves of the target.

## Main definitions

* `BordismPresentation.Fold.seamPoint`: `(r, y) ↦ (1/2 + arctan r / π, y)`.
* `BordismPresentation.Fold.highSlab`, `BordismPresentation.Fold.lowSlab`: the slabs at the two
  ends of the product of the segment with a manifold.

## Main results

* `inShift_endTop_inCollar`, `inShift_endTop_outCollar`, `outShift_endTop_seamPoint_of_neg`,
  `outShift_endTop_seamPoint_of_pos`: the gluing maps carry the slab of the squares to the slabs.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord shrunkCollar)

noncomputable section

namespace BordismPresentation.Fold

/-- The collar of width `1 / 8` of the end `{1}` of the product of the segment with `X`. -/
abbrev highSlab (X : Type) : EuclideanHalfSpace 1 × X → Icc (0 : ℝ) 1 × X :=
  shrunkCollar (cylinderOutCollar X) (1 / 8)

/-- The collar of width `1 / 8` of the end `{0}` of the product of the segment with `X`. -/
abbrev lowSlab (X : Type) : EuclideanHalfSpace 1 × X → Icc (0 : ℝ) 1 × X :=
  shrunkCollar (cylinderInCollar X) (1 / 8)

/-- The height in the high slab is one minus the height in the low slab. -/
theorem highSlab_fst {X Y : Type} (t : EuclideanHalfSpace 1) (x : X) (y : Y) :
    ((highSlab X (t, x)).1 : ℝ) = 1 - (lowSlab Y (t, y)).1 := by
  show ((cylinderOutCollar X _).1 : ℝ) = 1 - (cylinderInCollar Y _).1
  rw [cylinderOutCollar_fst, cylinderInCollar_fst]

/-- The low slab is below the height `1 / 8`. -/
theorem lowSlab_fst_lt {X : Type} (p : EuclideanHalfSpace 1 × X) :
    ((lowSlab X p).1 : ℝ) < 1 / 8 := by
  show ((cylinderInCollar X _).1 : ℝ) < 1 / 8
  rw [cylinderInCollar_fst]
  exact (collarProfile_le_self (Manifold.halfLineCoord_nonneg _)).trans_lt
    (Manifold.halfLineCoord_halfLineMap_shrink_lt (by norm_num) p.1)

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The slab is in the straight part of the U-turns. -/
theorem seven_eighths_le_squarePos_endTop
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    7 / 8 ≤ (squarePos (endTop M p)).1 := by
  have h : 1 - 1 / 8 < ((endTop M p).1 : ℝ) := range_endTop_subset M (mem_range_self p)
  show 7 / 8 ≤ ((endTop M p).1 : ℝ)
  linarith

/-- In the slab the radius is the distance from the middle. -/
theorem bendRadius_squarePos_endTop
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    bendRadius (squarePos (endTop M p)) = |((cylinderDiffeomorph M p.2).1 : ℝ) - 1 / 2| :=
  bendRadius_of_le (seven_eighths_le_squarePos_endTop p)

/-- On the left half of the slab the height is that of the high slab. -/
theorem projIcc_bendHeight_endTop_of_lt {p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier}
    (hp : ((cylinderDiffeomorph M p.2).1 : ℝ) < 1 / 2) :
    projIcc 0 1 zero_le_one (bendHeight (squarePos (endTop M p))) = (endTop M p).1 := by
  rw [bendHeight_of_le_of_lt (seven_eighths_le_squarePos_endTop p)
    (show (squarePos (endTop M p)).2 < 1 / 2 from hp)]
  exact projIcc_val zero_le_one _

/-- On the right half of the slab the height is that of the low slab. -/
theorem projIcc_bendHeight_endTop_of_gt {p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier}
    (hp : 1 / 2 < ((cylinderDiffeomorph M p.2).1 : ℝ)) :
    projIcc 0 1 zero_le_one (bendHeight (squarePos (endTop M p))) = (endSource M p).1 := by
  rw [bendHeight_of_le_of_gt (seven_eighths_le_squarePos_endTop p)
    (show 1 / 2 < (squarePos (endTop M p)).2 from hp)]
  show projIcc 0 1 zero_le_one (1 - ((highSlab _ p).1 : ℝ)) = (lowSlab _ p).1
  rw [highSlab_fst p.1 p.2 p.2, sub_sub_cancel]
  exact projIcc_val zero_le_one _

/-! ### The incoming end -/

/-- The radius at a point of the slab near the edge `w = 0`. -/
theorem bendRadius_endTop_inCollar (t : EuclideanHalfSpace 1)
    (q : EuclideanHalfSpace 1 × M.carrier) :
    bendRadius (squarePos (endTop M (t, (BordismB.cylinder M).inCollar q))) =
      1 / 2 - collarProfile (halfLineCoord q.1) := by
  rw [bendRadius_squarePos_endTop]
  show |((cylinderInCollar M.carrier q).1 : ℝ) - 1 / 2| = _
  rw [cylinderInCollar_fst,
    abs_of_neg (by linarith [collarProfile_lt_half (Manifold.halfLineCoord_nonneg q.1)])]
  ring

/-- The radius at a point of the slab near the edge `w = 1`. -/
theorem bendRadius_endTop_outCollar (t : EuclideanHalfSpace 1)
    (q : EuclideanHalfSpace 1 × M.carrier) :
    bendRadius (squarePos (endTop M (t, (BordismB.cylinder M).outCollar q))) =
      1 / 2 - collarProfile (halfLineCoord q.1) := by
  rw [bendRadius_squarePos_endTop]
  show |((cylinderOutCollar M.carrier q).1 : ℝ) - 1 / 2| = _
  rw [cylinderOutCollar_fst,
    abs_of_pos (by linarith [collarProfile_lt_half (Manifold.halfLineCoord_nonneg q.1)])]
  ring

variable (S : BordismB M N)

/-- The collar coordinate of a point of the upper edge is the one of its end. -/
theorem halfLineMk_inTime_endTop {t : EuclideanHalfSpace 1} {q : EuclideanHalfSpace 1 × M.carrier}
    {z : (BordismB.cylinder M).carrier}
    (hz : bendRadius (squarePos (endTop M (t, z))) = 1 / 2 - collarProfile (halfLineCoord q.1)) :
    halfLineMk (inTime (squarePos (endTop M (t, z)))) = q.1 := by
  rw [inTime, hz, sub_sub_cancel,
    collarProfileInv_collarProfile (by linarith [Manifold.halfLineCoord_nonneg q.1]),
    Manifold.halfLineMk_coord]

/-- Left of the middle the slab over `M` goes to the high slab of the middle piece. -/
theorem inShift_endTop_inCollar (t : EuclideanHalfSpace 1)
    (q : EuclideanHalfSpace 1 × M.carrier) :
    inShift S (endTop M (t, (BordismB.cylinder M).inCollar q)) =
      highSlab S.carrier (t, S.inCollar q) := by
  refine Prod.ext ?_ (congrArg S.inCollar (Prod.ext
    (halfLineMk_inTime_endTop (bendRadius_endTop_inCollar t q)) rfl))
  exact (projIcc_bendHeight_endTop_of_lt
    (p := (t, (BordismB.cylinder M).inCollar q)) (cylinderInCollar_fst_lt q)).trans rfl

/-- Right of the middle the slab over `M` goes to the low slab of the middle piece. -/
theorem inShift_endTop_outCollar (t : EuclideanHalfSpace 1)
    (q : EuclideanHalfSpace 1 × M.carrier) :
    inShift S (endTop M (t, (BordismB.cylinder M).outCollar q)) =
      lowSlab S.carrier (t, S.inCollar q) := by
  refine Prod.ext ?_ (congrArg S.inCollar (Prod.ext
    (halfLineMk_inTime_endTop (bendRadius_endTop_outCollar t q)) rfl))
  exact (projIcc_bendHeight_endTop_of_gt
    (p := (t, (BordismB.cylinder M).outCollar q)) (cylinderOutCollar_fst_gt q)).trans rfl

/-! ### The seam -/

/-- The position of a point of the seam with real coordinate `r`: `1/2 + arctan r / π`. -/
def seamPos (r : ℝ) : ℝ := 1 / 2 + Real.arctan r / Real.pi

/-- The position of a point of the seam is inside the edge. -/
theorem seamPos_mem (r : ℝ) : seamPos r ∈ Ioo (0 : ℝ) 1 := by
  have hπ := Real.pi_pos
  have h₁ : -(1 / 2) < Real.arctan r / Real.pi := by
    rw [lt_div_iff₀ hπ]; linarith [Real.neg_pi_div_two_lt_arctan r]
  have h₂ : Real.arctan r / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hπ]; linarith [Real.arctan_lt_pi_div_two r]
  constructor <;> (unfold seamPos; linarith)

/-- The point of the upper edge over `N` with real coordinate `r` over `y`. -/
def seamPoint (p : ℝ × N.carrier) : (BordismB.cylinder N).carrier :=
  (cylinderDiffeomorph N).symm (projIcc 0 1 zero_le_one (seamPos p.1), p.2)

/-- The coordinates of a point of the seam. -/
theorem cylinderDiffeomorph_seamPoint (p : ℝ × N.carrier) :
    ((cylinderDiffeomorph N (seamPoint p)).1 : ℝ) = seamPos p.1 ∧
      (cylinderDiffeomorph N (seamPoint p)).2 = p.2 := by
  rw [seamPoint, Diffeomorph.apply_symm_apply]
  exact ⟨by rw [projIcc_of_mem _ (Ioo_subset_Icc_self (seamPos_mem p.1))], rfl⟩

/-- The parametrisation of the middle of the upper edge is a local diffeomorphism. -/
theorem isLocalDiffeomorph_seamPoint :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (seamPoint (N := N)) := by
  intro p
  have hπ := Real.pi_pos
  have hd : ContDiff ℝ ∞ seamPos := contDiff_const.add (Real.contDiff_arctan.div_const _)
  have htan : ContDiffOn ℝ ∞ (fun w => Real.tan (Real.pi * (w - 1 / 2))) (Ioo 0 1) := fun w hw =>
    ((Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
      ⟨by simp only [id]; nlinarith [hw.1, hw.2],
        by simp only [id]; nlinarith [hw.1, hw.2]⟩).ne').comp w
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffAt)).contDiffWithinAt
  have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun q : ℝ × N.carrier => (projIcc 0 1 zero_le_one (seamPos q.1), q.2)) p :=
    Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := N.carrier)
      isRealCoord_unit (U := univ) (V := Ioo 0 1) isOpen_univ isOpen_Ioo
      (φ := seamPos) (ψ := fun w => Real.tan (Real.pi * (w - 1 / 2))) hd.contDiffOn htan
      (fun t _ _ => ⟨seamPos_mem t, Ioo_subset_Icc_self (seamPos_mem t)⟩)
      (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩)
      (fun t _ _ => by
        show Real.tan (Real.pi * (1 / 2 + Real.arctan t / Real.pi - 1 / 2)) = t
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hπ.ne', Real.tan_arctan])
      (fun w hw _ => by
        show 1 / 2 + Real.arctan (Real.tan (Real.pi * (w - 1 / 2))) / Real.pi = w
        rw [Real.arctan_tan (by nlinarith [hw.1]) (by nlinarith [hw.2]),
          mul_div_cancel_left₀ _ hπ.ne']
        ring)
      (p := p) (mem_univ _)
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _ h
    ((cylinderDiffeomorph N).symm.isLocalDiffeomorph _)

/-- The parametrisation of the middle of the upper edge is injective. -/
theorem injective_seamPoint : Injective (seamPoint (N := N)) := fun p p' h => by
  obtain ⟨h₁, h₂⟩ := cylinderDiffeomorph_seamPoint p
  obtain ⟨h₁', h₂'⟩ := cylinderDiffeomorph_seamPoint p'
  rw [← h] at h₁' h₂'
  refine Prod.ext (Real.arctan_injective ?_) (h₂.symm.trans h₂')
  have h' := h₁.symm.trans h₁'
  unfold seamPos at h'
  exact (div_left_inj' Real.pi_ne_zero).1 (add_left_cancel h')

/-- The radius at a point of the slab under the seam. -/
theorem bendRadius_endTop_seamPoint (t : EuclideanHalfSpace 1) (p : ℝ × N.carrier) :
    bendRadius (squarePos (endTop N (t, seamPoint p))) = |Real.arctan p.1| / Real.pi := by
  rw [bendRadius_squarePos_endTop, (cylinderDiffeomorph_seamPoint p).1, seamPos,
    add_sub_cancel_left, abs_div, abs_of_pos Real.pi_pos]

/-- The collar coordinate of a point of the seam is the distance from the middle. -/
theorem outTime_endTop_seamPoint (t : EuclideanHalfSpace 1) (p : ℝ × N.carrier) :
    outTime (squarePos (endTop N (t, seamPoint p))) = |p.1| := by
  rw [outTime, bendRadius_endTop_seamPoint, mul_div_cancel₀ _ Real.pi_ne_zero]
  rcases le_or_gt 0 p.1 with h | h
  · rw [abs_of_nonneg (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h),
      Real.tan_arctan, abs_of_nonneg h]
  · rw [abs_of_neg (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono h), Real.tan_neg,
      Real.tan_arctan, abs_of_neg h]

/-- The values of the outgoing gluing map on the slab, given the height. -/
theorem outShift_endTop_seamPoint (t : EuclideanHalfSpace 1) (p : ℝ × N.carrier) :
    outShift S (endTop N (t, seamPoint p)) =
      (projIcc 0 1 zero_le_one (bendHeight (squarePos (endTop N (t, seamPoint p)))),
        S.outCollar (halfLineMk |p.1|, p.2)) := by
  refine Prod.ext rfl ?_
  show S.outCollar (halfLineMk (outTime _), (cylinderDiffeomorph N (seamPoint p)).2) = _
  rw [outTime_endTop_seamPoint, (cylinderDiffeomorph_seamPoint p).2]

/-- Left of the middle the seam goes to the high slab of the middle piece. -/
theorem outShift_endTop_seamPoint_of_neg (t : EuclideanHalfSpace 1) {p : ℝ × N.carrier}
    (hp : p.1 < 0) :
    outShift S (endTop N (t, seamPoint p)) =
      highSlab S.carrier (t, S.outCollar (halfLineMk (-p.1), p.2)) := by
  rw [outShift_endTop_seamPoint, abs_of_neg hp, projIcc_bendHeight_endTop_of_lt]
  · rfl
  · rw [(cylinderDiffeomorph_seamPoint p).1]
    have : Real.arctan p.1 / Real.pi < 0 :=
      div_neg_of_neg_of_pos (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono hp)
        Real.pi_pos
    unfold seamPos
    linarith

/-- Right of the middle the seam goes to the low slab of the middle piece. -/
theorem outShift_endTop_seamPoint_of_pos (t : EuclideanHalfSpace 1) {p : ℝ × N.carrier}
    (hp : 0 < p.1) :
    outShift S (endTop N (t, seamPoint p)) =
      lowSlab S.carrier (t, S.outCollar (halfLineMk p.1, p.2)) := by
  rw [outShift_endTop_seamPoint, abs_of_pos hp, projIcc_bendHeight_endTop_of_gt]
  · rfl
  · rw [(cylinderDiffeomorph_seamPoint p).1]
    have : 0 < Real.arctan p.1 / Real.pi :=
      div_pos (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono hp) Real.pi_pos
    unfold seamPos
    linarith

end BordismPresentation.Fold
