/-
The segments of two drawings of one link at a rim.
-/
import Canon.Lemmas.FloerLinks.Adapted.RunsSides

/-!
# Segments at a rim

A link crosses the rim of a disc transversally, and two drawings have round discs that their
charts take onto it.  Where a segment outside the disc of the one starts on its rim, one outside the
disc of the other starts at the same place of the link, and where it stops, one stops.  Of one
drawing a segment outside starts where one inside stops and the other way round.

## Main results

* `FloerLinks.LocalMaps.exists_outerTail`, `exists_outerHead`: segments of two drawings.
* `FloerLinks.LocalMaps.exists_inDisc_at_rim`, `exists_not_inDisc_at_rim`: of one drawing.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.Adapted
open FloerLinks.MorseFlat (discFun mem_interior_iff_discFun)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.LocalMaps

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o o' c : ℝ × ℝ} {ρ ρ' r : ℝ} {D D' : DrawnDiagram} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {m m' : ℕ}
  (hD : Draws D L h) (hL : CrossesRim L c r) (himg : h '' roundDisc o ρ = roundDisc c r)
  (hfit : FitsDisc D (roundDisc o ρ) m)
include hD hL himg hfit

omit hD in
/-- The segments not in the disc are placed off the open one. -/
theorem discFun_chart_nonneg {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (1 : ℝ) * discFun c r (h (lineMap (D.tail e) (D.head e) s)) := by
  rw [one_mul]
  exact (discFun_map hL.radius_pos.ne' himg _).2 (notMem_interior_of_not_inDisc hfit he
    (segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs))

/-- A segment not in the disc meets it in its ends only. -/
theorem mem_ends_of_not_inDisc {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e)
    {x : ℝ × ℝ} (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hxU : x ∈ roundDisc o ρ) :
    x ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) := by
  obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc hD hL himg
  exact hrun.mem_ends_of_rim hL (fun e he s => discFun_chart_nonneg hL himg hfit he) one_ne_zero
    he hx (discFun_map_eq_zero hL.radius_pos.ne' himg hxU
      (notMem_interior_of_not_inDisc hfit he hx))

/-- A segment outside that starts on the rim follows one in the disc, and one that stops there is
followed by one. -/
theorem exists_inDisc_at_rim {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e) :
    (D.tail e ∈ roundDisc o ρ → ∃ e', InDisc D (roundDisc o ρ) e' ∧ D.head e' = D.tail e) ∧
      (D.head e ∈ roundDisc o ρ → ∃ e', InDisc D (roundDisc o ρ) e' ∧ D.tail e' = D.head e) := by
  have key := fun s hs h0 => end_of_side hD hL (S := fun e => ¬InDisc D (roundDisc o ρ) e)
    one_ne_zero (fun e he s => discFun_chart_nonneg hL himg hfit he) e he s hs h0
  refine ⟨fun ht => ?_, fun hh => ?_⟩
  · obtain ⟨e', he', ⟨-, h⟩ | ⟨h, -⟩⟩ := key 0 ⟨le_rfl, zero_le_one⟩ (by
      rw [AffineMap.lineMap_apply_zero]
      exact discFun_map_eq_zero hL.radius_pos.ne' himg ht
        (notMem_interior_of_not_inDisc hfit he (left_mem_segment ℝ _ _)))
    · norm_num at h
    · exact ⟨e', not_not.1 he', h⟩
  · obtain ⟨e', he', ⟨h, -⟩ | ⟨-, h⟩⟩ := key 1 ⟨zero_le_one, le_rfl⟩ (by
      rw [AffineMap.lineMap_apply_one]
      exact discFun_map_eq_zero hL.radius_pos.ne' himg hh
        (notMem_interior_of_not_inDisc hfit he (right_mem_segment ℝ _ _)))
    · exact ⟨e', not_not.1 he', h⟩
    · norm_num at h

omit hfit in
/-- A segment in the disc that stops on the rim is followed by one outside, and one that starts
there follows one. -/
theorem exists_not_inDisc_at_rim {e : Fin D.numEdges} (he : InDisc D (roundDisc o ρ) e) :
    (D.head e ∉ interior (roundDisc o ρ) →
        ∃ e', ¬InDisc D (roundDisc o ρ) e' ∧ D.tail e' = D.head e) ∧
      (D.tail e ∉ interior (roundDisc o ρ) →
        ∃ e', ¬InDisc D (roundDisc o ρ) e' ∧ D.head e' = D.tail e) :=
  ⟨fun hx => ((touchesRimAtEnds_of_draws hD hL himg e he).2).resolve_left hx,
    fun hx => ((touchesRimAtEnds_of_draws hD hL himg e he).1).resolve_left hx⟩

variable (hD' : Draws D' L h') (himg' : h' '' roundDisc o' ρ' = roundDisc c r)
  (hfit' : FitsDisc D' (roundDisc o' ρ') m')
include hD' himg' hfit'

/-- **Where an outer segment of one drawing starts on the rim, one of the other does.** -/
theorem exists_outerTail {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e)
    (ht : D.tail e ∈ roundDisc o ρ) :
    ∃ e', ¬InDisc D' (roundDisc o' ρ') e' ∧ h' (D'.tail e') = h (D.tail e) := by
  obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc hD hL himg
  obtain ⟨co', uo', hrun'⟩ := exists_runsAlong_not_inDisc hD' hL himg'
  have hr := hL.radius_pos.ne'
  have hp : planeProj (L (co e) (uo e 0)) = h (D.tail e) := by
    rw [(hrun.1 e he).2.2 0 ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero]
  have h0 : discFun c r (h (D.tail e)) = 0 := discFun_map_eq_zero hr himg ht
    (notMem_interior_of_not_inDisc hfit he (left_mem_segment ℝ _ _))
  rcases hrun.end_of_rim hL (fun e he s => discFun_chart_nonneg hL himg hfit he) one_ne_zero he
    (s := 0) ⟨le_rfl, zero_le_one⟩ (by rwa [AffineMap.lineMap_apply_zero]) with ⟨h1, -⟩ | ⟨-, hd⟩
  · norm_num at h1
  obtain ⟨e', he', -, hee⟩ := hrun'.exists_tail_of_rim hL
    (fun e he s => discFun_chart_nonneg hL himg' hfit' he) one_ne_zero
    (fun hi => ((mem_interior_iff_discFun hr).1 hi).ne (hp ▸ h0))
    ((congrArg (discFun c r) hp).trans h0) hd
  exact ⟨e', he', hee.trans hp⟩

/-- **Where an outer segment of one drawing stops on the rim, one of the other does.** -/
theorem exists_outerHead {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e)
    (hh : D.head e ∈ roundDisc o ρ) :
    ∃ e', ¬InDisc D' (roundDisc o' ρ') e' ∧ h' (D'.head e') = h (D.head e) := by
  obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc hD hL himg
  obtain ⟨co', uo', hrun'⟩ := exists_runsAlong_not_inDisc hD' hL himg'
  have hr := hL.radius_pos.ne'
  have hp : planeProj (L (co e) (uo e 1)) = h (D.head e) := by
    rw [(hrun.1 e he).2.2 1 ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one]
  have h0 : discFun c r (h (D.head e)) = 0 := discFun_map_eq_zero hr himg hh
    (notMem_interior_of_not_inDisc hfit he (right_mem_segment ℝ _ _))
  rcases hrun.end_of_rim hL (fun e he s => discFun_chart_nonneg hL himg hfit he) one_ne_zero he
    (s := 1) ⟨zero_le_one, le_rfl⟩ (by rwa [AffineMap.lineMap_apply_one]) with ⟨-, hd⟩ | ⟨h1, -⟩
  swap
  · norm_num at h1
  obtain ⟨e', he', -, hee⟩ := hrun'.exists_head_of_rim hL
    (fun e he s => discFun_chart_nonneg hL himg' hfit' he) one_ne_zero
    (fun hi => ((mem_interior_iff_discFun hr).1 hi).ne (hp ▸ h0))
    ((congrArg (discFun c r) hp).trans h0) hd
  exact ⟨e', he', hee.trans hp⟩

end FloerLinks.LocalMaps

end
