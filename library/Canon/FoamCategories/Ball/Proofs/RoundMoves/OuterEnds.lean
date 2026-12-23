/-
Outer segments at the ends of straightened stubs.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.RimStubs
import Canon.Lemmas.FloerLinks.Adapted.RunsSides

/-!
# Outer segments at straightened stubs

Segments that run along a link outside a round disc, on a chart that agrees on the rim with that
of straightened stubs, start where the stubs that lead forwards end and end where the others do.

## Main results

* `FloerLinks.RoundMoves.Straightened.outer_tail_rim`, `outer_head_rim`: ends on the rim.
* `FloerLinks.RoundMoves.Straightened.exists_outer_tail`: a segment starts at each.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.RoundMoves.Straightened

variable {X : DrawnDiagram} {m : ℕ} {U Q V : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ}
  {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hs : Straightened X m U Q V o ρ k)
  {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} (hX : Draws X L h)
  (hV : h '' V = roundDisc c r) (hL : CrossesRim L c r)
  {D : DrawnDiagram} {m₁ : ℕ} (hfit : FitsDisc D (roundDisc o ρ) m₁) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  (hHU : H '' roundDisc o ρ = roundDisc c r)
  (heq : EqOn (k.trans h) H (frontier (roundDisc o ρ))) {co : Fin D.numEdges → Fin n}
  {uo : Fin D.numEdges → ℝ → ℝ}
  (hout : RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H
    (interior (roundDisc c r))ᶜ co uo)

include hs in
omit hX hV hL hfit hHU heq hout in
theorem mem_frontier {z : ℝ × ℝ} (hz : z ∈ roundDisc o ρ)
    (hzi : z ∉ interior (roundDisc o ρ)) : z ∈ frontier (roundDisc o ρ) ∧ discFun o ρ z = 0 := by
  refine ⟨(isCompact_roundDisc o ρ).isClosed.frontier_eq ▸ ⟨hz, hzi⟩, ?_⟩
  exact (mem_roundDisc_iff_discFun.1 hz).antisymm
    (not_lt.1 fun hlt => hzi ((mem_interior_iff_discFun hs.radius_pos.ne').2 hlt))

include hHU hfit hL in
omit hs hX hV heq hout in
/-- The outer segments are placed off the open disc. -/
theorem outer_side {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (1 : ℝ) * discFun c r (H (lineMap (D.tail e) (D.head e) s)) := by
  rw [one_mul]
  exact (discFun_map hL.radius_pos.ne' hHU _).2 (notMem_interior_of_not_inDisc hfit he
    (segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs))

include hs hX hV hL hfit hHU heq hout

/-- An outer segment that starts on the rim starts at a stub that leads forwards. -/
theorem outer_tail_rim {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e)
    (ht : D.tail e ∈ roundDisc o ρ) :
    ∃ x : Stub X U, D.tail e = hs.rimPoint x ∧ x.forwards = true := by
  have hni := notMem_interior_of_not_inDisc hfit he (left_mem_segment ℝ _ _)
  obtain ⟨hfr, h0⟩ := hs.mem_frontier ht hni
  have hP : planeProj (L (co e) (uo e 0)) = h (k (D.tail e)) := by
    rw [(hout.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_zero, ← heq hfr]
    rfl
  obtain ⟨x, hx⟩ := hs.exists_stub_of_rim hX h0 hP
  refine ⟨x, hx, (hs.deriv_pos_iff hX hV hL (hx ▸ hP)).1 ?_⟩
  rcases hout.end_of_rim hL (fun e he s hs' => outer_side hL hfit hHU he hs') one_ne_zero he
    (left_mem_Icc.2 zero_le_one) (by
      rw [AffineMap.lineMap_apply_zero]
      exact discFun_map_eq_zero hL.radius_pos.ne' hHU ht hni) with ⟨h', -⟩ | ⟨-, h'⟩
  · norm_num at h'
  · simpa using h'

/-- An outer segment that ends on the rim ends at a stub that leads backwards. -/
theorem outer_head_rim {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc o ρ) e)
    (ht : D.head e ∈ roundDisc o ρ) :
    ∃ x : Stub X U, D.head e = hs.rimPoint x ∧ x.forwards = false := by
  have hni := notMem_interior_of_not_inDisc hfit he (right_mem_segment ℝ _ _)
  obtain ⟨hfr, h0⟩ := hs.mem_frontier ht hni
  have hP : planeProj (L (co e) (uo e 1)) = h (k (D.head e)) := by
    rw [(hout.1 e he).2.2 1 (right_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_one, ← heq hfr]
    rfl
  obtain ⟨x, hx⟩ := hs.exists_stub_of_rim hX h0 hP
  refine ⟨x, hx, Bool.eq_false_iff.2 fun hf => ?_⟩
  have hd := (hs.deriv_pos_iff hX hV hL (hx ▸ hP)).2 hf
  rcases hout.end_of_rim hL (fun e he s hs' => outer_side hL hfit hHU he hs') one_ne_zero he
    (right_mem_Icc.2 zero_le_one) (by
      rw [AffineMap.lineMap_apply_one]
      exact discFun_map_eq_zero hL.radius_pos.ne' hHU ht hni) with ⟨-, h'⟩ | ⟨h', -⟩
  · rw [one_mul] at h'
    exact lt_asymm hd h'
  · norm_num at h'

/-- An outer segment starts where a stub that leads forwards ends. -/
theorem exists_outer_tail {x : Stub X U} (hx : x.forwards = true) :
    ∃ e, ¬InDisc D (roundDisc o ρ) e ∧ D.tail e = hs.rimPoint x := by
  obtain ⟨i, θ, hP⟩ := hs.exists_over_rimPoint hX x
  have h0 := hs.rimFun_eq_zero hV hL hP
  have hd := (hs.deriv_pos_iff hX hV hL hP).2 hx
  obtain ⟨e, he, -, hHe⟩ := hout.exists_tail_of_rim hL
    (fun e he s hs' => outer_side hL hfit hHU he hs') one_ne_zero
    (i := i) (θ := θ) (fun hi => ((mem_interior_iff_discFun hL.radius_pos.ne').1 hi).ne h0) h0
    (by rwa [one_mul])
  refine ⟨e, he, H.injective ?_⟩
  rw [hHe, hP, ← heq (hs.mem_frontier (hs.rimPoint_mem x) (hs.rimPoint_notMem_interior x)).1]
  rfl

end FloerLinks.RoundMoves.Straightened

end
