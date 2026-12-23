import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgePlaces
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Outside

/-!
# The parts of a dual graph outside the square across an edge

Outside the square across an erased edge the straight dual graph has one interval of each other
edge, round its middle, and none of the edge across.

## Main results

* `BordismPresentation.StringNets.IsEdgePlaces.middle_mem_of_isOutside`: each interval is of
  another edge, round its middle.
* `BordismPresentation.StringNets.IsEdgePlaces.existsUnique_isOutside`: there is exactly one.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {d : D}
  {P : DualPlaces M} {h : ℂ → S} {Lp Lm : ℂ →ᵃ[ℝ] ℂ}
  (o : _root_.StringNet.Orientation M) (X : E → C)
  (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)
  (H : IsEdgePlaces Δ d P h Lp Lm)
include H

/-- **An interval outside is of another edge and holds its middle.** -/
theorem IsEdgePlaces.middle_mem_of_isOutside
    {p : Fin (P.dualGraph Δ o X ψ).numEdges × ℝ × ℝ}
    (hp : IsOutside (P.dualGraph Δ o X ψ).toGraphData h unitSquare p) :
    (edgeNumber M).symm p.1 ≠ M.edge d ∧ (1 / 2 : ℝ) ∈ Ioo p.2.1 p.2.2 := by
  obtain ⟨i, a, b⟩ := p
  obtain ⟨ha, hb, hab, hno⟩ := hp
  simp only at *
  obtain ⟨ha0, ha1⟩ := breaks_subset _ _ _ _ ha
  obtain ⟨hb0, hb1⟩ := breaks_subset _ _ _ _ hb
  set y := positiveDart o ((edgeNumber M).symm i) with hy
  have hin : ∀ t ∈ Ioo a b, P.crossPath Δ y t ∉ h '' unitSquare := fun t ht => (hno t ht).2
  have hbr : ∀ {t : ℝ}, t ∈ breaks (P.dualGraph Δ o X ψ).toGraphData h unitSquare i →
      t ∈ Ioo (0 : ℝ) 1 → P.crossPath Δ y t ∈ h '' unitSquare := fun ht ht' =>
    image_mono isPiece_unitSquare.frontier_subset (mem_of_mem_breaks ht ht')
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  refine ⟨fun he => ?_, ?_, ?_⟩
  · rcases (M.edge_eq_iff d y).1 (by rw [hy, (positiveDart_spec o _).1, he]) with h1 | h1
    · exact hin x ⟨hax, hxb⟩ (h1 ▸ H.crossPath_mem ⟨ha0.trans hax.le, hxb.le.trans hb1⟩)
    · refine hin x ⟨hax, hxb⟩ ?_
      rw [h1, P.crossPath_flip]
      exact H.crossPath_mem ⟨by linarith, by linarith⟩
  · by_contra hlt
    rw [not_lt] at hlt
    have hm := hbr ha ⟨by linarith, hab.trans_le hb1⟩
    rw [show P.crossPath Δ y a = P.crossPath Δ (M.flip y) (1 - a) by
      rw [P.crossPath_flip, sub_sub_cancel]] at hm
    refine hin x ⟨hax, hxb⟩ ?_
    rw [show P.crossPath Δ y x = P.crossPath Δ (M.flip y) (1 - x) by
      rw [P.crossPath_flip, sub_sub_cancel]]
    exact H.crossPath_mem_of_le (by linarith) (by linarith) (by linarith) hm
  · by_contra hlt
    rw [not_lt] at hlt
    exact hin x ⟨hax, hxb⟩ (H.crossPath_mem_of_le (ha0.trans hax.le) hxb.le hlt
      (hbr hb ⟨ha0.trans_lt hab, by linarith⟩))

variable [T2Space S] {L : List (Leg C)}

/-- **One interval outside on every other edge.** -/
theorem IsEdgePlaces.existsUnique_isOutside
    (hP : HasLegs (P.dualGraph Δ o X ψ).toGraphData h unitSquare L) {e : E} (he : e ≠ M.edge d) :
    ∃! p, IsOutside (P.dualGraph Δ o X ψ).toGraphData h unitSquare p ∧ p.1 = edgeNumber M e := by
  obtain ⟨a, b, hp, -⟩ := exists_outside_mem H.disc isPiece_unitSquare hP (e := edgeNumber M e)
    (x := 1 / 2) ⟨by norm_num, by norm_num⟩ (fun hm => by
      have hm' : P.crossPath Δ (positiveDart o ((edgeNumber M).symm (edgeNumber M e))) (1 / 2) ∈
        h '' unitSquare := hm
      rw [DualPlaces.crossPath, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Equiv.symm_apply_apply] at hm'
      refine he ((positiveDart_spec o e).1.symm.trans ?_)
      rcases H.eq_of_crossing_mem hm' with h1 | h1 <;> rw [h1]
      exact M.edge_flip_eq d)
  refine ⟨_, ⟨hp, rfl⟩, ?_⟩
  rintro q ⟨hq, hq1⟩
  exact hq.eq_of_lt hp hq1 (H.middle_mem_of_isOutside o X ψ hq).2
    (H.middle_mem_of_isOutside o X ψ hp).2

end BordismPresentation.StringNets
