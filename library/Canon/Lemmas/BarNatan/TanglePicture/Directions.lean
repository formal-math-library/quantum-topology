/-
Oriented tangle diagrams have records.
-/
import Canon.Lemmas.BarNatan.TanglePicture.OrientedIso
import Canon.Lemmas.BarNatan.TanglePicture.Tip

/-!
# The record of an oriented tangle diagram

A record of a tangle diagram is completed to a record of the oriented diagram by the directions of
its strands at the marked points and by the regions on the left of the closed strands.

## Main results

* `BarNatan.OrientedTanglePicture.exists_draws_of_picture`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

variable {s : List Bool}

namespace TangleDiagram.Drawing

/-- The points of a strand near an end of a piece lie on the piece. -/
theorem eventually_tip_mem_spread {k : ℕ} {T : TangleDiagram k} {P : T.Drawing} {A : Set ℂ}
    (hA : A ∈ P.arcs) {x : ArcEnd T.Crossing (fun _ => 4) k} (hx : P.mark x ∈ A) :
    ∀ᶠ z in P.tip x, z ∈ P.spread A := by
  obtain q | ⟨c, p⟩ := x
  · exact eventually_pure.2
      (HoledDisc.subset_spread ((subset_sUnion_of_mem hA).trans P.sUnion_arcs_subset) hx)
  · refine eventually_map.2 ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
    have h2 : ‖(r * Circle.exp (markAngle 4 p) : ℂ)‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    rwa [HoledDisc.coord_mem_spread_iff c (norm_pos_iff.1 (hr.1.trans_eq h2.symm))
      (h2.trans_le hr.2), h2, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.1.ne'),
      ← P.point_eq_coord, ← mark_eq_point]

variable {T : TangleDiagram s.length} {P : T.Drawing} {D : OrientedTanglePicture s}

theorem tip_dichotomy (hD : P.picture = D.toTanglePicture)
    (x : ArcEnd T.Crossing (fun _ => 4) s.length) :
    (∀ᶠ z in P.tip x, z ∈ D.starts) ∨ ∀ᶠ z in P.tip x, z ∉ D.starts := by
  obtain q | ⟨c, p⟩ := x
  · exact (em _).imp eventually_pure.2 eventually_pure.2
  · exact (tip_opp hD c p).imp And.left And.left

/-- A piece of a strand that is not closed runs away from one of its two ends. -/
theorem tip_pair (hD : P.picture = D.toTanglePicture) {A : Set ℂ} (hA : A ∈ P.arcs)
    {x y : ArcEnd T.Crossing (fun _ => 4) s.length} (h : IsArc A (P.mark x) (P.mark y)) :
    (∀ᶠ z in P.tip y, z ∈ D.starts) ↔ ¬∀ᶠ z in P.tip x, z ∈ D.starts := by
  have hxA := eventually_tip_mem_spread hA h.left_mem
  have hyA := eventually_tip_mem_spread hA h.right_mem
  have hp : P.spread A ∈ D.pieces := hD ▸ ⟨_, connectedComponentIn_of_mem_arcs hA
    (HoledDisc.subset_spread ((subset_sUnion_of_mem hA).trans P.sUnion_arcs_subset) h.left_mem)⟩
  have hJ : ¬IsJordanCurve (P.spread A) := fun hJ => by
    obtain ⟨L, R, hN⟩ := P.isRecord
    obtain ⟨l, hl⟩ := exists_loop hN (hD ▸ hp) hJ
    obtain ⟨hB, hBJ⟩ := hN.closed_arcs.mapsTo (mem_univ l)
    rw [← HoledDisc.spread_eq (ArcPicture.subset_inner_of_isJordanCurve hB hBJ)] at hl
    have e := HoledDisc.injOn_spread ((subset_sUnion_of_mem hB).trans P.sUnion_arcs_subset)
      ((subset_sUnion_of_mem hA).trans P.sUnion_arcs_subset) hl
    exact hBJ.not_isArc _ _ (e ▸ h)
  obtain ⟨h1, h2⟩ := (D.closed_or_directed _ hp).resolve_left hJ
  rcases tip_dichotomy hD x with hx | hx <;> rcases tip_dichotomy hD y with hy | hy
  · have e := eq_spread_of_tip hA h h1.isPreconnected inter_subset_left (hxA.and hx).frequently
      (hyA.and hy).frequently
    obtain ⟨z, hz⟩ := h2.nonempty
    exact absurd (e.symm.subset hz.1).2 hz.2
  · exact iff_of_false (not_eventually.2 hy.frequently) (not_not.2 hx)
  · exact iff_of_true hy (not_eventually.2 hx.frequently)
  · have e := eq_spread_of_tip hA h h2.isPreconnected sdiff_subset (hxA.and hx).frequently
      (hyA.and hy).frequently
    obtain ⟨z, hz⟩ := h1.nonempty
    exact absurd hz.2 (e.symm.subset hz.1).2

/-- The ends of an oriented tangle diagram are directed as its string says. -/
theorem mark_mem_starts_iff (hD : P.picture = D.toTanglePicture) (q : Fin s.length) :
    P.mark (.inl q) ∈ D.starts ↔ s.get q := by
  obtain ⟨δ, hδ⟩ := P.exists_hasCollar
  obtain ⟨θ, hθ, h⟩ := D.exists_ends
  have hP : ∀ θ, P.point none θ = Circle.exp θ := fun θ => by
    simp [HoledDisc.point, P.isCollared.start_none]
  have hσ : ∀ q, ∃ p, θ q = markAngle s.length p := fun q => by
    have h1 : (Circle.exp (θ q) : ℂ) ∈ P.curve ∩ sphere 0 1 :=
      ⟨(congrArg TanglePicture.curve hD).symm.subset (h q).2.1, by simp⟩
    rw [curve_inter_sphere hδ] at h1
    obtain ⟨p, hp⟩ := h1
    exact ⟨p, P.injOn_point none (Ioo_subset_Ico_self (h q).1)
      (Ioo_subset_Ico_self (markAngle_mem p)) (by rw [hP, hP]; exact hp.symm)⟩
  choose σ hσ using hσ
  have hσm : StrictMono σ := fun p q hpq => by
    have h2 := hθ hpq
    rw [hσ, hσ] at h2
    exact (strictMono_markAngle _).lt_iff_lt.1 h2
  have h3 : P.mark (.inl q) = Circle.exp (θ q) := by
    rw [hσ, le_antisymm hσm.apply_le hσm.le_apply, ← hP]
    exact congrArg (P.point none) (P.isCollared.angle_eq none q)
  rw [h3, (h q).2.2]

end TangleDiagram.Drawing

/-- **A record of an oriented tangle diagram without its directions is completed** by the directions
of the strands at the marked points and by the regions on the left of the closed strands. -/
theorem OrientedTanglePicture.exists_draws_of_picture {T : TangleDiagram s.length} {P : T.Drawing}
    {D : OrientedTanglePicture s} (hD : P.picture = D.toTanglePicture) :
    ∃ T' : OrientedTangleDiagram s, T'.Draws D := by
  classical
  obtain ⟨L, R, h⟩ := P.isRecord
  have hleft : ∀ l, ∃ r ∈ T.sides l, R r ⊆ inside (L l) ↔ L l ∈ D.counterclockwise := fun l => by
    obtain ⟨a, b, hs, ha, hb⟩ : ∃ a b, T.sides l = s(a, b) ∧ _ := h.exists_sides l
    by_cases hl : L l ∈ D.counterclockwise
    · exact ⟨a, hs ▸ Sym2.mem_mk_left a b, iff_of_true ha hl⟩
    · exact ⟨b, hs ▸ Sym2.mem_mk_right a b, iff_of_false hb hl⟩
  choose left hmem hin using hleft
  refine ⟨⟨T, fun x => decide (∀ᶠ z in P.tip x, z ∈ D.starts), fun x => ?_, fun c p => ?_,
    fun q => ?_, left, hmem⟩, P, hD, fun x => decide_eq_true_iff, L, R, h, hin⟩
  · obtain ⟨A, hA, hAx⟩ := h.pair x
    rw [← decide_not, decide_eq_decide]
    exact TangleDiagram.Drawing.tip_pair hD hA hAx
  · rw [← decide_not, decide_eq_decide]
    rcases TangleDiagram.Drawing.tip_opp hD c p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_false (not_eventually.2 h2.frequently) (not_not.2 h1)
    · exact iff_of_true h2 (not_eventually.2 h1.frequently)
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact eventually_pure.trans (TangleDiagram.Drawing.mark_mem_starts_iff hD q)

end BarNatan
