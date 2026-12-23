/-
The pieces of strands between the crossings are intervals.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Oriented
import Canon.Lemmas.BarNatan.TanglePicture.Turn
import Canon.Lemmas.Jordan.ArcEnds

/-!
# The ends of a piece of a strand

A piece of a strand between the crossings is an interval.  A connected part of it that comes near
both ends is the whole piece.

## Main results

* `BarNatan.TangleDiagram.Drawing.eq_spread_of_tip`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

namespace HoledDisc

variable {ι : Type} [Fintype ι] (H : HoledDisc ι)

/-- How far a point lies from the surface on a radius of a hole; it grows beyond all bounds near the
centre. -/
def depth (z : ℂ) : ℝ := ∑ i, max 0 (H.radius i / ‖z - H.centre i‖ - 1)

variable {H}

theorem depth_eq_zero {z : ℂ} (hz : z ∈ H.surface) : H.depth z = 0 := by
  refine Finset.sum_eq_zero fun i _ => max_eq_left ?_
  have h := (H.mem_surface_iff.1 hz).2 i
  rwa [sub_nonpos, div_le_one ((H.radius_pos i).trans_le h)]

theorem depth_coord {i : ι} {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ ≤ 1) :
    H.depth (H.coord i w) = ‖w‖⁻¹ - 1 := by
  have hi : ‖H.coord i w - H.centre i‖ = H.radius i * ‖w‖ := by rw [← dist_eq_norm, H.dist_coord]
  rw [depth, Finset.sum_eq_single i (fun j _ hj => max_eq_left ?_) (by simp), hi,
    div_mul_cancel_left₀ (H.radius_pos i).ne', max_eq_right]
  · exact sub_nonneg.2 ((one_le_inv₀ (norm_pos_iff.2 h0)).2 h1)
  · have h := H.radius_lt_of_ne hj (hi.trans_le (mul_le_of_le_one_right (H.radius_pos i).le h1))
    rw [sub_nonpos, div_le_one ((H.radius_pos j).trans h)]
    exact h.le

theorem continuousOn_depth : ContinuousOn H.depth {q | ∀ i, q ≠ H.centre i} :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.sup ((continuousOn_const.div (by fun_prop)
    fun q (hq : ∀ i, q ≠ H.centre i) => norm_ne_zero_iff.2 (sub_ne_zero.2 (hq i))).sub
      continuousOn_const)

/-- A parameter `τ` of an arc of the surface, prolonged along the radii at the ends of the arc. -/
def reach (H : HoledDisc ι) (τ : ℂ → ℝ) (z : ℂ) : ℝ :=
  τ (H.retract z) + (2 * τ (H.retract z) - 1) * H.depth z

section Reach

variable {A : Set ℂ} {τ : ℂ → ℝ} (hτ : MapsTo τ A (Icc 0 1)) (hinj : InjOn τ A)
  (hend : ∀ i w, ‖w‖ = 1 → H.coord i w ∈ A → τ (H.coord i w) = 0 ∨ τ (H.coord i w) = 1)
include hend

theorem reach_cases {z : ℂ} (hz : z ∈ H.spread A) : z ∈ A ∧ H.reach τ z = τ z ∨
    ∃ i w, w ≠ 0 ∧ ‖w‖ < 1 ∧ z = H.coord i w ∧ H.coord i (w / ‖w‖) ∈ A ∧
      (τ (H.coord i (w / ‖w‖)) = 0 ∧ H.reach τ z = 1 - ‖w‖⁻¹ ∨
        τ (H.coord i (w / ‖w‖)) = 1 ∧ H.reach τ z = ‖w‖⁻¹) := by
  by_cases hs : z ∈ H.surface
  · exact .inl ⟨(mem_spread_iff hs).1 hz, by rw [reach, depth_eq_zero hs, retract_eq hs]; ring⟩
  · obtain ⟨i, w, hw, rfl⟩ : ∃ i w, ‖w‖ < 1 ∧ H.coord i w = z := by
      by_contra! h
      exact hs (H.mem_surface_iff_coord.2 ⟨hz.1, h⟩)
    have h0 : w ≠ 0 := fun h0 => hz.2.1 i (by rw [h0, coord, mul_zero, add_zero])
    have h1 : ‖w / ‖w‖‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    have h2 := (coord_mem_spread_iff i h0 hw.le).1 hz
    refine .inr ⟨i, w, h0, hw, rfl, h2, (hend i _ h1 h2).imp (fun h => ⟨h, ?_⟩)
      fun h => ⟨h, ?_⟩⟩ <;>
    · rw [reach, retract_coord i h0 hw.le, h, depth_coord h0 hw.le]
      ring

include hτ hinj in
theorem injOn_reach : InjOn (H.reach τ) (H.spread A) := by
  intro z hz z' hz' h
  obtain ⟨hA, e⟩ | ⟨i, w, h0, h1, rfl, hA, e⟩ := reach_cases hend hz <;>
    obtain ⟨hA', e'⟩ | ⟨j, w', h0', h1', rfl, hA', e'⟩ := reach_cases hend hz'
  · exact hinj hA hA' (by rw [← e, ← e', h])
  · have h2 := (one_lt_inv₀ (norm_pos_iff.2 h0')).2 h1'
    have h3 := hτ hA
    rcases e' with ⟨-, e'⟩ | ⟨-, e'⟩ <;> linarith [h3.1, h3.2]
  · have h2 := (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1
    have h3 := hτ hA'
    rcases e with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith [h3.1, h3.2]
  · have h2 := (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1
    have h2' := (one_lt_inv₀ (norm_pos_iff.2 h0')).2 h1'
    obtain ⟨h3, h4⟩ : τ (H.coord i (w / ‖w‖)) = τ (H.coord j (w' / ‖w'‖)) ∧ ‖w‖⁻¹ = ‖w'‖⁻¹ := by
      rcases e with ⟨e1, e⟩ | ⟨e1, e⟩ <;> rcases e' with ⟨e1', e'⟩ | ⟨e1', e'⟩ <;>
        first | exact ⟨e1.trans e1'.symm, by linarith⟩ | linarith
    have h5 := hinj hA hA' h3
    have h6 : ∀ {w : ℂ}, w ≠ 0 → ∀ i, ‖H.coord i (w / ‖w‖) - H.centre i‖ = H.radius i := by
      intro w h0 i
      rw [← dist_eq_norm, H.dist_coord, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 h0), mul_one]
    obtain rfl : j = i := by
      by_contra hij
      exact ((H.radius_lt_of_ne hij (h6 h0 i).le).trans_eq (h5 ▸ h6 h0' j)).false
    have h7 := H.injective_coord _ h5
    rw [inv_injective h4, div_left_inj' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0'))] at h7
    rw [h7]

omit hend in
theorem continuousOn_reach (h : ContinuousOn τ A) : ContinuousOn (H.reach τ) (H.spread A) := by
  have h1 : ContinuousOn (fun z => τ (H.retract z)) (H.spread A) :=
    h.comp (continuousOn_retract.mono fun _ hz => hz.2.1) fun _ hz => hz.2.2
  exact h1.add (((continuousOn_const.mul h1).sub continuousOn_const).mul
    (continuousOn_depth.mono fun _ hz => hz.2.1))

end Reach

end HoledDisc

namespace TangleDiagram.Drawing

variable {k : ℕ} {T : TangleDiagram k} {P : T.Drawing} {A : Set ℂ}
  {x y : ArcEnd T.Crossing (fun _ => 4) k}

/-- A parameter of a piece of a strand is smallest near the end where it begins. -/
theorem eventually_reach_le {τ : ℂ → ℝ} (hτ : MapsTo τ A (Icc 0 1)) (hinj : InjOn τ A)
    (hend : ∀ i w, ‖w‖ = 1 → P.coord i w ∈ A → τ (P.coord i w) = 0 ∨ τ (P.coord i w) = 1)
    (hx : P.mark x ∈ A) (h0 : τ (P.mark x) = 0) {w : ℂ} (hw : w ∈ P.spread A) :
    ∀ᶠ z in P.tip x, P.reach τ z ≤ P.reach τ w := by
  obtain q | ⟨c, p⟩ := x
  · have h1 : P.mark (.inl q) ∈ sphere (0 : ℂ) 1 := P.range_circleMap_none ▸ P.mark_mem (.inl q)
    have h2 : P.mark (.inl q) ∈ P.surface := P.range_circleMap_subset_surface _ (P.mark_mem _)
    refine eventually_pure.2 ?_
    rw [HoledDisc.reach, HoledDisc.retract_eq h2, h0, HoledDisc.depth_eq_zero h2]
    obtain ⟨hA, e⟩ | ⟨i, w, hw0, hw1, rfl, hA, ⟨e, -⟩ | ⟨-, e⟩⟩ := HoledDisc.reach_cases hend hw
    · linarith [(hτ hA).1]
    · have h3 : ‖w / ‖w‖‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)]
      have h4 := P.closedBall_subset i ((P.coord_mem_closedBall i).2 h3)
      rw [hinj hA hx (e.trans h0.symm), mem_ball, mem_sphere.1 h1] at h4
      exact absurd h4 (lt_irrefl _)
    · linarith [inv_pos.2 (norm_pos_iff.2 hw0)]
  · have h1 : P.mark (.inr ⟨c, p⟩) = P.coord c (Circle.exp (markAngle 4 p)) :=
      (mark_eq_point p).trans (P.point_eq_coord c _)
    refine eventually_map.2 ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos,
      tendsto_inv_nhdsGT_zero.eventually_ge_atTop (1 - P.reach τ w)] with r hr hr'
    have h2 : ‖(r * Circle.exp (markAngle 4 p) : ℂ)‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have h3 : (r * Circle.exp (markAngle 4 p) : ℂ) ≠ 0 := norm_pos_iff.1 (hr.1.trans_eq h2.symm)
    rw [HoledDisc.reach, HoledDisc.retract_coord c h3 (h2.trans_le hr.2), h2,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.1.ne'), ← h1, h0,
      HoledDisc.depth_coord h3 (h2.trans_le hr.2), h2]
    linarith

/-- **A connected part of a piece of a strand that comes near both ends is the whole piece.** -/
theorem eq_spread_of_tip (hA : A ∈ P.arcs) (h : IsArc A (P.mark x) (P.mark y)) {S : Set ℂ}
    (hS : IsPreconnected S) (hSA : S ⊆ P.spread A) (hx : ∃ᶠ z in P.tip x, z ∈ S)
    (hy : ∃ᶠ z in P.tip y, z ∈ S) : S = P.spread A := by
  have hmem : ∀ i w, ‖w‖ = 1 → P.coord i w ∈ A →
      P.coord i w = P.mark x ∨ P.coord i w = P.mark y := by
    intro i w hw hwA
    obtain ⟨z, -, hz⟩ := P.exists_mark_eq hA (c := some i) hwA (by
      rw [P.range_circleMap_some, mem_sphere, P.dist_coord, hw, mul_one])
    obtain ⟨z', B, hB, hB', -⟩ := P.exists_partner z
    obtain rfl := P.disjoint_arcs.elim_set hA hB _ (hz ▸ hwA) hB'.left_mem
    exact hz ▸ hB'.left_eq_or h
  refine hSA.antisymm fun w hw => ?_
  obtain ⟨γ, hγ, hi, rfl, h0, h1⟩ := h
  let τ := Function.invFunOn γ (Icc 0 1)
  have hτγ : LeftInvOn τ γ (Icc 0 1) := hi.leftInvOn_invFunOn
  have hcont : ContinuousOn τ (γ '' Icc 0 1) := continuousOn_invFunOn isCompact_Icc hγ hi
  have hmaps : MapsTo τ (γ '' Icc 0 1) (Icc 0 1) := (surjOn_image γ _).mapsTo_invFunOn
  have hinj : InjOn τ (γ '' Icc 0 1) := hτγ.rightInvOn_image.injOn
  have hτ0 : τ (γ 0) = 0 := hτγ (left_mem_Icc.2 zero_le_one)
  have hτ1 : τ (γ 1) = 1 := hτγ (right_mem_Icc.2 zero_le_one)
  have hend : ∀ i w, ‖w‖ = 1 → P.coord i w ∈ γ '' Icc 0 1 →
      τ (P.coord i w) = 0 ∨ τ (P.coord i w) = 1 := fun i w hw hwA =>
    (hmem i w hw hwA).imp (fun e => by rw [e, ← h0, hτ0]) fun e => by rw [e, ← h1, hτ1]
  obtain ⟨a, haS, ha⟩ := (hx.and_eventually (eventually_reach_le hmaps hinj hend
    (h0 ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)) (h0 ▸ hτ0) hw)).exists
  obtain ⟨b, hbS, hb⟩ := (hy.and_eventually (eventually_reach_le (τ := fun z => 1 - τ z)
    (fun z hz => ⟨by linarith [(hmaps hz).2], by linarith [(hmaps hz).1]⟩)
    (fun z hz z' hz' e => hinj hz hz' (by linarith))
    (fun i w hw hwA => (hend i w hw hwA).symm.imp (fun e => by rw [e, sub_self]) fun e => by
      rw [e, sub_zero])
    (h1 ▸ mem_image_of_mem γ (right_mem_Icc.2 zero_le_one)) (by rw [← h1, hτ1, sub_self])
    hw)).exists
  have hb' : P.reach τ w ≤ P.reach τ b := by
    simp only [HoledDisc.reach] at hb ⊢
    linarith
  obtain ⟨z, hz, e⟩ := (hS.image _ ((HoledDisc.continuousOn_reach hcont).mono hSA)).ordConnected.out
    (mem_image_of_mem _ haS) (mem_image_of_mem _ hbS) ⟨ha, hb'⟩
  rwa [← HoledDisc.injOn_reach hmaps hinj hend (hSA hz) hw e]

end TangleDiagram.Drawing

end BarNatan
