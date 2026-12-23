/-
The boundary of a cone as two nodes and four discs.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.NodeCoord
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.ShiftCut

/-!
# The six pieces of the boundary of a cone

The cut and the circles of the four slots part the boundary of a cone into six discs: the nodes
of all four slots on either side and the discs of the slots.  The coordinates of a node for fewer
slots are the same map on more of the plane; over the disc of a slot the two sides differ by the
reflection in the cut.

## Main definitions

* `Canon.CraneYetter.piecePoint`: the pieces in their charts.

## Main results

* `Canon.CraneYetter.bijOn_nodeCoord_half`: a node without slots is a half;
* `Canon.CraneYetter.usedNodeCoord_conj`: the two sides over a disc;
* `Canon.CraneYetter.piecePoint_eq_iff`: two pieces meet in their circles;
* `Canon.CraneYetter.node_cases`: what a node meets on its circle;
* `Canon.CraneYetter.exists_chartGlue`, `exists_pieceMap`: families given piece by piece glue.
-/

open Set Function Metric
open unitInterval

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

private abbrev Ball : Type := closedBall (0 : ℂ) 1

theorem slotShare_empty (x : ℝ) : slotShare ∅ x = 1 := by simp [slotShare, slotHeight]

theorem nodePatch_subset (S : Finset (Fin 4)) : nodePatch S ⊆ nodePatch ∅ := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := mem_nodePatch_iff.1 hp
  refine mem_nodePatch_iff.2 ⟨h1, le_trans ?_ h2, h3⟩
  rw [slotDepth, slotShare_empty, mul_one]
  linarith [slotDepth_le_capHalf S p.1]

/-- On its node the coordinate does not see the slots. -/
theorem usedNodeCoord_eq {S : Finset (Fin 4)} {p : ℝ × ℝ} (hp : p ∈ nodePatch S) (b : Bool) :
    usedNodeCoord S b p = usedNodeCoord ∅ b p := by
  obtain ⟨x, y⟩ := p
  simp only [usedNodeCoord, nodeEnd_of_mem hp, nodeEnd_of_mem (nodePatch_subset S hp)]

/-- The boundary less no disc, on a side of the cut, is that half. -/
theorem sideHoles_empty (b : Bool) : sideHoles ∅ b = coneHalf b := by
  ext u
  simp only [sideHoles, slotHoles, Finset.notMem_empty, false_imp_iff, implies_true, and_true,
    mem_ofPred_eq]
  have key : u ∈ coneBoundaryModel false →
      ((u.2 = -1 → 40 / 3 * capCentre (3 / 40 * u.1.re) (24 + u.2 / 16) =
        40 / 3 * capMiddle (3 / 40 * u.1.re)) ∧
      (u.2 ≠ -1 → ∃ c ∈ Ioc (-1 : ℝ) 0,
        40 / 3 * capCentre (3 / 40 * u.1.re) (24 + u.2 / 16) = c * |u.1.im|)) := by
    intro hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, capCentre, if_pos (by norm_num)]
    obtain ⟨hn, hs⟩ := mem_cone_cases hu
    have hs := hs.resolve_left h
    have hn' : ‖u.1‖ < 1 / 2 := lt_of_le_of_ne hn fun e => h (by rw [hs, e]; norm_num)
    set x := 3 / 40 * u.1.re
    have hx : |x| < 3 / 80 := by
      have := Complex.abs_re_le_norm u.1
      rw [show x = 3 / 40 * u.1.re from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
      linarith
    have hy : ¬24 + u.2 / 16 ≤ 383 / 16 := by linarith
    have hR : coneRadiusAt (24 + u.2 / 16) = 3 / 40 * ‖u.1‖ := by
      rw [coneRadiusAt, hs, max_eq_right] <;> linarith [norm_nonneg u.1]
    have hroot : √(coneRadiusAt (24 + u.2 / 16) ^ 2 - x ^ 2) = 3 / 40 * |u.1.im| := by
      rw [hR, ← Real.sqrt_sq (show 0 ≤ 3 / 40 * |u.1.im| by positivity)]
      congr 1
      rw [mul_pow, mul_pow, mul_pow, Complex.sq_norm, Complex.normSq_apply, sq_abs]
      ring
    refine ⟨capMiddle x / capHalf x, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ (capHalf_pos hx)]
      linarith [neg_capMiddle_lt hx]
    · exact div_nonpos_of_nonpos_of_nonneg (capMiddle_nonpos x) (capHalf_nonneg x)
    · rw [capCentre, if_neg hy, capShare, if_neg hy, hroot]
      ring
  cases b <;> simp only [coneHalf, cond_true, cond_false, upperHalf, lowerHalf, mem_ofPred_eq,
    sideSign] <;> refine and_congr_right fun hu => ?_ <;>
    obtain ⟨k1, k2⟩ := key hu <;> by_cases h : u.2 = -1
  · have e := k1 h
    rw [h] at e
    simp [h, e]
  · obtain ⟨c, ⟨c1, c2⟩, hc⟩ := k2 h
    simp only [h, false_and, ne_eq, not_false_iff, true_and, false_or, hc]
    constructor <;> intro h' <;>
      cases abs_cases u.1.im <;> nlinarith [abs_nonneg u.1.im]
  · have e := k1 h
    rw [h] at e
    simp [h, e]
  · obtain ⟨c, ⟨c1, c2⟩, hc⟩ := k2 h
    simp only [h, false_and, ne_eq, not_false_iff, true_and, false_or, hc]
    constructor <;> intro h' <;>
      cases abs_cases u.1.im <;> nlinarith [abs_nonneg u.1.im]

/-- **The node without slots is a half** of the boundary. -/
theorem bijOn_nodeCoord_half (b : Bool) :
    BijOn (usedNodeCoord ∅ b) (nodePatch ∅) (coneHalf b) :=
  sideHoles_empty b ▸ bijOn_usedNodeCoord ∅ b

theorem coneHalf_subset (b : Bool) : coneHalf b ⊆ coneBoundaryModel false := by
  cases b <;> exact fun _ h => h.1

theorem sideHoles_eq_inter (S : Finset (Fin 4)) (b : Bool) :
    sideHoles S b = coneHalf b ∩ slotHoles S := by
  ext u
  simp only [← sideHoles_empty, sideHoles, slotHoles, mem_inter_iff, mem_ofPred_eq,
    Finset.notMem_empty, false_imp_iff, implies_true, and_true]
  tauto

theorem strandPlace_near (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    |3 / 40 * (slotPoint m e).re - (strandPlace m).1| ≤ tubeRadius := by
  rw [show 3 / 40 * (slotPoint m e).re - (strandPlace m).1 = tubeRadius * e.re by
    simp [slotPoint]; ring, abs_mul, abs_of_pos (by norm_num [tubeRadius])]
  exact mul_le_of_le_one_right (by norm_num [tubeRadius]) ((Complex.abs_re_le_norm e).trans he)

/-- In the disc of a slot the halves are those of the disc. -/
theorem slotPoint_mem_half_iff (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) (b : Bool) :
    (slotPoint m e, (-1 : ℝ)) ∈ coneHalf b ↔ 0 ≤ sideSign b * e.im := by
  have h := capMiddle_strand m (strandPlace_near m he)
  have hi : (slotPoint m e).im = 40 / 3 * ((strandPlace m).2 + tubeRadius * e.im) := rfl
  cases b <;> simp only [coneHalf, cond_true, cond_false, upperHalf, lowerHalf, mem_ofPred_eq,
    (slotPoint_mem m he).2, true_and, ne_eq, not_true, false_and, or_false, h, hi, sideSign] <;>
    constructor <;> intro h' <;> simp only [tubeRadius] at * <;> linarith

/-- **Over the disc of a slot** the two sides differ by the reflection in the cut. -/
theorem usedNodeCoord_conj {p : ℝ × ℝ} (hp : p ∈ nodePatch ∅) {m : Fin 4} {e : ℂ} (he : ‖e‖ ≤ 1)
    {b : Bool} (h : usedNodeCoord ∅ b p = (slotPoint m e, -1)) :
    usedNodeCoord ∅ (!b) p = (slotPoint m (starRingEnd ℂ e), -1) := by
  obtain ⟨x, y⟩ := p
  have h1 := congrArg (fun u : ℂ × ℝ => u.1.re) h
  have h2 := congrArg (fun u : ℂ × ℝ => u.1.im) h
  have h3 := congrArg Prod.snd h
  simp only [usedNodeCoord, slotPoint] at h1 h2 h3
  have hy : y ≤ 383 / 16 := by linarith [le_max_right (383 / 16 : ℝ) y]
  have hx : |x - (strandPlace m).1| ≤ tubeRadius := by
    have := strandPlace_near m he
    rw [show 3 / 40 * (slotPoint m e).re = x by simp only [slotPoint]; linarith] at this
    exact this
  obtain ⟨hx', hwf⟩ := column_bounds m hx
  have hmid := capMiddle_strand m hx
  have hi := (abs_le.1 ((Complex.abs_im_le_norm e).trans he))
  have hC : capCentre x y = (strandPlace m).2 := by rw [capCentre, if_pos hy, hmid]
  have hend : nodeEnd ∅ b x y - capCentre x y = tubeRadius * e.im := by rw [hC]; linarith
  rw [nodeEnd_of_mem hp, add_sub_cancel_left] at hend
  have hlow : capLow x y ≤ tubeRadius := by
    have h0 := capLow_nonneg x y
    have := capLow_le_capHigh x y
    simp only [tubeRadius] at hend ⊢
    cases b <;> simp only [sideSign, cond_true, cond_false] at hend <;> linarith [hi.1, hi.2]
  have heq : capHigh x y = capLow x y := by
    have hs : capShare x y ≤ 1 / 2 := by
      by_contra hs
      have : 1 / 100 * (1 / 2) ≤ capLow x y := by
        rw [capLow]; gcongr; exact (not_le.1 hs).le
      simp only [tubeRadius] at *
      linarith
    rw [capHigh, if_pos hy, max_eq_left (by linarith), mul_zero, sub_zero]
  refine Prod.ext (Complex.ext ?_ ?_) h3
  · simp only [usedNodeCoord, slotPoint, Complex.conj_re]; exact h1
  · simp only [usedNodeCoord, slotPoint, Complex.conj_im]
    rw [nodeEnd_of_mem hp, hC]
    cases b <;> simp only [sideSign, cond_true, cond_false, Bool.not_true, Bool.not_false, heq]
      at hend ⊢ <;> linarith

/-- The pieces in their charts: the node of all slots on either side and the discs of the
slots. -/
def pieceChart : Bool ⊕ Fin 4 → ℂ → ℂ × ℝ
  | .inl b, z => usedNodeCoord Finset.univ b (nodeChart Finset.univ z)
  | .inr m, z => (slotPoint m z, -1)

/-- The pieces as sets. -/
def pieceSet : Bool ⊕ Fin 4 → Set (ℂ × ℝ)
  | .inl b => sideHoles Finset.univ b
  | .inr m => slotDisc m

theorem bijOn_pieceChart (i : Bool ⊕ Fin 4) :
    BijOn (pieceChart i) (closedBall 0 1) (pieceSet i) := by
  rcases i with b | m
  · exact (bijOn_usedNodeCoord _ b).comp (bijOn_nodeChart _)
  · refine ⟨fun e he => mem_slotDisc_iff.2 ⟨e, mem_closedBall_zero_iff.1 he, rfl⟩,
      fun a _ b _ h => slotPoint_injective m (Prod.ext_iff.1 h).1, fun x hx => ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_slotDisc_iff.1 hx
    exact ⟨e, mem_closedBall_zero_iff.2 he, rfl⟩

theorem pieceSet_subset : ∀ i, pieceSet i ⊆ coneBoundaryModel false
  | .inl _ => fun _ hx => hx.1.1
  | .inr _ => fun _ hx => slotDisc_mem_cone hx

theorem continuous_usedNodeCoord (S : Finset (Fin 4)) (b : Bool) :
    Continuous (usedNodeCoord S b) := by
  have he : Continuous fun p : ℝ × ℝ => nodeEnd S b p.1 p.2 := by
    cases b
    · exact continuous_capCentre.sub ((continuous_slotHeight S).max continuous_capLow)
    · exact continuous_capCentre.add ((continuous_slotHeight S).max continuous_capHigh)
  have hu : Continuous fun p : ℝ × ℝ => ((40 / 3 * p.1 : ℝ) : ℂ) +
      ((40 / 3 * nodeEnd S b p.1 p.2 : ℝ) : ℂ) * Complex.I := by fun_prop
  have hv : Continuous fun p : ℝ × ℝ => 16 * (max (383 / 16) p.2 - 24) := by fun_prop
  exact (hu.prodMk hv).congr fun p =>
    Prod.ext (Complex.ext (by simp [usedNodeCoord]) (by simp [usedNodeCoord])) rfl

theorem continuous_pieceChart (i : Bool ⊕ Fin 4) : Continuous (pieceChart i) := by
  rcases i with b | m
  · exact (continuous_usedNodeCoord _ b).comp (continuous_nodeChart _)
  · exact continuous_slotPoint m

/-- A point of a piece on the boundary. -/
def piecePoint (q : (Bool ⊕ Fin 4) × Ball) : Shell :=
  ⟨pieceChart q.1 q.2, pieceSet_subset _ ((bijOn_pieceChart q.1).mapsTo q.2.2)⟩

theorem continuous_piecePoint : Continuous piecePoint :=
  (continuous_prod_of_discrete_left.2 fun i =>
    (continuous_pieceChart i).comp continuous_subtype_val).subtype_mk _

theorem exists_piecePoint {i : Bool ⊕ Fin 4} {x : Shell} (hx : (x : ℂ × ℝ) ∈ pieceSet i) :
    ∃ z, piecePoint (i, z) = x := by
  obtain ⟨z, hz, e⟩ := (bijOn_pieceChart i).surjOn hx
  exact ⟨⟨z, hz⟩, Subtype.ext e⟩

theorem piecePoint_mem (i : Bool ⊕ Fin 4) (z : Ball) : (piecePoint (i, z) : ℂ × ℝ) ∈ pieceSet i :=
  (bijOn_pieceChart i).mapsTo z.2

theorem piecePoint_inj {i : Bool ⊕ Fin 4} {z w : Ball}
    (h : piecePoint (i, z) = piecePoint (i, w)) : z = w :=
  Subtype.ext ((bijOn_pieceChart i).injOn z.2 w.2 (congrArg Subtype.val h))

theorem surjective_piecePoint : Surjective piecePoint := fun x => by
  by_cases hd : ∃ m, (x : ℂ × ℝ) ∈ slotOpenDisc m
  · obtain ⟨m, hm⟩ := hd
    obtain ⟨z, hz⟩ := exists_piecePoint (i := .inr m) (slotOpenDisc_subset m hm)
    exact ⟨_, hz⟩
  · rcases (sideHoles_union Finset.univ).symm.subset
      (show (x : ℂ × ℝ) ∈ slotHoles Finset.univ from ⟨x.2, fun m _ hm => hd ⟨m, hm⟩⟩) with h | h
    · obtain ⟨z, hz⟩ := exists_piecePoint (i := .inl true) h
      exact ⟨_, hz⟩
    · obtain ⟨z, hz⟩ := exists_piecePoint (i := .inl false) h
      exact ⟨_, hz⟩

/-- A point of a node in its chart. -/
def nodeShellPoint (S : Finset (Fin 4)) (b : Bool) (z : ℂ) : ℂ × ℝ :=
  usedNodeCoord S b (nodeChart S z)

theorem nodeShellPoint_mem {S : Finset (Fin 4)} (b : Bool) (z : Ball) :
    nodeShellPoint S b z ∈ sideHoles S b :=
  ((bijOn_usedNodeCoord S b).comp (bijOn_nodeChart S)).mapsTo z.2

/-- A point of the plane is in a node exactly when it is off the open discs of its slots. -/
theorem mem_nodePatch_iff_holes {S : Finset (Fin 4)} {p : ℝ × ℝ} (hp : p ∈ nodePatch ∅)
    (b : Bool) : p ∈ nodePatch S ↔ usedNodeCoord ∅ b p ∈ slotHoles S := by
  refine ⟨fun h => usedNodeCoord_eq h b ▸ ((bijOn_usedNodeCoord S b).mapsTo h).1, fun h => ?_⟩
  obtain ⟨q, hq, e⟩ := (bijOn_usedNodeCoord S b).surjOn (show usedNodeCoord ∅ b p ∈ sideHoles S b by
    rw [sideHoles_eq_inter]; exact ⟨(bijOn_nodeCoord_half b).mapsTo hp, h⟩)
  rw [usedNodeCoord_eq hq] at e
  rwa [← (bijOn_nodeCoord_half b).injOn (nodePatch_subset S hq) hp e]

/-- The circle of a node: where the other side or a disc meets it. -/
theorem norm_eq_one_of_node {S : Finset (Fin 4)} {b : Bool} {z : Ball}
    (h : nodeShellPoint S b z ∈ coneHalf (!b) ∨
      ∃ m ∈ S, nodeShellPoint S b z ∈ slotDisc m) : ‖(z : ℂ)‖ = 1 := by
  set p := nodeChart S z with hp
  have hmem : p ∈ nodePatch S := (bijOn_nodeChart _).mapsTo z.2
  refine (mem_closedBall_zero_iff.1 z.2).antisymm (not_lt.1 fun hz => ?_)
  obtain ⟨h1, h2, h3⟩ : p ∈ {p : ℝ × ℝ | |p.1| < 3 / 80 ∧
      383 / 16 - slotDepth S p.1 < p.2 ∧
        p.2 < 383 / 16 + 5 / 6 * (3 / 80 - |p.1|)} := by
    rw [← nodeChart_image_ball]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 hz)
  rcases h with h | ⟨m, hmS, hm⟩
  · obtain ⟨q, hq, e⟩ := (bijOn_usedNodeCoord S (!b)).surjOn (show
      nodeShellPoint S b z ∈ sideHoles S (!b) by
        rw [sideHoles_eq_inter]; exact ⟨h, (nodeShellPoint_mem b z).1⟩)
    have h0 : capLow p.1 p.2 = 0 := by
      cases b
      · obtain ⟨e', h0⟩ := (usedNodeCoord_eq_iff hq hmem).1 e
        rwa [e'] at h0
      · exact ((usedNodeCoord_eq_iff hmem hq).1 e.symm).2
    refine h0.not_gt ((capLow_pos_iff _ _).2 ⟨h1, ?_, h3⟩)
    linarith [slotDepth_le_capHalf S p.1]
  · have hc := mem_slotCircle_of_mem_holes hmS (nodeShellPoint_mem b z).1 hm
    obtain ⟨e, he, hpe⟩ := mem_slotCircle_iff.1 hc
    have hpe : usedNodeCoord S b p = (slotPoint m e, -1) := hpe
    have hre := congrArg (fun u : ℂ × ℝ => u.1.re) hpe
    have him := congrArg (fun u : ℂ × ℝ => u.1.im) hpe
    have hsn := congrArg Prod.snd hpe
    simp only [usedNodeCoord, slotPoint] at hre him hsn
    have hy : p.2 ≤ 383 / 16 := by linarith [le_max_right (383 / 16 : ℝ) p.2]
    have hcol : |p.1 - (strandPlace m).1| ≤ tubeRadius := by
      have := strandPlace_near m he.le
      rwa [show 3 / 40 * (slotPoint m e).re = p.1 by simp only [slotPoint]; linarith] at this
    have hC : capCentre p.1 p.2 = (strandPlace m).2 := by
      rw [capCentre, if_pos hy, capMiddle_strand m hcol]
    have hval : slotHeight S p.1 p.2 = tubeRadius * |e.im| := by
      rw [slotHeight_of_le _ _ hy, slotHeight_of_mem hmS hcol,
        show unitClamp (1000 * (383 / 16 + 1 / 1000 - 383 / 16)) = 1 by norm_num [unitClamp],
        mul_one, show (p.1 - (strandPlace m).1) / tubeRadius = e.re by
          rw [div_eq_iff (by norm_num [tubeRadius])]; linarith]
      congr 1
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      have := Complex.sq_norm e
      rw [he, Complex.normSq_apply] at this
      nlinarith
    rw [nodeEnd_of_mem (show (p.1, p.2) ∈ nodePatch S from hmem), hC] at him
    have hle : capLow p.1 p.2 ≤ slotHeight S p.1 p.2 := by
      rw [hval]
      have := capLow_le_capHigh p.1 p.2
      have h0 := capLow_nonneg p.1 p.2
      cases b <;> simp only [sideSign, cond_true, cond_false] at him <;>
        cases abs_cases e.im <;> simp only [tubeRadius] at * <;> nlinarith
    linarith [(capLow_le_slotHeight_iff S hcol hy).1 hle]

/-- On the circle of a node the other side or a circle of a slot is met. -/
theorem node_cases {S : Finset (Fin 4)} {b : Bool} {z : Ball} (hz : ‖(z : ℂ)‖ = 1) :
    nodeShellPoint S b z ∈ coneHalf (!b) ∨
      ∃ m ∈ S, nodeShellPoint S b z ∈ slotCircle m := by
  set p := nodeChart S z with hp
  have hmem : p ∈ nodePatch S := (bijOn_nodeChart _).mapsTo z.2
  have hnot : p ∉ nodeChart S '' ball 0 1 := by
    rintro ⟨w, hw, e⟩
    rw [(bijOn_nodeChart S).injOn (ball_subset_closedBall hw) z.2 e,
      mem_ball_zero_iff, hz] at hw
    exact lt_irrefl _ hw
  rw [nodeChart_image_ball] at hnot
  by_cases h0 : capLow p.1 p.2 = 0
  · left
    have e := (usedNodeCoord_eq_iff hmem hmem).2 ⟨rfl, h0⟩
    have hval : nodeShellPoint S b z = usedNodeCoord S (!b) p := by
      cases b
      exacts [e.symm, e]
    rw [hval]
    exact ((sideHoles_eq_inter _ _).subset ((bijOn_usedNodeCoord _ _).mapsTo hmem)).1
  right
  obtain ⟨h1, h2, h3⟩ := (capLow_pos_iff _ _).1 ((capLow_nonneg _ _).lt_of_ne (Ne.symm h0))
  obtain ⟨-, hlo, -⟩ := mem_nodePatch_iff.1 hmem
  have hy : p.2 = 383 / 16 - slotDepth S p.1 :=
    (not_lt.1 fun h => hnot ⟨h1, h, h3⟩).antisymm hlo
  rcases slotHeight_cases S p.1 (383 / 16) with h | ⟨m, hm, hcol⟩
  · rw [slotDepth_of_slotHeight_eq_zero h] at hy; linarith
  refine ⟨m, hm, ?_⟩
  set a := (p.1 - (strandPlace m).1) / tubeRadius
  have hr : (0 : ℝ) < tubeRadius := by norm_num [tubeRadius]
  have ha : |a| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hcol.le
  have hfoot : p = nodeFoot S m a := by
    have e : (strandPlace m).1 + tubeRadius * a = p.1 := by
      simp only [a]; field_simp; ring
    exact Prod.ext e.symm (by simp only [nodeFoot, e]; exact hy)
  show usedNodeCoord S b p ∈ slotCircle m
  rw [hfoot, (usedNodeCoord_foot hm ha b).2]
  refine mem_slotCircle_iff.2 ⟨_, ?_, rfl⟩
  have h1 : 0 ≤ 1 - a ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one a).2 ha)
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, mul_mul_mul_comm,
    Real.mul_self_sqrt h1]
  cases b <;> simp [sideSign] <;> ring

/-- Where a node meets the other half the two sides agree. -/
theorem node_flip {S : Finset (Fin 4)} {b : Bool} {z : Ball}
    (h : nodeShellPoint S b z ∈ coneHalf (!b)) :
    nodeShellPoint S (!b) z = nodeShellPoint S b z := by
  have hmem : nodeChart S z ∈ nodePatch S := (bijOn_nodeChart _).mapsTo z.2
  obtain ⟨q, hq, e⟩ := (bijOn_usedNodeCoord S (!b)).surjOn (show
    nodeShellPoint S b z ∈ sideHoles S (!b) by
      rw [sideHoles_eq_inter]; exact ⟨h, (nodeShellPoint_mem b z).1⟩)
  show usedNodeCoord _ (!b) _ = usedNodeCoord _ b _
  cases b
  · obtain ⟨rfl, -⟩ := (usedNodeCoord_eq_iff hq hmem).1 e
    exact e
  · obtain ⟨rfl, -⟩ := (usedNodeCoord_eq_iff hmem hq).1 e.symm
    exact e

/-- Across the circle of a slot the two sides differ by the reflection. -/
theorem node_conj {S : Finset (Fin 4)} {b : Bool} {z : Ball} {m : Fin 4} {e : ℂ} (he : ‖e‖ ≤ 1)
    (h : nodeShellPoint S b z = (slotPoint m e, -1)) :
    nodeShellPoint S (!b) z = (slotPoint m (starRingEnd ℂ e), -1) := by
  have hmem : nodeChart S z ∈ nodePatch S := (bijOn_nodeChart _).mapsTo z.2
  simp only [nodeShellPoint, usedNodeCoord_eq hmem] at h ⊢
  exact usedNodeCoord_conj (nodePatch_subset _ hmem) he h

/-- **Two pieces meet in their circles.** -/
theorem piecePoint_eq_iff {q q' : (Bool ⊕ Fin 4) × Ball} (h : piecePoint q = piecePoint q') :
    q = q' ∨ ‖(q.2 : ℂ)‖ = 1 ∧ ‖(q'.2 : ℂ)‖ = 1 := by
  obtain ⟨i, z⟩ := q
  obtain ⟨j, w⟩ := q'
  rcases eq_or_ne i j with rfl | hij
  · exact .inl (by rw [piecePoint_inj h])
  refine .inr ?_
  suffices key : ∀ i j z w, i ≠ j → piecePoint (i, z) = piecePoint (j, w) → ‖(z : ℂ)‖ = 1 from
    ⟨key i j z w hij h, key j i w z hij.symm h.symm⟩
  intro i j z w hij h
  have hj := piecePoint_mem j w
  rw [← h] at hj
  rcases i with b | m <;> rcases j with c | n
  · obtain rfl : c = !b := by cases b <;> cases c <;> simp at hij ⊢
    exact norm_eq_one_of_node (S := Finset.univ) (.inl (((sideHoles_eq_inter _ _).subset hj).1))
  · exact norm_eq_one_of_node (S := Finset.univ) (.inr ⟨n, Finset.mem_univ n, hj⟩)
  · have hc := mem_slotCircle_of_mem_holes (Finset.mem_univ m) hj.1 (piecePoint_mem (.inr m) z)
    obtain ⟨e, he, hze⟩ := mem_slotCircle_iff.1 hc
    rwa [slotPoint_injective m (Prod.ext_iff.1 hze).1]
  · exact absurd (congrArg Sum.inr (eq_of_mem_slotDisc (piecePoint_mem (.inr m) z) hj)) hij

/-- **Families given chart by chart glue** if they glue along the circles of the charts. -/
theorem exists_chartGlue {ι X : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {c : ι × Ball → X} (hcc : Continuous c)
    (hcs : Surjective c)
    (hmeet : ∀ q q', c q = c q' → q = q' ∨ ‖(q.2 : ℂ)‖ = 1 ∧ ‖(q'.2 : ℂ)‖ = 1)
    {π : ι → ι} (hπ : Bijective π)
    (φ : I → ι → Ball ≃ₜ Ball)
    (hφ : ∀ i, Continuous fun q : I × Ball => φ q.1 i q.2)
    (hsk : ∀ t (q q' : ι × Ball), ‖(q.2 : ℂ)‖ = 1 → ‖(q'.2 : ℂ)‖ = 1 →
      (c (π q.1, φ t q.1 q.2) = c (π q'.1, φ t q'.1 q'.2) ↔
        c q = c q')) :
    ∃ G : I → X ≃ₜ X, (Continuous fun p : I × X => G p.1 p.2) ∧
      ∀ t q, G t (c q) = c (π q.1, φ t q.1 q.2) := by
  set g : I → X → X := fun t x =>
    c (π (surjInv hcs x).1,
      φ t (surjInv hcs x).1 (surjInv hcs x).2)
  have hg : ∀ t q, g t (c q) = c (π q.1, φ t q.1 q.2) := fun t q => by
    have e := surjInv_eq hcs (c q)
    rcases hmeet _ _ e with e' | ⟨h1, h2⟩
    · simp only [g, e']
    · exact (hsk t _ _ h1 h2).2 e
  have hgc : Continuous fun p : I × X => g p.1 p.2 := by
    let E : I × (ι × Ball) → I × X := fun p => (p.1, c p.2)
    have hE : Continuous E := continuous_fst.prodMk (hcc.comp continuous_snd)
    have hq : Topology.IsQuotientMap E := IsClosedMap.isQuotientMap hE.isClosedMap hE
      fun p => ⟨(p.1, (hcs p.2).choose),
        Prod.ext rfl (hcs p.2).choose_spec⟩
    refine hq.continuous_iff.2 ?_
    have : Continuous fun p : I × (ι × Ball) =>
        c (π p.2.1, φ p.1 p.2.1 p.2.2) := by
      refine hcc.comp ((continuous_of_discreteTopology.comp
        (continuous_fst.comp continuous_snd)).prodMk ?_)
      have h : Continuous fun p : ι × (I × Ball) => φ p.2.1 p.1 p.2.2 :=
        continuous_prod_of_discrete_left.2 hφ
      exact h.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    exact this.congr fun p => (hg p.1 p.2).symm
  have hb : ∀ t, Bijective (g t) := fun t => by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · obtain ⟨q, rfl⟩ := hcs x
      obtain ⟨q', rfl⟩ := hcs y
      rw [hg, hg] at e
      rcases hmeet _ _ e with e' | ⟨h1, h2⟩
      · obtain ⟨i, z⟩ := q
        obtain ⟨j, w⟩ := q'
        obtain ⟨h1, h2⟩ := Prod.mk.inj e'
        obtain rfl := hπ.1 h1
        exact congrArg c (Prod.ext rfl ((φ t i).injective h2))
      · have hn : ∀ (i : ι) (z : Ball), ‖(φ t i z : ℂ)‖ = 1 → ‖(z : ℂ)‖ = 1 :=
          fun i z hz => by
          have := Homeomorph.norm_apply_closedBall_eq_one (φ t i).symm (φ t i z) hz
          rwa [Homeomorph.symm_apply_apply] at this
        exact (hsk t q q' (hn _ _ h1) (hn _ _ h2)).1 e
    · obtain ⟨⟨i, z⟩, rfl⟩ := hcs y
      obtain ⟨j, rfl⟩ := hπ.2 i
      exact ⟨c (j, (φ t j).symm z), by rw [hg, Homeomorph.apply_symm_apply]⟩
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hb t))
    (hgc.comp (continuous_const.prodMk continuous_id)), hgc, hg⟩

/-- **Families given piece by piece glue** if they glue along the circles. -/
theorem exists_pieceMap {π : Bool ⊕ Fin 4 → Bool ⊕ Fin 4} (hπ : Bijective π)
    (φ : I → Bool ⊕ Fin 4 → Ball ≃ₜ Ball)
    (hφ : ∀ i, Continuous fun q : I × Ball => φ q.1 i q.2)
    (hsk : ∀ t (q q' : (Bool ⊕ Fin 4) × Ball), ‖(q.2 : ℂ)‖ = 1 → ‖(q'.2 : ℂ)‖ = 1 →
      (piecePoint (π q.1, φ t q.1 q.2) = piecePoint (π q'.1, φ t q'.1 q'.2) ↔
        piecePoint q = piecePoint q')) :
    ∃ G : I → Shell ≃ₜ Shell, (Continuous fun p : I × Shell => G p.1 p.2) ∧
      ∀ t q, G t (piecePoint q) = piecePoint (π q.1, φ t q.1 q.2) := by
  have := compactSpace_shell
  exact exists_chartGlue continuous_piecePoint surjective_piecePoint
    (fun _ _ => piecePoint_eq_iff) hπ φ hφ hsk

end Canon.CraneYetter

end
