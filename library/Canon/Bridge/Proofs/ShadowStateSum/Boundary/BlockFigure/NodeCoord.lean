/-
The halves of the boundary of a cone over the node of its finger.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.Basic
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Flip

/-!
# The two halves of a face over a node

Each side puts the node of a finger onto one half of the boundary of its cone less the open discs
of the used slots, the halves being parted by the middle line of the cone; the two halves meet
exactly where the cone spans nothing.  Reflecting the finger in its middle commutes
with all this.

## Main definitions

* `Canon.CraneYetter.nodeFoot`: a point of the bottom of a node in the column of a slot;

## Main results

* `Canon.CraneYetter.usedNodeCoord_foot`: the bottom goes to the circle of the slot;
* `Canon.CraneYetter.bijOn_usedNodeCoord`: a half;
* `Canon.CraneYetter.usedNodeCoord_eq_iff`: where the two halves meet;
* `Canon.CraneYetter.usedNodeCoord_mirror`: the reflection.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

/-- The half of the boundary of a cone on one side of its middle, less the open discs of slots. -/
def sideHoles (S : Finset (Fin 4)) (b : Bool) : Set (ℂ × ℝ) :=
  {u | u ∈ slotHoles S ∧
    0 ≤ sideSign b * (u.1.im - 40 / 3 * capCentre (3 / 40 * u.1.re) (24 + u.2 / 16))}

/-- The boundary less the discs is the union of the two halves. -/
theorem sideHoles_union (S : Finset (Fin 4)) :
    sideHoles S true ∪ sideHoles S false = slotHoles S := by
  refine Subset.antisymm (fun u h => h.elim And.left And.left) fun u hu => ?_
  rcases le_total (40 / 3 * capCentre (3 / 40 * u.1.re) (24 + u.2 / 16)) u.1.im with h | h
  · exact .inl ⟨hu, by simp [sideSign]; linarith⟩
  · exact .inr ⟨hu, by simp [sideSign]; linarith⟩

/-- Over a node the end of the interval is that of the cone. -/
theorem nodeEnd_of_mem {S : Finset (Fin 4)} {x y : ℝ} (h : (x, y) ∈ nodePatch S) (b : Bool) :
    nodeEnd S b x y = capCentre x y + sideSign b * (cond b capHigh capLow) x y := by
  have h' : slotHeight S x y ≤ capLow x y := h.2
  cases b
  · simp only [nodeEnd, Bool.false_eq_true, if_false, sideSign, cond_false, max_eq_right h']
    ring
  · simp [nodeEnd, sideSign, max_eq_right (h'.trans (capLow_le_capHigh _ _))]

/-- From the bottom up the end of the interval runs round the cone. -/
theorem nodeEnd_of_ge {S : Finset (Fin 4)} {x y : ℝ} (h : (x, y) ∈ nodePatch S)
    (hy : 383 / 16 ≤ y) (b : Bool) :
    nodeEnd S b x y = sideSign b * √(coneRadiusAt y ^ 2 - x ^ 2) ∧
      |x| ≤ coneRadiusAt y ∧ coneRadiusAt y = 3 / 80 - 6 / 5 * (y - 383 / 16) := by
  obtain ⟨hx, -, hhi⟩ := mem_nodePatch_iff.1 h
  simp only at hx hhi
  have hR : coneRadiusAt y = 3 / 80 - 6 / 5 * (y - 383 / 16) :=
    max_eq_right (by linarith [abs_nonneg x])
  refine ⟨?_, by rw [hR]; linarith, hR⟩
  have hkey : capHalf x * capShare x y = √(coneRadiusAt y ^ 2 - x ^ 2) := by
    rcases eq_or_ne (capHalf x) 0 with h0 | h0
    · rw [h0, zero_mul]
      refine (sqrt_eq_zero'.2 (sub_nonpos.2 ?_)).symm
      have := sqrt_eq_zero'.1 h0
      refine le_trans ?_ (sub_nonpos.1 this)
      exact pow_le_pow_left₀ (le_max_left _ _) (by rw [← coneRadiusAt, hR]; linarith) 2
    rcases hy.eq_or_lt with rfl | hy'
    · rw [hR, sub_self, mul_zero, sub_zero]
      simp [capShare, capHalf]
    · rw [capShare, if_neg (not_le.2 hy'), mul_div_cancel₀ _ h0]
  have hshare : y ≤ 383 / 16 → capShare x y = 1 := fun h' => by
    simp [capShare, le_antisymm h' hy]
  rw [nodeEnd_of_mem h]
  cases b <;> simp only [sideSign, cond_false, cond_true, capCentre, capLow, capHigh] <;>
    split_ifs with h' <;>
    first
      | (rw [hshare h'] at hkey ⊢; norm_num; linarith)
      | linarith [hkey]

/-- Below the bottom the end of the interval moves strictly outwards. -/
theorem strictMono_nodeEnd {S : Finset (Fin 4)} {x y y' : ℝ} (h : (x, y) ∈ nodePatch S)
    (h' : (x, y') ∈ nodePatch S) (hy' : y' ≤ 383 / 16) (hlt : y < y') (b : Bool) :
    sideSign b * nodeEnd S b x y < sideSign b * nodeEnd S b x y' := by
  obtain ⟨-, hlo, -⟩ := mem_nodePatch_iff.1 h
  simp only at hlo
  have hy : y ≤ 383 / 16 := by linarith
  have hd := slotDepth_le_capHalf S x
  have hw : 0 < capHalf x := by linarith
  have hx : |x| < 3 / 80 := not_le.1 fun hx => hw.ne' (capHalf_eq_zero hx)
  have hwf : 0 < capHalf x + capMiddle x := by linarith [neg_capMiddle_lt hx]
  have hs : ∀ t : ℝ, t ≤ 383 / 16 → 383 / 16 - capHalf x ≤ t →
      capShare x t = 1 - (383 / 16 - t) / capHalf x := fun t ht ht' => by
    rw [capShare, if_pos ht, max_eq_right (sub_nonneg.2 ((div_le_one hw).2 (by linarith)))]
  rw [nodeEnd_of_mem h, nodeEnd_of_mem h']
  simp only [capCentre, if_pos hy, if_pos hy']
  have hlt' : capShare x y < capShare x y' := by
    rw [hs y hy (by linarith), hs y' hy' (by linarith)]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) hw) _
  have hlow : capLow x y < capLow x y' := mul_lt_mul_of_pos_left hlt' hwf
  cases b <;> simp only [sideSign, cond_false, cond_true]
  · linarith
  · simp only [capHigh, if_pos hy, if_pos hy']
    have hm := capMiddle_nonpos x
    have hle : max 0 (2 * capShare x y - 1) ≤ max 0 (2 * capShare x y' - 1) :=
      max_le_max le_rfl (by linarith)
    nlinarith

/-- At the bottom of a node the cone spans what the tubes span. -/
theorem capLow_bottom (S : Finset (Fin 4)) {x : ℝ} (hx : |x| < 3 / 80) :
    capLow x (383 / 16 - slotDepth S x) = slotHeight S x (383 / 16) := by
  have hw := capHalf_pos hx
  have hd := slotDepth_nonneg S x
  rw [capLow, capShare, if_pos (by linarith)]
  rcases slotHeight_cases S x (383 / 16) with h0 | ⟨m, hm, hm'⟩
  · rw [slotDepth_of_slotHeight_eq_zero h0, h0, sub_sub_cancel, div_self hw.ne', sub_self, max_self,
      mul_zero]
  · obtain ⟨-, hwf⟩ := column_bounds m hm'.le
    have hh := slotHeight_nonneg S x (383 / 16)
    rw [sub_sub_cancel, slotDepth, mul_div_cancel_left₀ _ hw.ne', slotShare, max_eq_left hwf,
      sub_sub_cancel, max_eq_right (div_nonneg hh (by linarith)), mul_div_cancel₀ _ (by linarith)]

/-- On the bottom a point is off the open disc of a slot exactly when the tube spans no more. -/
theorem notMem_slotOpenDisc_iff {m : Fin 4} {x z : ℝ} :
    ((⟨40 / 3 * x, 40 / 3 * z⟩ : ℂ), (-1 : ℝ)) ∉ slotOpenDisc m ↔
      tubeRadius ^ 2 ≤ (x - (strandPlace m).1) ^ 2 + (z - (strandPlace m).2) ^ 2 := by
  have e : ‖(⟨40 / 3 * x, 40 / 3 * z⟩ : ℂ) - slotPoint m 0‖ =
      40 / 3 * √((x - (strandPlace m).1) ^ 2 + (z - (strandPlace m).2) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sqrt_sq (show (0 : ℝ) ≤ 40 / 3 by norm_num),
      ← sqrt_mul (sq_nonneg _)]
    simp [slotPoint]
    ring_nf
  simp only [slotOpenDisc, mem_ofPred_eq, true_and, e, not_lt, tubeRadius]
  rw [← le_sqrt (by norm_num) (by positivity)]
  constructor <;> intro <;> linarith

/-- The norm of the first coordinate over a node. -/
theorem norm_nodePoint (x z : ℝ) :
    ‖(⟨40 / 3 * x, 40 / 3 * z⟩ : ℂ)‖ = 40 / 3 * √(x ^ 2 + z ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, ← sqrt_sq (show (0 : ℝ) ≤ 40 / 3 by norm_num),
    ← sqrt_mul (sq_nonneg _)]
  ring_nf

/-- A side puts a node into its half. -/
theorem mapsTo_usedNodeCoord (S : Finset (Fin 4)) (b : Bool) :
    MapsTo (usedNodeCoord S b) (nodePatch S) (sideHoles S b) := by
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hlo, hhi⟩ := mem_nodePatch_iff.1 h
  simp only at hx hlo hhi
  have hre : 3 / 40 * (40 / 3 * x) = x := by ring
  have htop : 24 + 16 * (max (383 / 16) y - 24) / 16 = max (383 / 16) y := by ring
  set z := nodeEnd S b x y with hz
  have hwf := capHalf_add_capMiddle_nonneg x
  rcases le_or_gt (383 / 16) y with hy | hy
  · obtain ⟨e, hxR, hR⟩ := nodeEnd_of_ge h hy b
    rw [← hz] at e
    have hR0 : 0 ≤ coneRadiusAt y := (abs_nonneg x).trans hxR
    have hn : √(x ^ 2 + z ^ 2) = coneRadiusAt y := by
      rw [e, mul_pow, sq_sqrt (sub_nonneg.2 (sq_le_sq.2 (by rwa [abs_of_nonneg hR0])))]
      cases b <;> simp [sideSign, sqrt_sq hR0]
    refine ⟨⟨?_, fun m hm => ?_⟩, ?_⟩
    · simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, usedNodeCoord, ← hz,
        norm_nodePoint, hn, max_eq_right hy, hR]
      exact ⟨by linarith, by linarith, .inl (by ring)⟩
    · rcases hy.eq_or_lt with rfl | hy'
      · simp only [usedNodeCoord, ← hz, max_self]
        rw [show (16 : ℝ) * (383 / 16 - 24) = -1 by norm_num, notMem_slotOpenDisc_iff]
        by_contra! hd
        have hd' : |x - (strandPlace m).1| ≤ tubeRadius :=
          abs_le_of_sq_le_sq (by nlinarith) (by norm_num [tubeRadius])
        obtain ⟨-, hb⟩ := column_bounds m hd'
        rw [capMiddle_strand m hd'] at hb
        have hzw : z = sideSign b * capHalf x := by
          rw [e, hR, sub_self, mul_zero, sub_zero]; rfl
        have h1 : (z - (strandPlace m).2) ^ 2 < tubeRadius ^ 2 := by nlinarith
        have h2 := abs_lt_of_sq_lt_sq h1 (by norm_num [tubeRadius])
        have hm2 : (strandPlace m).2 ≤ 0 := by
          rw [← capMiddle_strand m hd']; exact capMiddle_nonpos x
        obtain ⟨h3, h4⟩ := abs_lt.1 h2
        rw [hzw] at h3 h4
        simp only [tubeRadius] at h3 h4
        cases b <;> simp [sideSign] at h3 h4 <;> linarith
      · rintro ⟨h', -⟩
        simp only [usedNodeCoord, max_eq_right hy] at h'
        linarith
    · rw [max_eq_right hy] at htop
      simp only [usedNodeCoord, ← hz, hre, max_eq_right hy, htop, ← mul_sub]
      rw [mul_left_comm]
      refine mul_nonneg (by norm_num) ?_
      rw [hz, nodeEnd_of_mem h, add_sub_cancel_left, ← mul_assoc]
      cases b <;> simp only [sideSign, cond_false, cond_true] <;>
        linarith [capLow_nonneg x y, capLow_le_capHigh x y]
  -- below the bottom
  have hw : 0 < capHalf x := by linarith [slotDepth_le_capHalf S x]
  have hc : (x, (383 / 16 : ℝ)) ∈ nodePatch S :=
    mem_nodePatch_iff.2 ⟨hx, by linarith [slotDepth_nonneg S x], by linarith [abs_nonneg x]⟩
  obtain ⟨etop, -, -⟩ := nodeEnd_of_ge hc le_rfl b
  have hmono := strictMono_nodeEnd h hc le_rfl hy b
  rw [etop, ← hz, show coneRadiusAt (383 / 16) = 3 / 80 by norm_num [coneRadiusAt],
    show √((3 / 80 : ℝ) ^ 2 - x ^ 2) = capHalf x from rfl] at hmono
  have hnear : slotHeight S x y ≤ sideSign b * (z - capMiddle x) := by
    have h' : slotHeight S x y ≤ capLow x y := h.2
    rw [hz, nodeEnd_of_mem h, capCentre, if_pos hy.le, add_sub_cancel_left, ← mul_assoc]
    cases b <;> simp only [sideSign, cond_false, cond_true] <;>
      linarith [capLow_le_capHigh x y]
  have hu : usedNodeCoord S b (x, y) = ((⟨40 / 3 * x, 40 / 3 * z⟩ : ℂ), (-1 : ℝ)) := by
    simp only [usedNodeCoord, ← hz, max_eq_left hy.le]
    norm_num
  refine ⟨⟨?_, fun m hm => ?_⟩, ?_⟩
  · rw [hu, mem_cone_bottom, norm_nodePoint]
    have : √(x ^ 2 + z ^ 2) ≤ 3 / 80 := by
      refine (sqrt_le_left (by norm_num)).2 ?_
      have hsq := sq_capHalf hx
      have h1 : |z| ≤ capHalf x := by
        have h2 := hnear
        have h3 := slotHeight_nonneg S x y
        have hm := capMiddle_nonpos x
        rw [abs_le]
        cases b <;> simp [sideSign] at hmono h2 <;> constructor <;> linarith
      nlinarith [sq_le_sq.2 (h1.trans_eq (abs_of_nonneg hw.le).symm)]
    linarith
  · rw [hu, notMem_slotOpenDisc_iff]
    by_contra! hd
    have hd' : |x - (strandPlace m).1| ≤ tubeRadius :=
      abs_le_of_sq_le_sq (by nlinarith) (by norm_num [tubeRadius])
    have hh : slotHeight S x y = √(tubeRadius ^ 2 - (x - (strandPlace m).1) ^ 2) := by
      rw [slotHeight_of_le S x hy.le, slotHeight_of_mem hm hd',
        show unitClamp (1000 * (383 / 16 + 1 / 1000 - 383 / 16)) = 1 by norm_num [unitClamp],
        mul_one, show tubeRadius ^ 2 - (x - (strandPlace m).1) ^ 2 =
          tubeRadius ^ 2 * (1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2) by
            simp only [tubeRadius]; ring,
        sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num [tubeRadius])]
    rw [hh, capMiddle_strand m hd'] at hnear
    have h1 : |z - (strandPlace m).2| < √(tubeRadius ^ 2 - (x - (strandPlace m).1) ^ 2) := by
      rw [lt_sqrt (abs_nonneg _), sq_abs]; linarith
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    cases b <;> simp [sideSign] at hnear <;> linarith
  · rw [hu]
    simp only [hre]
    rw [show (24 : ℝ) + -1 / 16 = 383 / 16 by norm_num, capCentre, if_pos le_rfl]
    linarith [slotHeight_nonneg S x y, hnear]

/-- The foot of a node at a place across the tube of a slot. -/
def nodeFoot (S : Finset (Fin 4)) (m : Fin 4) (a : ℝ) : ℝ × ℝ :=
  ((strandPlace m).1 + tubeRadius * a,
    383 / 16 - slotDepth S ((strandPlace m).1 + tubeRadius * a))

/-- The foot of a node goes to the circle of the slot. -/
theorem usedNodeCoord_foot {S : Finset (Fin 4)} {m : Fin 4} (hm : m ∈ S) {a : ℝ} (ha : |a| ≤ 1)
    (b : Bool) : nodeFoot S m a ∈ nodePatch S ∧ usedNodeCoord S b (nodeFoot S m a) =
      (slotPoint m ⟨a, sideSign b * √(1 - a ^ 2)⟩, -1) := by
  set x := (strandPlace m).1 + tubeRadius * a with hx
  have hcol : |x - (strandPlace m).1| ≤ tubeRadius := by
    rw [hx, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num [tubeRadius])]
    exact mul_le_of_le_one_right (by norm_num [tubeRadius]) ha
  obtain ⟨hx', -⟩ := column_bounds m hcol
  have hd := slotDepth_nonneg S x
  have hmem : nodeFoot S m a ∈ nodePatch S := mem_nodePatch_iff.2
    ⟨by show |x| ≤ _; linarith, le_rfl, by
      show 383 / 16 - slotDepth S x ≤ 383 / 16 + 5 / 6 * (3 / 80 - |x|); linarith⟩
  refine ⟨hmem, ?_⟩
  have hh := slotHeight_of_le S x (y := 383 / 16 - slotDepth S x) (sub_le_self _ hd)
  have hlow := capLow_bottom S (show |x| < 3 / 80 by linarith)
  have hval : slotHeight S x (383 / 16) = tubeRadius * √(1 - a ^ 2) := by
    rw [slotHeight_of_mem hm hcol, show unitClamp (1000 * (383 / 16 + 1 / 1000 - 383 / 16)) = 1 by
      norm_num [unitClamp], mul_one, hx, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by norm_num [tubeRadius] : tubeRadius ≠ 0)]
  have hH := capHigh_eq_capLow S (x := x) (y := 383 / 16 - slotDepth S x) (by rw [hlow, hh])
  show usedNodeCoord S b (x, 383 / 16 - slotDepth S x) = _
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [usedNodeCoord, slotPoint, hx]
  · simp only [usedNodeCoord, slotPoint]
    rw [nodeEnd_of_mem (show (x, 383 / 16 - slotDepth S x) ∈ nodePatch S from hmem), capCentre,
      if_pos (sub_le_self _ hd), capMiddle_strand m hcol]
    cases b <;> simp only [sideSign, cond_true, cond_false, hH, hlow, hval] <;> ring
  · simp only [usedNodeCoord, max_eq_left (sub_le_self (383 / 16 : ℝ) hd)]
    norm_num

/-- **A side puts a node onto its half** of the boundary of the cone less the slots. -/
theorem bijOn_usedNodeCoord (S : Finset (Fin 4)) (b : Bool) :
    BijOn (usedNodeCoord S b) (nodePatch S) (sideHoles S b) := by
  refine ⟨mapsTo_usedNodeCoord S b, fun p hp q hq e => ?_, ?_⟩
  · obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    have h1 := congrArg (fun u : ℂ × ℝ => u.1.re) e
    have h2 := congrArg (fun u : ℂ × ℝ => u.1.im) e
    have h3 := congrArg (fun u : ℂ × ℝ => u.2) e
    simp [usedNodeCoord] at h1 h2 h3
    subst h1
    refine Prod.ext rfl ?_
    rcases lt_trichotomy y y' with h | h | h
    · rcases le_or_gt y' (383 / 16) with hy | hy
      · exact absurd (congrArg (sideSign b * ·) h2) (strictMono_nodeEnd hp hq hy h b).ne
      · rw [max_eq_right hy.le] at h3
        exact absurd h3 (max_lt hy h).ne
    · exact h
    · rcases le_or_gt y (383 / 16) with hy | hy
      · exact absurd (congrArg (sideSign b * ·) h2).symm (strictMono_nodeEnd hq hp hy h b).ne
      · rw [max_eq_right hy.le] at h3
        exact absurd h3.symm (max_lt hy h).ne
  rintro ⟨u, v⟩ ⟨⟨hcone, hdiscs⟩, hside⟩
  obtain ⟨hnorm, hv⟩ := mem_cone_cases hcone
  simp only at hnorm hv hside
  obtain ⟨x, z, rfl⟩ : ∃ x z, u = ⟨40 / 3 * x, 40 / 3 * z⟩ :=
    ⟨3 / 40 * u.re, 3 / 40 * u.im, Complex.ext (by simp only; ring) (by simp only; ring)⟩
  rw [norm_nodePoint] at hnorm hv
  simp only [show 3 / 40 * (40 / 3 * x) = x by ring, ← mul_sub] at hside
  rw [mul_left_comm] at hside
  have hside' := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 40 / 3)).1 hside
  have hroot : √(x ^ 2 + z ^ 2) ≤ 3 / 80 := by linarith
  have hx : |x| ≤ √(x ^ 2 + z ^ 2) := abs_le_sqrt (by nlinarith)
  by_cases hbot : v = -1
  swap
  · -- on the side of the cone
    have hv' := hv.resolve_left hbot
    have hlt : √(x ^ 2 + z ^ 2) < 3 / 80 :=
      lt_of_le_of_ne hroot fun h => hbot (by rw [hv', h]; norm_num)
    set y := 24 + v / 16 with hy
    have hyc : 383 / 16 < y := by rw [hy, hv']; linarith
    have hmem : (x, y) ∈ nodePatch S := mem_nodePatch_iff.2 ⟨by linarith,
      by linarith [slotDepth_nonneg S x], by simp only; rw [hy, hv']; linarith⟩
    refine ⟨(x, y), hmem, ?_⟩
    obtain ⟨e, -, hR⟩ := nodeEnd_of_ge hmem hyc.le b
    have hR' : coneRadiusAt y = √(x ^ 2 + z ^ 2) := by rw [hR, hy, hv']; ring
    rw [hR', sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq_eq_abs] at e
    have hz : nodeEnd S b x y = z := by
      have hc : capCentre x y = capMiddle x * capShare x y := by
        rw [capCentre, if_neg (not_le.2 hyc)]
      have hw : 0 < capHalf x := capHalf_pos (hx.trans_lt hlt)
      have hws : capHalf x * capShare x y = |z| := by
        rw [capShare, if_neg (not_le.2 hyc), mul_div_cancel₀ _ hw.ne', hR',
          sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq_eq_abs]
      have hwf : 0 < capHalf x + capMiddle x := by linarith [neg_capMiddle_lt (hx.trans_lt hlt)]
      rw [hc] at hside'
      rw [e]
      cases b
      · simp only [sideSign, cond_false, neg_mul, one_mul, Left.nonneg_neg_iff, sub_nonpos]
          at hside' ⊢
        have : z ≤ 0 := hside'.trans (mul_nonpos_of_nonpos_of_nonneg (capMiddle_nonpos x)
          (capShare_nonneg x y))
        rw [abs_of_nonpos this, neg_neg]
      · simp only [sideSign, cond_true, one_mul, sub_nonneg] at hside' ⊢
        rcases le_total 0 z with h | h
        · exact abs_of_nonneg h
        · rw [abs_of_nonpos h] at hws ⊢
          have : capShare x y ≤ 0 := by
            by_contra! hpos
            nlinarith [mul_pos hwf hpos]
          nlinarith [le_antisymm this (capShare_nonneg x y)]
    simp only [usedNodeCoord, hz, max_eq_right hyc.le]
    exact Prod.ext rfl (by rw [hy]; ring)
  -- in the bottom
  subst hbot
  rw [show (24 : ℝ) + -1 / 16 = 383 / 16 by norm_num, capCentre, if_pos le_rfl] at hside'
  have hx' : |x| ≤ 3 / 80 := hx.trans hroot
  have hzw : |z| ≤ capHalf x := by
    refine abs_le_sqrt ?_
    have := (sqrt_le_left (by norm_num)).1 hroot
    linarith
  have htop : (x, (383 / 16 : ℝ)) ∈ nodePatch S :=
    mem_nodePatch_iff.2 ⟨hx', by linarith [slotDepth_nonneg S x], by linarith⟩
  have hlow : (x, 383 / 16 - slotDepth S x) ∈ nodePatch S := mem_nodePatch_iff.2
    ⟨hx', le_rfl, by simp only; linarith [slotDepth_nonneg S x]⟩
  obtain ⟨etop, -, -⟩ := nodeEnd_of_ge htop le_rfl b
  rw [show coneRadiusAt (383 / 16) = 3 / 80 by norm_num [coneRadiusAt],
    show √((3 / 80 : ℝ) ^ 2 - x ^ 2) = capHalf x from rfl] at etop
  have hbetween : sideSign b * nodeEnd S b x (383 / 16 - slotDepth S x) ≤ sideSign b * z ∧
      sideSign b * z ≤ sideSign b * nodeEnd S b x (383 / 16) := by
    refine ⟨?_, by
      rw [etop]; obtain ⟨h1, h2⟩ := abs_le.1 hzw; cases b <;> simp [sideSign] <;> linarith⟩
    rcases hx'.lt_or_eq with hx'' | hx''
    swap
    · have hw0 := capHalf_eq_zero hx''.ge
      have hd0 : slotDepth S x = 0 :=
        le_antisymm (hw0 ▸ slotDepth_le_capHalf S x) (slotDepth_nonneg S x)
      have hz0 : z = 0 := abs_nonpos_iff.1 (hw0 ▸ hzw)
      rw [hd0, sub_zero, etop, hw0, hz0]
      simp
    have hL := capLow_bottom S hx''
    have hh := slotHeight_of_le S x (y := 383 / 16 - slotDepth S x)
      (sub_le_self _ (slotDepth_nonneg S x))
    have hH := capHigh_eq_capLow S (x := x) (y := 383 / 16 - slotDepth S x) (by rw [hL, hh])
    rw [nodeEnd_of_mem hlow, capCentre, if_pos (sub_le_self _ (slotDepth_nonneg S x))]
    have hdisc : slotHeight S x (383 / 16) ≤ sideSign b * (z - capMiddle x) := by
      rcases slotHeight_cases S x (383 / 16) with h0 | ⟨m, hm, hm'⟩
      · rw [h0]; exact hside'
      rw [slotHeight_of_mem hm hm'.le,
        show unitClamp (1000 * (383 / 16 + 1 / 1000 - 383 / 16)) = 1 by norm_num [unitClamp],
        mul_one]
      have hd := (notMem_slotOpenDisc_iff).1 (hdiscs m hm)
      rw [← capMiddle_strand m hm'.le] at hd
      have hsq : (tubeRadius * √(1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2)) ^ 2 ≤
          (sideSign b * (z - capMiddle x)) ^ 2 := by
        have h1 : 0 ≤ 1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2 := by
          rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_div,
            abs_of_pos (show (0 : ℝ) < tubeRadius by norm_num [tubeRadius]),
            div_le_one (by norm_num [tubeRadius])]
          exact hm'.le
        rw [mul_pow, sq_sqrt h1]
        cases b <;> simp only [sideSign, cond_false, cond_true] <;>
          simp only [tubeRadius] at hd ⊢ <;> nlinarith
      exact (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num [tubeRadius]) (sqrt_nonneg _)) hside'
        two_ne_zero).1 hsq
    cases b <;> simp only [sideSign, cond_false, cond_true, hH, hL] at hdisc ⊢ <;> linarith
  have hcont : Continuous fun y => sideSign b * nodeEnd S b x y := by
    refine continuous_const.mul ?_
    have hpair : Continuous fun y : ℝ => (x, y) := continuous_const.prodMk continuous_id
    have h1 := continuous_capCentre.comp hpair
    have h2 := (continuous_slotHeight S).comp hpair
    cases b
    · exact h1.sub (h2.max (continuous_capLow.comp hpair))
    · exact h1.add (h2.max (continuous_capHigh.comp hpair))
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := intermediate_value_Icc
    (sub_le_self _ (slotDepth_nonneg S x)) hcont.continuousOn hbetween
  refine ⟨(x, y), mem_nodePatch_iff.2 ⟨hx', hy1, hy2.trans (by simp only; linarith)⟩, ?_⟩
  have hz : nodeEnd S b x y = z := by cases b <;> simpa [sideSign] using hy
  simp only [usedNodeCoord, hz, max_eq_left hy2]
  norm_num

/-- **The two halves meet** exactly over the points where the cone spans nothing. -/
theorem usedNodeCoord_eq_iff {S : Finset (Fin 4)} {p q : ℝ × ℝ} (hp : p ∈ nodePatch S)
    (hq : q ∈ nodePatch S) :
    usedNodeCoord S true p = usedNodeCoord S false q ↔ p = q ∧ capLow p.1 p.2 = 0 := by
  constructor
  · intro e
    obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    have h1 := congrArg (fun u : ℂ × ℝ => u.1.re) e
    have h2 := congrArg (fun u : ℂ × ℝ => u.1.im) e
    have h3 := congrArg (fun u : ℂ × ℝ => u.2) e
    simp [usedNodeCoord] at h1 h2 h3
    subst h1
    rw [nodeEnd_of_mem hp, nodeEnd_of_mem hq] at h2
    simp only [sideSign, cond_true, cond_false, one_mul, neg_mul] at h2
    have hp0 := capLow_nonneg x y
    have hq0 := capLow_nonneg x y'
    have hphi := capLow_le_capHigh x y
    rcases le_or_gt y (383 / 16) with hy | hy
    · have hy' : y' ≤ 383 / 16 := by
        rw [max_eq_left hy] at h3
        exact (le_max_right _ _).trans h3.ge
      simp only [capCentre, if_pos hy, if_pos hy'] at h2
      have ha : capLow x y = 0 := by linarith
      refine ⟨Prod.ext rfl ?_, ha⟩
      have hb : capLow x y' = 0 := by linarith
      have key : ∀ t, (x, t) ∈ nodePatch S → t ≤ 383 / 16 → capLow x t = 0 →
          t = 383 / 16 - capHalf x := fun t ht ht' h0 => by
        obtain ⟨hx, hlo, -⟩ := mem_nodePatch_iff.1 ht
        simp only at hx hlo
        have := slotDepth_le_capHalf S x
        refine le_antisymm ?_ (by linarith)
        rcases hx.lt_or_eq with hx' | hx'
        · by_contra! hlt
          refine h0.not_gt ((capLow_pos_iff x t).2 ⟨hx', hlt, ?_⟩)
          linarith [abs_nonneg x]
        · rw [capHalf_eq_zero hx'.ge]; linarith
      show y = y'
      rw [key y hp hy ha, key y' hq hy' hb]
    · rw [max_eq_right hy.le] at h3
      obtain rfl : y = y' := by
        rcases max_cases (383 / 16 : ℝ) y' with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
      exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h0⟩
    have h : slotHeight S p.1 p.2 ≤ 0 := h0 ▸ hp.2
    have hs := le_antisymm h (slotHeight_nonneg _ _ _)
    have hh := capHigh_eq_capLow S (x := p.1) (y := p.2) (by rw [h0, hs])
    simp [usedNodeCoord, nodeEnd, hs, hh, h0]

theorem capShare_neg (x y : ℝ) : capShare (-x) y = capShare x y := by
  simp [capShare, capHalf]

theorem slotHeight_mirror (S : Finset (Fin 4)) (x y : ℝ) :
    slotHeight (S.image Fin.rev) (-x) y = slotHeight S x y := by
  rw [slotHeight, Finset.sum_image Fin.rev_injective.injOn]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(strandPlace_rev m).1, show (-x - -(strandPlace m).1) / tubeRadius =
    -((x - (strandPlace m).1) / tubeRadius) by ring, neg_sq]

theorem slotShare_mirror (S : Finset (Fin 4)) (x : ℝ) :
    slotShare (S.image Fin.rev) (-x) = slotShare S x := by
  simp [slotShare, slotHeight_mirror, capHalf, capMiddle]

theorem mem_nodePatch_mirror_iff (S : Finset (Fin 4)) (x y : ℝ) :
    (-x, y) ∈ nodePatch (S.image Fin.rev) ↔ (x, y) ∈ nodePatch S := by
  simp [mem_nodePatch_iff, slotDepth, slotShare_mirror, capHalf]

/-- **The reflection of a finger** commutes with the coordinates of the node. -/
theorem usedNodeCoord_mirror (S : Finset (Fin 4)) (b : Bool) (p : ℝ × ℝ) :
    usedNodeCoord (S.image Fin.rev) b (-p.1, p.2) = fingerMirror (usedNodeCoord S b p) := by
  have h : capMiddle (-p.1) = capMiddle p.1 := by simp [capMiddle]
  have hh : capHalf (-p.1) = capHalf p.1 := by simp [capHalf]
  have e : nodeEnd (S.image Fin.rev) b (-p.1) p.2 = nodeEnd S b p.1 p.2 := by
    simp [nodeEnd, slotHeight_mirror, capCentre, capLow, capHigh, capShare_neg, h, hh]
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [usedNodeCoord, fingerMirror, e]

end Canon.CraneYetter

end
