/-
The coupons and the whole word of the pairing in its picture.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Blocks

/-!
# The slices of the coupons

A picture made of the branches of the pairing and of the two flat coupons shows the word of the
pairing: below the links the slice of the lower coupon, above them that of the upper one.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.portIndex`: the place of a branch on its coupons.

## Main results

* `SkeinStructure.GraphBasis.Pairing.path_lo_eq_lowerSquare`, `path_hi_eq_upperSquare`: the ports.
* `SkeinStructure.GraphBasis.Pairing.isWordPicture_pairing`: the picture shows the word.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set
open DGGPR.Spanning (legPlace)
open Canon (TangleEnd CouponLabel)
open Canon.Skein (SpacePicture IsBranched IsSlice IsWordPicture Branch IsSlab flatCoupon)
open Canon.SlicedTangle (Slice)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

universe u w

variable {C : Type u} {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w}
  {G n : ℕ} {c : ℝ}

/-- The place of a branch among the ports of the coupons it ends on. -/
def portIndex : PairingBranch G n → ℕ
  | .leg i => i
  | .loop j e => n + 2 * j + e.toNat
  | .hook j e => n + 2 * j + e.toNat

variable (G n) in
/-- The branches on the lower coupon, for `false`, or on the upper one, from the left. -/
def couponRow (top : Bool) : List (PairingBranch G n) :=
  legBranches G n ++ (List.finRange G).flatMap (stageRow (if top then 4 else 0))

/-- The branches at a coupon come in the order of the ports. -/
theorem map_portIndex_couponRow (top : Bool) :
    (couponRow G n top).map portIndex = List.range (n + 2 * G) := by
  have hl : (legBranches G n).map portIndex = List.range n := by
    rw [legBranches, List.map_ofFn, ← List.map_coe_finRange_eq_range, List.ofFn_eq_map]
    rfl
  have hj : ∀ j : Fin G, ((stageRow (if top then 4 else 0) j).map
      (portIndex (n := n))) = [n + 2 * (j : ℕ), n + 2 * (j : ℕ) + 1] := fun j => by
    cases top <;> simp [stageRow, portIndex]
  have hg : ∀ g, (List.range g).flatMap (fun j => [n + 2 * j, n + 2 * j + 1]) =
      (List.range (2 * g)).map (n + ·) := by
    intro g
    induction g with
    | zero => rfl
    | succ g ih =>
      rw [List.range_succ, List.flatMap_append, ih, show 2 * (g + 1) = 2 * g + 1 + 1 from rfl,
        List.range_succ, List.range_succ]
      simp [Nat.add_assoc]
  rw [couponRow, List.map_append, hl, List.map_flatMap, List.flatMap_congr fun j _ => hj j,
    List.range_add, ← hg, ← List.map_coe_finRange_eq_range (n := G), List.flatMap_map]

/-- The number of branches at a coupon. -/
theorem length_couponRow (top : Bool) : (couponRow G n top).length = n + 2 * G := by
  simpa using congrArg List.length (map_portIndex_couponRow (G := G) (n := n) top)

/-- The port of the branch in a place is that place. -/
theorem portIndex_getElem_couponRow (top : Bool) {k : ℕ} (hk : k < (couponRow G n top).length) :
    portIndex (couponRow G n top)[k] = k := by
  have h := List.getElem_of_eq (map_portIndex_couponRow (G := G) (n := n) top)
    (i := k) (by simpa using hk)
  simpa using h

variable (hc : IsSmallTilt G c)

/-- The foot of a branch on the lower coupon. -/
theorem path_lo_eq_lowerSquare {x : PairingBranch G n} (hx : x ∈ couponRow G n false) :
    x.lo hc = -(3 / 2) ∧ ∃ p : Fin (n + 2 * G), (p : ℕ) = portIndex x ∧
      x.path hc (-(3 / 2)) = lowerSquare G (legPlace (n + 2 * G) p, 1) := by
  simp only [couponRow, Bool.false_eq_true, if_false, List.mem_append, legBranches,
    List.mem_ofFn, List.mem_flatMap, List.mem_finRange, true_and, stageRow, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨j, hx⟩
  · refine ⟨rfl, rowPort G n i, rfl, ?_⟩
    show joinedLeg G n i (legParam hc _) = _
    rw [← joinedLegHeight_zero (G := G) (c := c),
      legParam_joinedLegHeight hc (left_mem_Icc.2 zero_le_one), joinedLeg, if_pos (by norm_num),
      mul_zero, lowerLeg_zero]
  · rcases hx with rfl | rfl <;> refine ⟨rfl, footPort G n j _, rfl, ?_⟩ <;>
      rw [← loop_level] <;> simp [PairingBranch.path, loopParam, level]

/-- The head of a branch on the upper coupon. -/
theorem path_hi_eq_upperSquare {x : PairingBranch G n} (hx : x ∈ couponRow G n true) :
    x.hi = upperLevel G ∧ ∃ p : Fin (n + 2 * G), (p : ℕ) = portIndex x ∧
      x.path hc (upperLevel G) = upperSquare G (legPlace (n + 2 * G) p, 0) := by
  simp only [couponRow, if_true, List.mem_append, legBranches,
    List.mem_ofFn, List.mem_flatMap, List.mem_finRange, true_and, stageRow, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨j, hx⟩
  · refine ⟨rfl, rowPort G n i, rfl, ?_⟩
    show joinedLeg G n i (legParam hc _) = _
    conv_lhs => rw [← joinedLegHeight_one (G := G) (c := c),
      legParam_joinedLegHeight hc (right_mem_Icc.2 zero_le_one)]
    rw [joinedLeg, if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, upperLeg_one]
  · obtain ⟨h0, h1⟩ := hookBottom_mem hc j
    rcases hx with rfl | rfl <;> refine ⟨rfl, footPort G n j _, rfl, ?_⟩ <;> rw [← hook_level] <;>
      show hook G n j (hookParam hc j _ (upperLevel G)) = hook G n j _ <;>
      congr 1
    · conv_lhs => rw [← (hookHeight_zero (c := c) j).1]
      exact hookParam_hookHeight hc j false (by simpa [level] using h0.le)
    · conv_lhs => rw [← (hookHeight_zero (c := c) j).2]
      exact hookParam_hookHeight hc j true (by simpa [level] using h1.le)

/-- The heights of the lower coupon, for `false`, or of the upper one. -/
theorem drawnSquare_height (top : Bool) (p : Icc (0 : ℝ × ℝ) 1) :
    drawnSquare G c top p 1 ∈ Icc ((if top then upperLevel G else -(8 / 5)) / tiltScale G)
      (((if top then upperLevel G else -(8 / 5)) + 1 / 10) / tiltScale G) := by
  have hK := tiltScale_pos G
  obtain ⟨⟨-, h0⟩, -, h1⟩ := p.2
  simp only [Prod.snd_zero, Prod.snd_one] at h0 h1
  have e : drawnSquare G c top p 1 =
      ((if top then upperLevel G else -(8 / 5)) + p.1.2 / 10) / tiltScale G := by
    simp [drawnSquare, flatCoupon, drawPoint]
    ring
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hK.le,
    div_le_div_of_nonneg_right (by linarith) hK.le⟩

/-- Below the links every branch is on the lower coupon. -/
theorem mem_couponRow_false {x : PairingBranch G n} {y : ℝ} (hy : y ≤ cutLevel G 0)
    (hxy : y ∈ Icc (x.lo hc) x.hi) : x ∈ couponRow G n false := by
  rcases group_cases x with h | ⟨j, h⟩
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, ?_⟩)
    have h0 := (cutLevel_mem (G := G) 0).2
    have hY := four_le_upperLevel G
    have hlo : -(3 / 2) ≤ x.lo hc := by
      cases x with
      | hook i e => exact le_trans (by norm_num) (hookBottomHeight_mem hc i).1.le
      | _ => exact le_rfl
    refine mem_stageRow_of_mem hc (Nat.zero_le 4) ⟨⟨hlo.trans hxy.1, by linarith⟩, ?_,
      hy.trans_lt (cutLevel_lt_event hc (by norm_num) j)⟩ h hxy
    simp only [event]
    linarith [hxy.1]

/-- Above the links every branch is on the upper coupon. -/
theorem mem_couponRow_true {x : PairingBranch G n} {y : ℝ} (hy : cutLevel G 4 ≤ y)
    (hxy : y ∈ Icc (x.lo hc) x.hi) : x ∈ couponRow G n true := by
  rcases group_cases x with h | ⟨j, h⟩
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, ?_⟩)
    have h0 := (cutLevel_mem (G := G) 4).1
    have hhi : x.hi ≤ upperLevel G := by
      cases x with
      | loop i e => exact (loopTop_le i).trans (by linarith [four_le_upperLevel G])
      | _ => exact le_rfl
    simp only [if_true]
    refine mem_stageRow_of_mem hc le_rfl ⟨⟨by linarith, hxy.2.trans hhi⟩,
      (event_lt_cutLevel hc (k := 3) (by norm_num) j).trans_le hy, ?_⟩ h hxy
    simp only [event]
    linarith [hxy.2]

/-- The branches on a coupon are in order near it. -/
theorem pairwise_couponRow (top : Bool) {y : ℝ} (hy : y ∈ (if top then
    Icc (cutLevel G 4) (upperLevel G) else Icc (-(3 / 2)) (cutLevel G 0))) :
    (couponRow G n top).Pairwise (IsBefore hc y) ∧
      ∀ x ∈ couponRow G n top, y ∈ Icc (x.lo hc) x.hi := by
  have hY := four_le_upperLevel G
  have hy' : y ∈ Icc (-(3 / 2)) (upperLevel G) := by
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hy
    · exact ⟨hy.1, by linarith [hy.2, (cutLevel_mem (G := G) 0).2]⟩
    · exact ⟨by linarith [hy.1, (cutLevel_mem (G := G) 4).1], hy.2⟩
  have hs : ∀ j : Fin G, IsStage hc (if top then 4 else 0) j y := fun j => by
    refine ⟨hy', ?_⟩
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hy ⊢
    · exact ⟨show (-2 : ℝ) < y by linarith [hy.1],
        hy.2.trans_lt (cutLevel_lt_event hc (by norm_num) j)⟩
    · exact ⟨(event_lt_cutLevel hc (k := 3) (by norm_num) j).trans_le hy.1,
        show y < upperLevel G + 1 by linarith [hy.2]⟩
  have hk : (if top then 4 else 0 : ℕ) ≤ 4 := by cases top <;> simp
  refine ⟨pairwise_legBranches_append hc hy' (fun j x hx => group_of_mem_stageRow hx)
    (fun j x hx => spans_stageRow hc hk (hs j) hx) fun j => pairwise_stageRow hc hk (hs j),
    fun x hx => ?_⟩
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact lo_hi_leg hc i hy'
  · obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
    exact spans_stageRow hc hk (hs j) h

variable (row : List (TangleEnd C)) (l m : Fin G → C)

/-- The ends at a coupon are the row and the feet. -/
theorem map_tip_couponRow (top : Bool) :
    (couponRow G row.length top).map (fun x => (drawnBranch hc row l m x).tip) =
      row ++ if top then upperEnds ((List.finRange G).map fun j => (l j, m j))
        else lowerEnds ((List.finRange G).map fun j => (l j, m j)) := by
  rw [drawnBranch_map_tip, couponRow, List.map_append, map_branchTip_legBranches,
    map_branchTip_flatMap]
  cases top <;> rfl

variable {P : SpacePicture C Coupon} (hP : IsBranched P (drawnBranch hc row l m))
  {boxL : Coupon [] (row ++ lowerEnds ((List.finRange G).map fun j => (l j, m j)))}
  {boxU : Coupon (row ++ upperEnds ((List.finRange G).map fun j => (l j, m j))) []}
  (hcoup : ∀ d, d ∈ P.coupons ↔
    d = ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c false p), ⟨_, _, boxL⟩) ∨
      d = ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c true p), ⟨_, _, boxU⟩))

include hP hcoup in
/-- The slab of the lower coupon. -/
theorem isSlice_lowerCoupon :
    IsSlice P ⟨[], .coupon boxL, []⟩ (-1) (cutLevel G 0 / tiltScale G) := by
  have hK := tiltScale_pos G
  have hG := Nat.cast_nonneg (α := ℝ) G
  have hcut := (cutLevel_mem (G := G) 0).1
  have hc1 : drawPoint G c (-(3 / 4), if false = true then upperLevel G else -(8 / 5), 0) 1 =
      -(8 / 5) / tiltScale G := by
    simp [drawPoint]
  have hT := map_tip_couponRow hc row l m false
  simp only [Bool.false_eq_true, if_false] at hT
  refine hP.isSlice_coupon (L := []) (R := []) (S := []) (T := couponRow G row.length false)
    (c := drawPoint G c (-(3 / 4), if false = true then upperLevel G else -(8 / 5), 0))
    (w := (couponRight G + 3 / 4) / tiltScale G) (h := 1 / 10 / tiltScale G)
    (div_pos (by linarith [(couponRight_mem G).1]) hK) (by positivity) ?_ ?_ rfl rfl rfl hT ?_
    (by simp) ?_ List.Pairwise.nil ?_ (fun k hk => absurd hk (Nat.not_lt_zero k)) ?_
    ((hcoup _).2 (.inl rfl)) ?_ (by simp) (by simp)
  · rw [hc1, lt_div_iff₀ hK]
    simp only [tiltScale]
    linarith
  · rw [hc1, ← add_div]
    exact div_lt_div_of_pos_right (by linarith) hK
  · refine ⟨by simp, by simp, .nil, .nil, by simp, by simp, by simp,
      fun x y hy hxy => .inr (.inl ?_)⟩
    simp only [List.nil_append]
    exact mem_couponRow_false hc (scaled_mem (a := -tiltScale G) (by
      rwa [neg_div_self hK.ne'])).2 (scaled_mem hxy)
  · intro x hx
    obtain ⟨e, -⟩ := path_lo_eq_lowerSquare hc hx
    refine ⟨?_, div_le_div_of_nonneg_right ?_ hK.le⟩
    · show x.lo hc / _ = _
      rw [e, hc1]; ring
    · exact ((pairwise_couponRow hc false (y := cutLevel G 0)
        ⟨by linarith, le_rfl⟩).2 x hx).2
  · refine List.pairwise_iff_getElem.2 fun p q hp hq hpq y hy => ?_
    have hy' : tiltScale G * y ∈ Icc (-(3 / 2)) (cutLevel G 0) := by
      refine scaled_mem ?_
      rw [hc1, ← add_div] at hy
      convert hy using 3; norm_num
    exact point_lt_of_isBefore hc row l m
      (List.pairwise_iff_getElem.1 (pairwise_couponRow hc false hy').1 p q hp hq hpq)
  · intro k hk
    have hk' : k < (couponRow G row.length false).length := by simpa [← hT] using hk
    obtain ⟨-, p, hp, e⟩ := path_lo_eq_lowerSquare hc (List.getElem_mem hk')
    rw [portIndex_getElem_couponRow] at hp
    rw [show drawPoint G c (-(3 / 4), if false = true then upperLevel G else -(8 / 5), 0) 1 +
        1 / 10 / tiltScale G = -(3 / 2) / tiltScale G by rw [hc1]; ring, point_scaled, e,
      ← drawnSquare_false, drawnSquare]
    have hlen : (row ++ lowerEnds ((List.finRange G).map fun j => (l j, m j))).length =
        row.length + 2 * G := by rw [← hT, List.length_map, length_couponRow]
    simp [CouponLabel.portPoint, legPlace, hp, hlen]
  · intro d hd p hp
    rcases (hcoup d).1 hd with rfl | rfl
    · rfl
    · exfalso
      have := (drawnSquare_height (G := G) (c := c) true p).1
      simp only [if_true] at this
      have h' : cutLevel G 0 / tiltScale G < upperLevel G / tiltScale G :=
        div_lt_div_of_pos_right (by linarith [(cutLevel_mem (G := G) 0).2, four_le_upperLevel G]) hK
      linarith [hp.2]

include hP hcoup in
/-- The slab of the upper coupon and the empty one above it. -/
theorem isWordPicture_upperCoupon (s : List (TangleEnd C)) :
    IsWordPicture P [⟨[], .coupon boxU, []⟩] s (cutLevel G 4 / tiltScale G) 1 := by
  have hK := tiltScale_pos G
  have hG := Nat.cast_nonneg (α := ℝ) G
  have hY := four_le_upperLevel G
  have hcut := (cutLevel_mem (G := G) 4).2
  have hc1 : drawPoint G c (-(3 / 4), if true = true then upperLevel G else -(8 / 5), 0) 1 =
      upperLevel G / tiltScale G := by
    simp [drawPoint]
  have hS := map_tip_couponRow hc row l m true
  simp only [if_true] at hS
  have hY' : upperLevel G + 1 / 2 < tiltScale G := by
    simp only [tiltScale, upperLevel]; linarith
  refine ⟨(upperLevel G + 1 / 2) / tiltScale G,
    ⟨div_lt_div_of_pos_right (by linarith) hK, (div_lt_one hK).2 hY'⟩, ?_, ?_⟩
  · refine hP.isSlice_coupon (L := []) (R := []) (T := []) (S := couponRow G row.length true)
      (c := drawPoint G c (-(3 / 4), if true = true then upperLevel G else -(8 / 5), 0))
      (w := (couponRight G + 3 / 4) / tiltScale G) (h := 1 / 10 / tiltScale G)
      (div_pos (by linarith [(couponRight_mem G).1]) hK) (by positivity) ?_ ?_ rfl rfl hS rfl ?_
      ?_ (by simp) ?_ List.Pairwise.nil ?_ (fun k hk => absurd hk (Nat.not_lt_zero k))
      ((hcoup _).2 (.inr rfl)) ?_ (by simp) (by simp)
    · rw [hc1]
      exact div_lt_div_of_pos_right (by linarith) hK
    · rw [hc1, ← add_div]
      exact div_lt_div_of_pos_right (by linarith) hK
    · refine ⟨by simp, by simp, .nil, .nil, by simp, by simp, by simp,
        fun x y hy hxy => .inr (.inl ?_)⟩
      simp only [List.append_nil]
      exact mem_couponRow_true hc (scaled_mem hy).1 (scaled_mem hxy)
    · intro x hx
      obtain ⟨e, -⟩ := path_hi_eq_upperSquare hc hx
      refine ⟨div_le_div_of_nonneg_right ?_ hK.le, ?_⟩
      · exact ((pairwise_couponRow hc true (y := cutLevel G 4)
          ⟨le_rfl, by linarith⟩).2 x hx).1
      · show x.hi / _ = _
        rw [e, hc1]
    · refine List.pairwise_iff_getElem.2 fun p q hp hq hpq y hy => ?_
      rw [hc1] at hy
      exact point_lt_of_isBefore hc row l m
        (List.pairwise_iff_getElem.1 (pairwise_couponRow hc true (scaled_mem hy)).1 p q hp hq hpq)
    · intro k hk
      have hk' : k < (couponRow G row.length true).length := by simpa [← hS] using hk
      obtain ⟨-, p, hp, e⟩ := path_hi_eq_upperSquare hc (List.getElem_mem hk')
      rw [portIndex_getElem_couponRow] at hp
      rw [hc1, point_scaled, e, ← drawnSquare_true, drawnSquare]
      have hlen : (row ++ upperEnds ((List.finRange G).map fun j => (l j, m j))).length =
          row.length + 2 * G := by rw [← hS, List.length_map, length_couponRow]
      simp [CouponLabel.portPoint, legPlace, hp, hlen]
    · intro d hd p hp
      rcases (hcoup d).1 hd with rfl | rfl
      · exfalso
        have := (drawnSquare_height (G := G) (c := c) false p).2
        simp only [Bool.false_eq_true, if_false] at this
        have h' : (-(8 / 5) + 1 / 10) / tiltScale G < cutLevel G 4 / tiltScale G :=
          div_lt_div_of_pos_right (by linarith [(cutLevel_mem (G := G) 4).1]) hK
        linarith [hp.1]
      · rfl
  · have hno : ∀ x : PairingBranch G row.length, ∀ y ∈ Icc ((upperLevel G + 1 / 2) / tiltScale G)
        1, y ∉ Icc (drawnBranch hc row l m x).lo (drawnBranch hc row l m x).hi := by
      intro x y hy hxy
      have hhi : x.hi ≤ upperLevel G := by
        cases x with
        | loop i e => exact (loopTop_le i).trans (by linarith)
        | _ => exact le_rfl
      have h' : x.hi / tiltScale G < (upperLevel G + 1 / 2) / tiltScale G :=
        div_lt_div_of_pos_right (by linarith) hK
      exact absurd (hy.1.trans hxy.2) (not_le.2 h')
    refine hP.isWordPicture_nil [] rfl (by simp) .nil
      (fun x y hy hxy => absurd hxy (hno x y hy)) fun d hd p hp => ?_
    rcases (hcoup d).1 hd with rfl | rfl
    · have := (drawnSquare_height (G := G) (c := c) false p).2
      simp only [Bool.false_eq_true, if_false] at this
      have h' : (-(8 / 5) + 1 / 10) / tiltScale G < (upperLevel G + 1 / 2) / tiltScale G :=
        div_lt_div_of_pos_right (by linarith) hK
      linarith [hp.1]
    · have := (drawnSquare_height (G := G) (c := c) true p).2
      simp only [if_true] at this
      have h' : (upperLevel G + 1 / 10) / tiltScale G < (upperLevel G + 1 / 2) / tiltScale G :=
        div_lt_div_of_pos_right (by linarith) hK
      linarith [hp.1]

include hP hcoup in
/-- **The picture shows the word of the pairing.** -/
theorem isWordPicture_pairing :
    IsWordPicture P (⟨[], .coupon boxL, []⟩ ::
      (linksWord row ((List.finRange G).map fun j => (l j, m j)) ++
        [⟨[], .coupon boxU, []⟩])) [] (-1) 1 := by
  have hK := tiltScale_pos G
  have hG := Nat.cast_nonneg (α := ℝ) G
  have hY := four_le_upperLevel G
  obtain ⟨h0, h0'⟩ := cutLevel_mem (G := G) 0
  obtain ⟨h4, h4'⟩ := cutLevel_mem (G := G) 4
  have hK' : (32 : ℝ) / 2 ≤ tiltScale G := by simp only [tiltScale]; linarith
  refine ⟨cutLevel G 0 / tiltScale G, ⟨?_, (div_lt_one hK).2 (by linarith)⟩,
    isSlice_lowerCoupon hc row l m hP hcoup, ?_⟩
  · rw [lt_div_iff₀ hK]
    linarith
  refine isWordPicture_linksWord hc row l m hP (fun d hd p => ?_)
    ((div_lt_one hK).2 (by linarith)) (isWordPicture_upperCoupon hc row l m hP hcoup) _
  rcases (hcoup d).1 hd with rfl | rfl
  · left
    have := (drawnSquare_height (G := G) (c := c) false p).2
    simp only [Bool.false_eq_true, if_false] at this
    exact this.trans_lt (div_lt_div_of_pos_right (by linarith) hK)
  · right
    have := (drawnSquare_height (G := G) (c := c) true p).1
    simp only [if_true] at this
    exact (div_lt_div_of_pos_right (by linarith) hK).trans_le this

end SkeinStructure.GraphBasis.Pairing

end
